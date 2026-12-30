/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Util.CompileInductive

/-! Computable ordered rose tree, recursive fold and frontier. The original compiled nested recursor is retained; algebraic and order-theoretic results remain in `Basic`. -/

@[expose] public section


/-- A rose tree has a root `value : α` and an ordered list of child subtrees. A leaf is
`node a []`. -/
inductive RoseTree (α : Type*) where
  | node (value : α) (children : List (RoseTree α))
  deriving Repr

compile_inductive% RoseTree

namespace RoseTree

variable {α : Type*} {β : Type*} {γ : Type*}

/-! ### Projections -/

/-- The value at the root. -/
def value : RoseTree α → α
  | .node a _ => a

/-- The ordered list of child subtrees at the root. -/
def children : RoseTree α → List (RoseTree α)
  | .node _ cs => cs

@[simp] theorem value_node (a : α) (cs : List (RoseTree α)) : (node a cs).value = a := rfl

@[simp] theorem children_node (a : α) (cs : List (RoseTree α)) :
    (node a cs).children = cs := rfl

/-- A leaf is a root with no children. -/
abbrev leaf (a : α) : RoseTree α := .node a []

/-! ### Decidable equality

`deriving DecidableEq` does not fire through the nested `List` occurrence (as of Lean v4.36.0), so
the instance is built by mutual recursion on the tree and its child list. -/

section DecidableEq
variable [DecidableEq α]

mutual

/-- Decidable equality on trees (mutual with the child-list case). -/
protected def decEq : (t s : RoseTree α) → Decidable (t = s)
  | node a cs, node b ds =>
    if hab : a = b then
      match RoseTree.decEqList cs ds with
      | isTrue h => isTrue (by rw [hab, h])
      | isFalse h => isFalse fun he ↦ by injection he with _ hcd; exact h hcd
    else
      isFalse fun he ↦ by injection he with hab' _; exact hab hab'

/-- Decidable equality on child lists (mutual with the tree case). -/
protected def decEqList : (ts ss : List (RoseTree α)) → Decidable (ts = ss)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by simp)
  | _ :: _, [] => isFalse (by simp)
  | c :: cs, d :: ds =>
    match RoseTree.decEq c d with
    | isFalse h => isFalse fun he ↦ by injection he with hcd _; exact h hcd
    | isTrue h =>
      match RoseTree.decEqList cs ds with
      | isTrue h2 => isTrue (by rw [h, h2])
      | isFalse h2 => isFalse fun he ↦ by injection he with _ htl; exact h2 htl

end

instance instDecidableEq : DecidableEq (RoseTree α) := RoseTree.decEq

end DecidableEq

/-! ### The recursion principle -/

/-- Induction on a rose tree proves `motive t` for all `t` from `motive (node a cs)` given
`motive c` for every child `c ∈ cs`. -/
@[elab_as_elim, induction_eliminator]
def rec' {motive : RoseTree α → Sort*}
    (node : ∀ (a : α) (cs : List (RoseTree α)),
      (∀ c ∈ cs, motive c) → motive (RoseTree.node a cs)) :
    ∀ t, motive t
  | .node a cs => node a cs fun c _ ↦ rec' node c

/-! ### Catamorphism

The structural operations (`map`, `numNodes`, `height`, …) are folds, and their equations at a
node come from `fold_node`. -/

mutual
/-- The catamorphism replaces each `node a cs` by `f a (folded children)`. -/
def fold (f : α → List β → β) : RoseTree α → β
  | .node a cs => f a (foldList f cs)
/-- `foldList` folds across a list of children. -/
def foldList (f : α → List β → β) : List (RoseTree α) → List β
  | [] => []
  | c :: cs => fold f c :: foldList f cs
end

theorem foldList_eq (f : α → List β → β) (cs : List (RoseTree α)) :
    foldList f cs = cs.map (fold f) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [show foldList f (c :: cs) = fold f c :: foldList f cs from rfl,
      ih, List.map_cons]

@[simp] theorem fold_node (f : α → List β → β) (a : α) (cs : List (RoseTree α)) :
    fold f (node a cs) = f a (cs.map (fold f)) := by
  rw [show fold f (node a cs) = f a (foldList f cs) from rfl, foldList_eq]

theorem fold_hom (h : β → γ) {f : α → List β → β} {g : α → List γ → γ}
    (hfg : ∀ a ps, h (f a ps) = g a (ps.map h)) (t : RoseTree α) :
    h (fold f t) = fold g t := by
  induction t with
  | node a cs ih =>
    rw [fold_node, fold_node, hfg, List.map_map]
    exact congrArg (g a) (List.map_congr_left fun c hc ↦ ih c hc)

/-- Folding with the constructor rebuilds the tree. -/
@[simp] theorem fold_node_eq_self (t : RoseTree α) : fold node t = t := by
  induction t with
  | node a cs ih => rw [fold_node, List.map_congr_left ih, List.map_id']

/-! ### Functoriality -/

/-- Relabel every node by `f`, preserving shape. -/
def map (f : α → β) : RoseTree α → RoseTree β :=
  fold fun a cs ↦ RoseTree.node (f a) cs

@[simp] theorem map_node (f : α → β) (a : α) (cs : List (RoseTree α)) :
    map f (node a cs) = node (f a) (cs.map (map f)) := by
  simp only [map, fold_node]

@[simp] theorem map_id (t : RoseTree α) : map id t = t := fold_node_eq_self t

theorem map_map (g : β → γ) (f : α → β) (t : RoseTree α) : map g (map f t) = map (g ∘ f) t :=
  fold_hom (map g) (fun a ps ↦ map_node g (f a) ps) t

@[simp] theorem value_map (f : α → β) (t : RoseTree α) : (map f t).value = f t.value := by
  cases t; simp

/-! ### Counting -/

/-- The number of nodes. A leaf counts as `1`. -/
def numNodes : RoseTree α → Nat :=
  fold fun _ ns ↦ ns.sum + 1

@[simp] theorem numNodes_node (a : α) (cs : List (RoseTree α)) :
    numNodes (node a cs) = (cs.map numNodes).sum + 1 := by
  simp only [numNodes, fold_node]

theorem numNodes_pos (t : RoseTree α) : 0 < numNodes t := by
  cases t with
  | node a cs => rw [numNodes_node]; omega

/-- The node values in preorder list the root first, then each child's values left to right. -/
def values : RoseTree α → List α :=
  fold fun a ls ↦ a :: ls.flatten

@[simp] theorem values_node (a : α) (cs : List (RoseTree α)) :
    values (node a cs) = a :: (cs.map values).flatten := by
  simp only [values, fold_node]

/-! ### Subtrees in preorder -/

mutual
/-- `subtrees t` lists the subtrees of `t` in preorder, `t` first, one per node. -/
def subtrees : RoseTree α → List (RoseTree α)
  | t@(node _ cs) => t :: subtreesList cs
/-- `subtreesList cs` lists the subtrees of the trees of `cs`. -/
def subtreesList : List (RoseTree α) → List (RoseTree α)
  | [] => []
  | c :: cs => subtrees c ++ subtreesList cs
end

theorem subtreesList_eq (cs : List (RoseTree α)) : subtreesList cs = cs.flatMap subtrees := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [subtreesList, ih, List.flatMap_cons]

@[simp] theorem subtrees_node (a : α) (cs : List (RoseTree α)) :
    (node a cs).subtrees = node a cs :: cs.flatMap subtrees := by
  rw [subtrees, subtreesList_eq]

@[simp] theorem head?_subtrees (t : RoseTree α) : t.subtrees.head? = some t := by
  cases t; simp

/-- The ordered frontier lists the leaf values from left to right. -/
def leafList : RoseTree α → List α :=
  fold fun a ls ↦ match ls with
    | [] => [a]
    | ls => ls.flatten

@[simp] theorem leafList_leaf (a : α) : leafList (node a []) = [a] := by
  simp only [leafList, fold_node, List.map_nil]

theorem leafList_node_of_ne_nil (a : α) {cs : List (RoseTree α)} (h : cs ≠ []) :
    leafList (node a cs) = (cs.map leafList).flatten := by
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil h
  simp only [leafList, fold_node, List.map_cons]

@[simp] theorem leafList_node_cons (a : α) (c : RoseTree α) (cs : List (RoseTree α)) :
    leafList (node a (c :: cs)) = ((c :: cs).map leafList).flatten :=
  leafList_node_of_ne_nil a (List.cons_ne_nil c cs)

/-- A partial map of the frontier of a branching node is read off the children. -/
theorem filterMap_leafList_node_of_ne_nil (f : α → Option β) (a : α) {cs : List (RoseTree α)}
    (h : cs ≠ []) :
    (leafList (node a cs)).filterMap f = (cs.map fun c ↦ c.leafList.filterMap f).flatten := by
  rw [leafList_node_of_ne_nil a h, List.filterMap_flatten, List.map_map]
  rfl

/-- A partial map undefined at the label of the root does not tell a leaf from a branching
node. -/
theorem filterMap_leafList_node_of_eq_none {f : α → Option β} {a : α} (ha : f a = none)
    (cs : List (RoseTree α)) :
    (leafList (node a cs)).filterMap f = (cs.map fun c ↦ c.leafList.filterMap f).flatten := by
  cases cs with
  | nil => simp [ha]
  | cons c cs => exact filterMap_leafList_node_of_ne_nil f a (List.cons_ne_nil c cs)

/-- The height is the number of nodes on a longest path from the root to a leaf, so a leaf has
height `1`. This is the convention of `BinaryTree.height`, where `nil` has height `0`. -/
def height : RoseTree α → Nat :=
  fold fun _ hs ↦ hs.foldr max 0 + 1

@[simp] theorem height_node (a : α) (cs : List (RoseTree α)) :
    height (node a cs) = (cs.map height).foldr max 0 + 1 := by
  simp only [height, fold_node]

theorem height_pos (t : RoseTree α) : 0 < t.height := by
  cases t with
  | node a cs => rw [height_node]; exact Nat.succ_pos _

/-! ### Instances -/

instance [Inhabited α] : Inhabited (RoseTree α) := ⟨leaf default⟩

end RoseTree
