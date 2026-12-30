/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Data.RoseTree.Runtime
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.MinMax
public import Mathlib.Order.Nat

/-!
# Rose trees

A rose tree over `α` is a root carrying a value in `α` with an ordered list of child subtrees, the
n-ary counterpart of mathlib's `BinaryTree`. A leaf is `node a []`. The children are a `List`,
which keeps the type computable.

The type is nested through `List`, so its recursor takes one motive for trees and one for lists.
`RoseTree.rec'` is the induction principle with the single hypothesis `∀ c ∈ cs, motive c`, and
`RoseTree.fold` is the catamorphism from which `map`, the counts and the frontier are defined.

## Main definitions

* `RoseTree`, `RoseTree.value`, `RoseTree.children`, `RoseTree.leaf`: the type, its projections
  and its leaves.
* `RoseTree.rec'`, `RoseTree.fold`: induction and the catamorphism.
* `RoseTree.map`: relabelling.
* `RoseTree.numNodes`, `RoseTree.numLeaves`, `RoseTree.height`, `RoseTree.arity`: the counts.
* `RoseTree.subtrees`: the subtrees in preorder, one per node.
* `RoseTree.values`, `RoseTree.localTrees`, `RoseTree.leafList`: the node values in preorder, each
  node's value with the values of its children, and the frontier.
-/

@[expose] public section


namespace RoseTree

variable {α : Type*} {β : Type*} {γ : Type*}

theorem map_injective {f : α → β} (hf : Function.Injective f) : Function.Injective (map f) := by
  cases isEmpty_or_nonempty α with
  | inl h => exact fun t _ _ ↦ (h.false t.value).elim
  | inr _ =>
    obtain ⟨g, hg⟩ := hf.hasLeftInverse
    exact Function.LeftInverse.injective (g := map g) fun t ↦ by
      rw [map_map, hg.comp_eq_id, map_id]

theorem subtrees_injective : Function.Injective (subtrees : RoseTree α → List (RoseTree α)) :=
  fun s t h ↦ by simpa using congrArg List.head? h

@[simp] theorem length_subtrees (t : RoseTree α) : t.subtrees.length = t.numNodes := by
  induction t with
  | node a cs ih =>
    rw [subtrees_node, List.length_cons, List.length_flatMap, numNodes_node,
      List.map_congr_left ih]

@[simp] theorem map_value_subtrees (t : RoseTree α) : t.subtrees.map value = t.values := by
  induction t with
  | node a cs ih =>
    rw [subtrees_node, List.map_cons, List.map_flatMap, values_node, value_node,
      List.flatMap_congr ih, List.flatMap_def]

theorem length_values (t : RoseTree α) : t.values.length = t.numNodes := by
  rw [← map_value_subtrees, List.length_map, length_subtrees]

/-- The local trees of a tree pair each node's value with the values of its children, one entry
per node in preorder. -/
def localTrees (t : RoseTree α) : List (α × List α) :=
  t.subtrees.map fun s ↦ (s.value, s.children.map value)

@[simp] theorem localTrees_node (a : α) (cs : List (RoseTree α)) :
    localTrees (node a cs) = (a, cs.map value) :: (cs.map localTrees).flatten := by
  rw [localTrees, subtrees_node, List.map_cons, List.map_flatMap, List.flatMap_def]
  rfl

theorem length_localTrees (t : RoseTree α) : t.localTrees.length = t.numNodes := by
  rw [localTrees, List.length_map, length_subtrees]

theorem map_fst_localTrees (t : RoseTree α) : t.localTrees.map Prod.fst = t.values := by
  rw [localTrees, List.map_map, ← map_value_subtrees]
  rfl

/-- Every node of a tree is its root or a child in exactly one local tree. -/
theorem sum_map_values {M : Type*} [AddCommMonoid M] (f : α → M) (t : RoseTree α) :
    (t.values.map f).sum = f t.value + (t.localTrees.map fun p ↦ (p.2.map f).sum).sum := by
  induction t with
  | node a cs ih =>
    simp only [values_node, localTrees_node, value_node, List.map_cons, List.sum_cons,
      List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
    rw [List.map_congr_left ih, List.sum_map_add]

theorem leafList_ne_nil (t : RoseTree α) : t.leafList ≠ [] := by
  induction t with
  | node a cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      rw [leafList_node_cons]
      exact List.flatten_ne_nil_iff.2 ⟨c.leafList, List.mem_map_of_mem (List.mem_cons_self ..),
        ih c (List.mem_cons_self ..)⟩

/-- The number of leaves is the length of the frontier. A single leaf counts as `1`. -/
def numLeaves (t : RoseTree α) : ℕ := t.leafList.length

theorem length_leafList (t : RoseTree α) : t.leafList.length = t.numLeaves := rfl

@[simp] theorem numLeaves_leaf (a : α) : numLeaves (leaf a) = 1 := by
  rw [numLeaves, leafList_leaf, List.length_singleton]

theorem numLeaves_pos (t : RoseTree α) : 0 < numLeaves t :=
  List.length_pos_iff.2 t.leafList_ne_nil

theorem numLeaves_node_of_ne_nil (a : α) {cs : List (RoseTree α)} (h : cs ≠ []) :
    numLeaves (node a cs) = (cs.map numLeaves).sum := by
  rw [numLeaves, leafList_node_of_ne_nil a h, List.length_flatten, List.map_map]
  rfl

@[simp] theorem numLeaves_node (a : α) (cs : List (RoseTree α)) :
    numLeaves (node a cs) = max 1 (cs.map numLeaves).sum := by
  rcases cs with _ | ⟨c, cs⟩
  · rfl
  · rw [numLeaves_node_of_ne_nil a (List.cons_ne_nil c cs), List.map_cons, List.sum_cons]
    have := numLeaves_pos c
    omega

/-! ### Height -/

/-- The height is the number of nodes on a longest path from the root to a leaf, so a leaf has
height `1`. This is the convention of `BinaryTree.height`, where `nil` has height `0`. -/
def height : RoseTree α → ℕ :=
  fold fun _ hs ↦ hs.foldr max 0 + 1

@[simp] theorem height_node (a : α) (cs : List (RoseTree α)) :
    height (node a cs) = (cs.map height).foldr max 0 + 1 := by
  simp only [height, fold_node]

theorem height_pos (t : RoseTree α) : 0 < t.height := by
  cases t with
  | node a cs => rw [height_node]; exact Nat.succ_pos _

theorem height_lt_of_mem {t c : RoseTree α} (h : c ∈ t.children) : c.height < t.height := by
  cases t with
  | node a cs =>
    rw [children_node] at h
    rw [height_node]
    exact Nat.lt_succ_of_le (List.le_max_of_le (l := cs.map height) (List.mem_map_of_mem h) le_rfl)

/-! ### Arity -/

/-- The arity of the root is its number of children. A leaf has arity `0`. -/
def arity (t : RoseTree α) : ℕ := t.children.length

@[simp] theorem arity_node (a : α) (cs : List (RoseTree α)) : arity (node a cs) = cs.length := rfl

@[simp] theorem arity_map (f : α → β) (t : RoseTree α) : (map f t).arity = t.arity := by
  cases t with
  | node a cs => simp [arity, map_node]

/-! ### `map` preserves the counts -/

@[simp] theorem map_leaf (f : α → β) (a : α) : map f (leaf a) = leaf (f a) := rfl

@[simp] theorem numNodes_map (f : α → β) (t : RoseTree α) : (map f t).numNodes = t.numNodes :=
  fold_hom numNodes (fun a ps ↦ numNodes_node (f a) ps) t

@[simp] theorem height_map (f : α → β) (t : RoseTree α) : (map f t).height = t.height :=
  fold_hom height (fun a ps ↦ height_node (f a) ps) t

@[simp] theorem children_map (f : α → β) (t : RoseTree α) :
    (map f t).children = t.children.map (map f) := by
  cases t; simp

theorem subtrees_map (f : α → β) (t : RoseTree α) :
    (map f t).subtrees = t.subtrees.map (map f) := by
  induction t with
  | node a cs ih =>
    rw [map_node, subtrees_node, subtrees_node, List.map_cons, ← map_node, List.flatMap_map,
      List.map_flatMap]
    exact congrArg _ (List.flatMap_congr fun c hc ↦ ih c hc)

@[simp] theorem localTrees_map (f : α → β) (t : RoseTree α) :
    (map f t).localTrees = t.localTrees.map fun p ↦ (f p.1, p.2.map f) := by
  simp [localTrees, subtrees_map, Function.comp_def]

@[simp] theorem leafList_map (f : α → β) (t : RoseTree α) :
    (map f t).leafList = t.leafList.map f := by
  induction t with
  | node a cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      simp only [map_node, List.map_cons, leafList_node_cons, List.map_flatten, List.map_map]
      exact congrArg List.flatten (congrArg₂ _ (ih c (List.mem_cons_self ..))
        (List.map_congr_left fun d hd ↦ ih d (List.mem_cons_of_mem _ hd)))

@[simp] theorem numLeaves_map (f : α → β) (t : RoseTree α) : (map f t).numLeaves = t.numLeaves := by
  rw [numLeaves, leafList_map, List.length_map, numLeaves]

end RoseTree

