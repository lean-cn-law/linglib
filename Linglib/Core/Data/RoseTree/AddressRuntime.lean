/-
Copyright (c) 2026 The Linglib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linglib contributors
-/
module

public import Linglib.Core.Data.RoseTree.Runtime
public import Linglib.Core.Order.GornAddress.Runtime

/-! The actual original subtree access, replacement and preorder address traversal. Set/order results remain in the mathematical access and position modules. -/

@[expose] public section

namespace RoseTree

variable {α : Type*}

/-- The subtree at a Gorn address, `none` if the address leaves the tree. It is written `t[p]?`. -/
def subtreeAt (t : RoseTree α) (p : GornAddress) : Option (RoseTree α) := go t p.toList
where
  /-- The subtree reached by following a list of daughter indices. -/
  go : RoseTree α → List Nat → Option (RoseTree α)
  | t, [] => some t
  | t, i :: rest => t.children[i]?.bind fun c ↦ go c rest

/-- Replace the subtree at a Gorn address; an address outside the tree leaves it unchanged. -/
def replaceAt (t : RoseTree α) (p : GornAddress) (new : RoseTree α) : RoseTree α :=
  go new t p.toList
where
  /-- Replacement along a list of daughter indices. -/
  go (new : RoseTree α) : RoseTree α → List Nat → RoseTree α
  | _, [] => new
  | node a cs, i :: p => node a (cs.modify i (go new · p))

/-- The address with its first index raised by one: the address a node of a forest has once a
tree is added in front of the forest. -/
def _root_.GornAddress.succHead (p : GornAddress) : GornAddress :=
  ⟨p.toList.modifyHead (· + 1)⟩

@[simp] theorem _root_.GornAddress.succHead_of_mul (i : Nat) (p : GornAddress) :
    (GornAddress.of i * p).succHead = .of (i + 1) * p := rfl

mutual
/-- `positionedSubtrees t` lists the subtrees of `t` with their addresses in preorder, the root
first. -/
def positionedSubtrees : RoseTree α → List (GornAddress × RoseTree α)
  | t@(node _ cs) => (1, t) :: positionedSubtreesList cs
/-- `positionedSubtreesList cs` lists the subtrees of the trees of the forest `cs`, each address
starting with the index of its tree. -/
def positionedSubtreesList : List (RoseTree α) → List (GornAddress × RoseTree α)
  | [] => []
  | c :: cs => (positionedSubtrees c).map (Prod.map (.of 0 * ·) id) ++
      (positionedSubtreesList cs).map (Prod.map GornAddress.succHead id)
end

@[simp] theorem positionedSubtrees_node (a : α) (cs : List (RoseTree α)) :
    positionedSubtrees (node a cs) = (1, node a cs) :: positionedSubtreesList cs := by
  rw [positionedSubtrees]

@[simp] theorem positionedSubtreesList_nil :
    positionedSubtreesList ([] : List (RoseTree α)) = [] := by
  rw [positionedSubtreesList]

@[simp] theorem positionedSubtreesList_cons (c : RoseTree α) (cs : List (RoseTree α)) :
    positionedSubtreesList (c :: cs) = (positionedSubtrees c).map (Prod.map (.of 0 * ·) id) ++
      (positionedSubtreesList cs).map (Prod.map GornAddress.succHead id) := by
  rw [positionedSubtreesList]

theorem mem_positionedSubtreesList {cs : List (RoseTree α)} {p : GornAddress} {s : RoseTree α} :
    (p, s) ∈ positionedSubtreesList cs ↔
      ∃ j q c, p = .of j * q ∧ cs[j]? = some c ∧ (q, s) ∈ positionedSubtrees c := by
  induction cs generalizing p with
  | nil => simp
  | cons c cs ih =>
    simp only [positionedSubtreesList_cons, List.mem_append, List.mem_map, Prod.exists,
      Prod.map_apply, id_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨q, _, hq, rfl, rfl⟩ | ⟨p', _, hp', rfl, rfl⟩)
      · exact ⟨0, q, c, rfl, rfl, hq⟩
      · obtain ⟨j, q, d, rfl, hd, hq⟩ := ih.mp hp'
        exact ⟨j + 1, q, d, rfl, hd, hq⟩
    · rintro ⟨_ | j, q, d, rfl, hd, hq⟩
      · exact .inl ⟨q, s, Option.some.inj hd ▸ hq, rfl, rfl⟩
      · exact .inr ⟨.of j * q, s, ih.mpr ⟨j, q, d, rfl, hd, hq⟩, rfl, rfl⟩

end RoseTree
