/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Init

/-! The original computational address, identity, chaining, daughter and depth. Dominance and mathematical order/monoid structure remain in GornAddress. -/

@[expose] public section

/-- A Gorn address: the daughter indices on the way down from the root of a tree. -/
@[ext]
structure GornAddress where
  /-- The daughter indices, from the root down. -/
  toList : List Nat
  deriving DecidableEq, Repr

attribute [coe] GornAddress.toList

/-- An address is read as its list of indices wherever a list is expected. -/
instance : CoeOut GornAddress (List Nat) := ⟨GornAddress.toList⟩

namespace GornAddress

variable {p q r : GornAddress}

/-! ### Chaining -/

/-- The root address. -/
instance : One GornAddress := ⟨⟨[]⟩⟩

/-- Chaining: the address reached by following `q` from `p`. -/
instance : Mul GornAddress := ⟨fun p q ↦ ⟨p.toList ++ q.toList⟩⟩

@[simp] theorem toList_one : (1 : GornAddress).toList = [] := rfl

@[simp] theorem toList_mul (p q : GornAddress) : (p * q).toList = p.toList ++ q.toList := rfl

theorem toList_injective : Function.Injective toList := fun _ _ ↦ GornAddress.ext

/-- The address of the `i`th daughter of the root. -/
def of (i : Nat) : GornAddress := ⟨[i]⟩

@[simp] theorem toList_of (i : Nat) : (of i).toList = [i] := rfl

/-- The depth of an address: the number of steps from the root. -/
def depth (p : GornAddress) : Nat := p.toList.length

@[simp] theorem depth_one : depth 1 = 0 := rfl

@[simp] theorem depth_of (i : Nat) : depth (of i) = 1 := rfl

@[simp] theorem depth_mul (p q : GornAddress) : depth (p * q) = depth p + depth q :=
  List.length_append

theorem depth_eq_zero : depth p = 0 ↔ p = 1 :=
  List.length_eq_zero_iff.trans GornAddress.ext_iff.symm

end GornAddress
