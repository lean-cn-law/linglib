/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Tree.Runtime

/-! The same unique head-daughter index at the root; the Gorn-address projection theory remains in `Tree`. -/

@[expose] public section

namespace PhraseStructure.Tree

variable {C W : Type*} [DecidableEq C]

/-- The index of the head daughter at the root, the one daughter of the root's category. -/
def headIndex? (t : Tree C W) : Option Nat :=
  match t.children.zipIdx.filter fun x ↦ Tree.cat x.1 = t.cat with
  | [x] => some x.2
  | _ => none

end PhraseStructure.Tree
