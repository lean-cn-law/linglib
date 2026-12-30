/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Tree.Runtime
public import Mathlib.Data.Finset.Basic
public import Linglib.Core.Data.RoseTree.Licensed
public import Linglib.Core.Data.RoseTree.Positions

/-!
# Constituency trees

A constituency tree over categories `C` and words `W` is a rose tree whose nodes carry labels: a
terminal carries a category and a word, a phrase a category and its kind, and the trace and binder
of [heim-kratzer-1998]'s trace theory of movement an index and a category. A phrase is a
projection or an adjunction structure, which on the segment theory of [may-1985] and
[chomsky-1995] is a further segment of its host's category; only the head relation of
`Syntax/Projection/Tree.lean` tells the two apart. Positions, subtrees and the frontier are the
rose tree's, and the terminals with their positions, in the order of the yield, ascend in
[precedence](##pairwise_precedes_positionedTerminals). A tree without categories can be written in
labelled brackets, as `tree% [x [y z]]`.

## Implementation notes

Daughters are a `List`, so a node is binary or n-ary by its list and sibling order is linear
precedence. Only the trace theory of movement is expressible: a copy or a multidominance
representation is not a tree over these labels. A binder is the node of Heim and Kratzer's
Predicate Abstraction rule, whose daughters are an index and a body, with the index in its label
rather than a daughter of its own. Ill-formed label and arity combinations, such as a terminal
with daughters, are expressible; `IsWellFormed` excludes them where a theorem needs it, and `rec'`
sends them to a case of their own. That each binder binds a trace of its index is a property of a
tree, not a guarantee of the type, and interpretation does not read the category on a binder.

`Tree C W` abbreviates `RoseTree (Label C W)`, so the rose tree's navigation (`children`,
`t[p]?`) returns `RoseTree (Label C W)`. Dot notation for this file's operations does not
resolve on those results, so write `Tree.cat s`, and write constructor patterns on them as
`Tree.node`: an anonymous `.node` would elaborate as `RoseTree.node`, which matches any label.

## References

* [heim-kratzer-1998]
* [may-1985]
* [chomsky-1995]
* [katzir-2007]
-/

@[expose] public section

namespace PhraseStructure.Tree

variable {C W : Type*}

/-- A tree is well formed when every node has the daughters its label licenses. -/
def IsWellFormed (t : Tree C W) : Prop := t.Licensed Label.Licenses

instance (t : Tree C W) : Decidable t.IsWellFormed :=
  inferInstanceAs (Decidable (t.Licensed _))

/-! ### Free traces -/

/-- The free indices of a tree are the indices of its traces, less those a dominating binder of
the same index binds. -/
def freeIndices : Tree C W → Finset ℕ :=
  RoseTree.fold fun l ss ↦ match l with
    | .trace n _ => {n}
    | .bind n _ => (ss.foldr (fun s t : Finset ℕ ↦ s ∪ t) ∅).erase n
    | _ => ss.foldr (fun s t : Finset ℕ ↦ s ∪ t) ∅

@[simp] theorem freeIndices_terminal (c : C) (w : W) : (terminal c w).freeIndices = ∅ := by
  simp [freeIndices]

theorem freeIndices_phrase (c : C) (k : PhraseKind) (cs : List (Tree C W)) :
    (phrase c k cs).freeIndices = (cs.map freeIndices).foldr (· ∪ ·) ∅ := by
  simp [freeIndices, phrase]

@[simp] theorem freeIndices_trace (n : ℕ) (c : C) : (trace n c : Tree C W).freeIndices = {n} := by
  simp [freeIndices]

@[simp] theorem freeIndices_bind (n : ℕ) (c : C) (t : Tree C W) :
    (bind n c t).freeIndices = t.freeIndices.erase n := by
  simp only [freeIndices, bind, RoseTree.fold_node, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil]
  congr 1
  ext
  simp

@[simp] theorem mem_freeIndices_phrase {i : ℕ} {c : C} {k : PhraseKind} {cs : List (Tree C W)} :
    i ∈ (phrase c k cs).freeIndices ↔ ∃ t ∈ cs, i ∈ t.freeIndices := by
  rw [freeIndices_phrase]
  induction cs with
  | nil => simp
  | cons t ts ih => simp [ih]

/-- A tree is closed when no trace is free in it. -/
def Closed (t : Tree C W) : Prop := t.freeIndices = ∅

instance [DecidableEq C] [DecidableEq W] (t : Tree C W) : Decidable t.Closed :=
  inferInstanceAs (Decidable (_ = _))

/-! ### Positions of the terminals

A tree takes Gorn addresses as a rose tree, and with them the dominance order on its positions and,
in `Syntax/Command/Tree.lean`, the command relations. The terminals, paired with their positions,
are the word-bearing leaves, so the order of the yield is precedence
(`RoseTree.pairwise_precedes_positionedLeaves`). -/


/-- The terminals, left to right, each paired with its position. -/
def positionedTerminals (t : Tree C W) : List (GornAddress × (C × W)) :=
  t.positionedLeaves.filterMap fun x ↦ x.2.terminal?.map (x.1, ·)

theorem map_snd_positionedTerminals (t : Tree C W) :
    t.positionedTerminals.map Prod.snd = t.terminals := by
  rw [positionedTerminals, List.map_filterMap, terminals, ← RoseTree.map_snd_positionedLeaves,
    List.filterMap_map]
  congr 1
  funext x
  simp [Option.map_map, Function.comp_def]

theorem getElem?_of_mem_positionedTerminals {t : Tree C W} {x : GornAddress × (C × W)}
    (h : x ∈ t.positionedTerminals) :
    t[x.1]? = some (terminal x.2.1 x.2.2) := by
  obtain ⟨⟨p, l⟩, hl, hx⟩ := List.mem_filterMap.mp h
  cases l with
  | terminal c w =>
    obtain rfl : (p, (c, w)) = x := by simpa [Label.terminal?] using hx
    exact RoseTree.mem_positionedLeaves.mp hl
  | _ => simp [Label.terminal?] at hx

theorem mem_positionedTerminals_of_getElem? {t : Tree C W} {p : GornAddress} {c : C} {w : W}
    (h : t[p]? = some (terminal c w)) :
    (⟨p⟩, (c, w)) ∈ t.positionedTerminals :=
  List.mem_filterMap.mpr ⟨_, RoseTree.mem_positionedLeaves.mpr h, rfl⟩

/-- The terminal positions, in the order of the yield, ascend in precedence. -/
theorem pairwise_precedes_positionedTerminals (t : Tree C W) :
    t.positionedTerminals.Pairwise fun x y ↦ x.1.Precedes y.1 :=
  (RoseTree.pairwise_precedes_positionedLeaves _).filterMap _ fun _ _ h _ ha _ hb ↦ by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact h

end PhraseStructure.Tree
