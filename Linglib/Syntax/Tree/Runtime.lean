/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Data.RoseTree.Runtime

/-! Computable constituency-tree labels, constructions, local shape, word relabelling and yield. The original syntax and definitions are shared with the full `Basic` theory. -/

@[expose] public section

namespace PhraseStructure

namespace Tree

/-- A phrase is a projection, or an adjunction structure, a further segment of the category of
its host daughter. -/
inductive PhraseKind where
  | projection
  | adjunction
  deriving DecidableEq, Repr

/-- A node of a constituency tree carries a terminal's category and word, a phrase's category and
kind, or a trace's or binder's index and category. -/
inductive Label (C W : Type*) where
  | terminal : C → W → Label C W
  | phrase : C → PhraseKind → Label C W
  | trace : Nat → C → Label C W
  | bind : Nat → C → Label C W
  deriving DecidableEq, Repr

namespace Label

variable {C W W' : Type*}

/-- The category a label carries. -/
def cat : Label C W → C
  | .terminal c _ | .phrase c _ | .trace _ c | .bind _ c => c

/-- A terminal label carries a category and a word; other labels carry none. -/
def terminal? : Label C W → Option (C × W)
  | .terminal c w => some (c, w)
  | _ => none

/-- `mapWord f` relabels the word of a terminal label. -/
def mapWord (f : W → W') : Label C W → Label C W'
  | .terminal c w => .terminal c (f w)
  | .phrase c k => .phrase c k
  | .trace n c => .trace n c
  | .bind n c => .bind n c

@[simp] theorem cat_mapWord (f : W → W') (l : Label C W) : (l.mapWord f).cat = l.cat := by
  cases l <;> rfl

@[simp] theorem mapWord_id (l : Label C W) : l.mapWord id = l := by cases l <;> rfl

@[simp] theorem mapWord_mapWord {W'' : Type*} (g : W' → W'') (f : W → W') (l : Label C W) :
    (l.mapWord f).mapWord g = l.mapWord (g ∘ f) := by
  cases l <;> rfl

/-- A label licenses its daughters when a terminal or a trace has none and a binder has one. -/
def Licenses : Label C W → List (Label C W) → Prop
  | .terminal _ _, ks => ks = []
  | .phrase _ _, _ => True
  | .trace _ _, ks => ks = []
  | .bind _ _, ks => ks.length = 1

instance : ∀ (l : Label C W) (ks : List (Label C W)), Decidable (Licenses l ks)
  | .terminal _ _, ks => inferInstanceAs (Decidable (ks = []))
  | .phrase _ _, _ => inferInstanceAs (Decidable True)
  | .trace _ _, ks => inferInstanceAs (Decidable (ks = []))
  | .bind _ _, ks => inferInstanceAs (Decidable (ks.length = 1))

/-- A label is phrasal when it puts a category over daughters. -/
def IsPhrase : Label C W → Prop
  | .phrase _ _ => True
  | _ => False

instance : DecidablePred (IsPhrase (C := C) (W := W)) := fun l ↦ by
  cases l <;> unfold IsPhrase <;> infer_instance

/-- A label is a segment label when it marks the mother of an adjunction. -/
def IsSegment : Label C W → Prop
  | .phrase _ .adjunction => True
  | _ => False

instance : DecidablePred (IsSegment (C := C) (W := W)) := fun l ↦ by
  rcases l with _ | ⟨_, _ | _⟩ | _ | _ <;> unfold IsSegment <;> infer_instance

@[simp] theorem licenses_mapWord (f : W → W') (l : Label C W) (ks : List (Label C W)) :
    Licenses (l.mapWord f) (ks.map (mapWord f)) ↔ Licenses l ks := by
  cases l <;> simp [Licenses, mapWord]

end Label

end Tree

/-- In a constituency tree each node is labelled by a `Tree.Label`. -/
abbrev Tree (C W : Type*) := RoseTree (Tree.Label C W)

namespace Tree

variable {C W : Type*}

/-! ### The shapes -/

/-- `terminal c w` is the word `w` under category `c`. -/
@[match_pattern] abbrev terminal (c : C) (w : W) : Tree C W := RoseTree.node (.terminal c w) []

/-- `phrase c k cs` is the phrase of category `c` and kind `k` over daughters `cs`. -/
@[match_pattern] abbrev phrase (c : C) (k : PhraseKind) (cs : List (Tree C W)) : Tree C W :=
  RoseTree.node (.phrase c k) cs

/-- `node c cs` is the category `c` over daughters `cs`. -/
@[match_pattern] abbrev node (c : C) (cs : List (Tree C W)) : Tree C W := phrase c .projection cs

/-- `adjoin c cs` is the category `c` over daughters `cs`, one of which is its host of category
`c`, the others adjoined to it. -/
@[match_pattern] abbrev adjoin (c : C) (cs : List (Tree C W)) : Tree C W :=
  phrase c .adjunction cs

/-- `trace n c` is a trace of index `n`. -/
@[match_pattern] abbrev trace (n : Nat) (c : C) : Tree C W := RoseTree.node (.trace n c) []

/-- `bind n c t` is a binder of index `n` over `t`. -/
@[match_pattern] abbrev bind (n : Nat) (c : C) (t : Tree C W) : Tree C W :=
  RoseTree.node (.bind n c) [t]

/-- `leaf w` is the word `w`, in a tree without categories. -/
@[match_pattern] abbrev leaf (w : W) : Tree Unit W := terminal () w

/-- `bin t₁ t₂` is the binary node over `t₁` and `t₂`, in a tree without categories. -/
@[match_pattern] abbrev bin (t₁ t₂ : Tree Unit W) : Tree Unit W := node () [t₁, t₂]

/-- `tr n` is the trace of index `n`, in a tree without categories. -/
@[match_pattern] abbrev tr (n : Nat) : Tree Unit W := trace n ()

/-- `binder n t` is the binder of index `n` over `t`, in a tree without categories. -/
@[match_pattern] abbrev binder (n : Nat) (t : Tree Unit W) : Tree Unit W := bind n () t

/-! ### Bracket notation

`tree%` writes a tree without categories in labelled-bracket style: `[x y]` is the binary node
over `x` and `y`, `[λ n x]` the binder of index `n` over `x`, a bare identifier `w` the word `.w`,
`⟨e⟩` the word `e`, and `(t)` the tree `t`, such as a trace `(.tr n)`. -/

/-- The syntax of `tree%`. -/
declare_syntax_cat phraseTree

syntax ident : phraseTree
syntax "⟨" term "⟩" : phraseTree
syntax "(" term ")" : phraseTree
syntax "[" phraseTree phraseTree "]" : phraseTree
syntax "[" "λ" num phraseTree "]" : phraseTree

/-- A tree without categories in labelled-bracket notation. -/
syntax "tree%" phraseTree : term

macro_rules
  | `(tree% $w:ident) => `(PhraseStructure.Tree.leaf (.$w:ident))
  | `(tree% ⟨$e⟩) => `(PhraseStructure.Tree.leaf $e)
  | `(tree% ($t)) => `($t)
  | `(tree% [$x $y]) => `(PhraseStructure.Tree.bin (tree% $x) (tree% $y))
  | `(tree% [λ $n $x]) => `(PhraseStructure.Tree.binder $n (tree% $x))

/-! ### Labelled-bracket notation

`ltree%` writes a tree with categories in labelled-bracket style: `[S x y z]` is the phrase of
category `.S` over `x`, `y` and `z`, `[N ⟨w⟩]` the word `w` of category `.N`, `[N "w"]` the same
for a string, `[λ n S x]` the binder of index `n` and category `.S` over `x`, and `(t)` the tree
`t`, such as a trace. -/

/-- The syntax of `ltree%`. -/
declare_syntax_cat labelledTree

syntax "(" term ")" : labelledTree
syntax "[" ident "⟨" term "⟩" "]" : labelledTree
syntax "[" ident str "]" : labelledTree
syntax "[" ident labelledTree+ "]" : labelledTree
syntax "[" "λ" num ident labelledTree "]" : labelledTree

/-- A tree with categories in labelled-bracket notation. -/
syntax "ltree%" labelledTree : term

macro_rules
  | `(ltree% ($t)) => `($t)
  | `(ltree% [$c:ident ⟨$w⟩]) => `(PhraseStructure.Tree.terminal (.$c:ident) $w)
  | `(ltree% [$c:ident $s:str]) => `(PhraseStructure.Tree.terminal (.$c:ident) $s)
  | `(ltree% [$c:ident $xs:labelledTree*]) =>
    `(PhraseStructure.Tree.node (.$c:ident) ([$[ltree% $xs],*]))
  | `(ltree% [λ $n $c:ident $x]) =>
    `(PhraseStructure.Tree.bind $n (.$c:ident) (ltree% $x))

/-- The category at the root. -/
def cat (t : Tree C W) : C := t.value.cat

@[simp] theorem cat_terminal (c : C) (w : W) : (terminal c w).cat = c := rfl
@[simp] theorem cat_phrase (c : C) (k : PhraseKind) (cs : List (Tree C W)) :
    (phrase c k cs).cat = c := rfl
@[simp] theorem cat_trace (n : Nat) (c : C) : (trace n c : Tree C W).cat = c := rfl
@[simp] theorem cat_bind (n : Nat) (c : C) (t : Tree C W) : (bind n c t).cat = c := rfl

/-! ### Induction -/

/-- Induction over the four shapes, with the hypothesis at every daughter, and a case for the
nodes whose daughters their label does not license. -/
@[elab_as_elim]
def rec' {motive : Tree C W → Sort*}
    (terminal : ∀ c w, motive (terminal c w))
    (phrase : ∀ c k cs, (∀ t ∈ cs, motive t) → motive (phrase c k cs))
    (trace : ∀ n c, motive (trace n c))
    (bind : ∀ n c t, motive t → motive (bind n c t))
    (junk : ∀ l cs, ¬ Label.Licenses l (cs.map RoseTree.value) → (∀ t ∈ cs, motive t) →
      motive (RoseTree.node l cs))
    (t : Tree C W) : motive t :=
  RoseTree.rec' (motive := motive) (fun l cs ih ↦
    match l, cs, ih with
    | .terminal c w, [], _ => terminal c w
    | .terminal _ _, _ :: _, ih => junk _ _ (by simp [Label.Licenses]) ih
    | .phrase c k, cs, ih => phrase c k cs ih
    | .trace n c, [], _ => trace n c
    | .trace _ _, _ :: _, ih => junk _ _ (by simp [Label.Licenses]) ih
    | .bind n c, [t], ih => bind n c t (ih t List.mem_cons_self)
    | .bind _ _, [], ih => junk _ _ (by simp [Label.Licenses]) ih
    | .bind _ _, _ :: _ :: _, ih => junk _ _ (by simp [Label.Licenses]) ih) t

/-! ### Relabelling the words -/

section Map

variable {W' W'' : Type*}

/-- Relabel the words, keeping the shape. -/
def map (f : W → W') (t : Tree C W) : Tree C W' := RoseTree.map (Label.mapWord f) t

theorem map_rose (f : W → W') (l : Label C W) (cs : List (Tree C W)) :
    Tree.map f (RoseTree.node l cs) = RoseTree.node (l.mapWord f) (cs.map (map f)) := by
  simp [map]

@[simp] theorem value_map (f : W → W') (t : Tree C W) : (t.map f).value = t.value.mapWord f := by
  rcases t with ⟨l, cs⟩
  simp [map]

@[simp] theorem map_terminal (f : W → W') (c : C) (w : W) :
    (terminal c w).map f = terminal c (f w) := rfl

@[simp] theorem map_phrase (f : W → W') (c : C) (k : PhraseKind) (cs : List (Tree C W)) :
    (phrase c k cs).map f = phrase c k (cs.map (map f)) := by
  simp [map, phrase, Label.mapWord]

@[simp] theorem map_trace (f : W → W') (n : Nat) (c : C) : (trace n c).map f = trace n c := rfl

@[simp] theorem map_bind (f : W → W') (n : Nat) (c : C) (t : Tree C W) :
    (bind n c t).map f = bind n c (t.map f) := by
  simp [map, bind, Label.mapWord]

section Inversion

variable {f : W → W'} {t : Tree C W} {c : C}

theorem map_eq_terminal_iff {w' : W'} :
    t.map f = terminal c w' ↔ ∃ w, t = terminal c w ∧ f w = w' := by
  refine ⟨fun h ↦ ?_, fun ⟨w, ht, hw⟩ ↦ by rw [ht, map_terminal, hw]⟩
  rcases t with ⟨l, cs⟩
  cases l <;> simp_all [map_rose, Label.mapWord]

theorem map_eq_phrase_iff {k : PhraseKind} {cs' : List (Tree C W')} :
    t.map f = phrase c k cs' ↔ ∃ cs, t = phrase c k cs ∧ cs.map (map f) = cs' := by
  refine ⟨fun h ↦ ?_, fun ⟨cs, ht, hcs⟩ ↦ by rw [ht, map_phrase, hcs]⟩
  rcases t with ⟨l, cs⟩
  cases l <;> simp_all [map_rose, Label.mapWord]

theorem map_eq_trace_iff {n : Nat} : t.map f = trace n c ↔ t = trace n c := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_trace]⟩
  rcases t with ⟨l, cs⟩
  cases l <;> simp_all [map_rose, Label.mapWord]

theorem map_eq_bind_iff {n : Nat} {b' : Tree C W'} :
    t.map f = bind n c b' ↔ ∃ b, t = bind n c b ∧ b.map f = b' := by
  refine ⟨fun h ↦ ?_, fun ⟨b, ht, hb⟩ ↦ by rw [ht, map_bind, hb]⟩
  rcases t with ⟨l, cs⟩
  cases l <;> simp_all [map_rose, Label.mapWord, List.map_eq_singleton_iff]

end Inversion

@[simp] theorem map_id (t : Tree C W) : t.map id = t := by
  rw [map, show Label.mapWord (C := C) (id : W → W) = id from funext Label.mapWord_id]
  exact RoseTree.map_id t

@[simp] theorem map_map (g : W' → W'') (f : W → W') (t : Tree C W) :
    (t.map f).map g = t.map (g ∘ f) := by
  simp only [map, RoseTree.map_map]
  congr 1
  funext l
  exact Label.mapWord_mapWord g f l

@[simp] theorem cat_map (f : W → W') (t : Tree C W) : (t.map f).cat = t.cat := by
  rcases t with ⟨l, cs⟩
  simp [map, cat]

end Map

/-! ### The frontier -/

/-- The terminals, left to right, each with its category, are the word-bearing leaves. -/
def terminals (t : Tree C W) : List (C × W) := t.leafList.filterMap Label.terminal?

/-- The yield of a tree is the words at its terminals, left to right. -/
def yield (t : Tree C W) : List W := t.terminals.map Prod.snd

@[simp] theorem terminals_terminal (c : C) (w : W) : (terminal c w).terminals = [(c, w)] := rfl

@[simp] theorem terminals_phrase (c : C) (k : PhraseKind) (cs : List (Tree C W)) :
    (phrase c k cs).terminals = cs.flatMap terminals :=
  (RoseTree.filterMap_leafList_node_of_eq_none rfl cs).trans (List.flatMap_def ..).symm

@[simp] theorem terminals_trace (n : Nat) (c : C) : (trace n c : Tree C W).terminals = [] := rfl

@[simp] theorem terminals_bind (n : Nat) (c : C) (t : Tree C W) :
    (bind n c t).terminals = t.terminals := by
  simp [terminals, bind, RoseTree.leafList_node_of_ne_nil]

@[simp] theorem yield_terminal (c : C) (w : W) : (terminal c w).yield = [w] := rfl

@[simp] theorem yield_phrase (c : C) (k : PhraseKind) (cs : List (Tree C W)) :
    (phrase c k cs).yield = cs.flatMap yield := by
  simp only [yield, terminals_phrase, List.map_flatMap]
  rfl

@[simp] theorem yield_trace (n : Nat) (c : C) : (trace n c : Tree C W).yield = [] := rfl

@[simp] theorem yield_bind (n : Nat) (c : C) (t : Tree C W) : (bind n c t).yield = t.yield := by
  simp [yield]

/-! ### Categories and subtrees -/

/-- The categories at the nodes, in pre-order. -/
def cats (t : Tree C W) : List C := t.values.map Label.cat

theorem cats_rose (l : Label C W) (cs : List (Tree C W)) :
    Tree.cats (RoseTree.node l cs) = l.cat :: cs.flatMap cats := by
  simp only [cats, RoseTree.values_node, List.map_cons, List.map_flatten, List.map_map,
    List.flatMap_def]
  rfl

theorem mem_cats_rose {c : C} {l : Label C W} {cs : List (Tree C W)} :
    c ∈ Tree.cats (RoseTree.node l cs) ↔ c = l.cat ∨ ∃ t ∈ cs, c ∈ t.cats := by
  simp [cats_rose]

@[simp] theorem cats_terminal (c : C) (w : W) : (terminal c w).cats = [c] := rfl

@[simp] theorem cats_phrase (c : C) (k : PhraseKind) (cs : List (Tree C W)) :
    (phrase c k cs).cats = c :: cs.flatMap cats :=
  cats_rose _ cs

@[simp] theorem cats_trace (n : Nat) (c : C) : (trace n c : Tree C W).cats = [c] := rfl

@[simp] theorem cats_bind (n : Nat) (c : C) (t : Tree C W) : (bind n c t).cats = c :: t.cats := by
  simp [cats, bind, Label.cat]

@[simp] theorem subtrees_bind (n : Nat) (c : C) (t : Tree C W) :
    (bind n c t).subtrees = bind n c t :: t.subtrees := by
  simp [bind]

/-! ### Word substitution -/

/-- Replace the word `w` by `w'` at every terminal of category `c`, the substitution of a
same-category lexical item of [katzir-2007]. -/
def leafSubst [DecidableEq C] [DecidableEq W] (w w' : W) (c : C) (t : Tree C W) : Tree C W :=
  RoseTree.map (fun
    | .terminal c' v => .terminal c' (if c = c' ∧ v = w then w' else v)
    | l => l) t

section LeafSubst

variable [DecidableEq C] [DecidableEq W] (w w' : W) (c : C)

@[simp] theorem leafSubst_terminal (c' : C) (v : W) :
    leafSubst w w' c (terminal c' v) = terminal c' (if c = c' ∧ v = w then w' else v) := rfl

@[simp] theorem leafSubst_phrase (c' : C) (k : PhraseKind) (cs : List (Tree C W)) :
    leafSubst w w' c (phrase c' k cs) = phrase c' k (cs.map (leafSubst w w' c)) := by
  simp [leafSubst, phrase]

@[simp] theorem leafSubst_trace (n : Nat) (c' : C) :
    leafSubst w w' c (trace n c') = trace n c' := rfl

@[simp] theorem leafSubst_bind (n : Nat) (c' : C) (t : Tree C W) :
    leafSubst w w' c (bind n c' t) = bind n c' (leafSubst w w' c t) := by
  simp [leafSubst, bind]

end LeafSubst

end Tree

end PhraseStructure
