module

public import Linglib.Data.UD.DepRel.Basic

public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.DeriveFintype

/-!
# Universal Dependencies: syntactic relations

Universal Dependencies v2 labels each arc of a dependency tree with one of 37 universal syntactic
relations. De Marneffe, Manning, Nivre and Zeman organize them in a typology. A relation of its
main table pairs a functional category, the dependent's relation to its head, with a structural
category, the dependent's form. The remaining relations, which are not dependency relations in
the narrow sense, fall into five groups.

## Main definitions

* `UD.DepRel`: the universal relations.
* `UD.DepRel.kind`: the place of a relation in the typology.
* `UD.DepRel.IsCore`: the core-argument relations.

## Implementation notes

A language-specific subtype such as `nsubj:pass` or `acl:relcl` refines a universal relation after
a colon. Labels here are universal relations, so a passive subject is `nsubj` and a passive
auxiliary `aux`.

## References

* [de-marneffe-zeman-2021]
-/

@[expose] public section

namespace UD

run_cmd Lean.withExporting do
  Lean.Elab.Command.elabCommand (← `(deriving instance Fintype for DepRel))

namespace DepRel

/-- There are 37 universal relations. -/
theorem card : Fintype.card DepRel = 37 := rfl

/-- The functional categories of the typology, which classify a dependent by its relation to its
head. -/
inductive FunctionalCategory where
  /-- A core argument of a clausal predicate. -/
  | core
  /-- A non-core dependent of a clausal predicate. -/
  | nonCore
  /-- A dependent of a nominal. -/
  | nominalDependent
  deriving DecidableEq, Fintype, Repr

/-- The structural categories of the typology, which classify a dependent by its form. -/
inductive StructuralCategory where
  | nominal
  | clause
  | modifierWord
  | functionWord
  deriving DecidableEq, Fintype, Repr

/-- A place in the typology, either a cell of the main table or one of the five groups of
relations that are not dependency relations in the narrow sense. -/
inductive Kind where
  /-- The cell of a functional and a structural category. -/
  | cell (f : FunctionalCategory) (s : StructuralCategory)
  /-- The relations of coordination. -/
  | coordination
  /-- The relations of multiword expressions. -/
  | multiwordExpression
  /-- The relations of loose joining, lists and parataxis. -/
  | loose
  /-- The relations of ellipsis, split words and disfluencies. -/
  | special
  /-- Punctuation, the root and the unspecified dependency. -/
  | other
  deriving DecidableEq, Repr

/-- The place of a relation in the typology. -/
def kind : DepRel → Kind
  | nsubj | obj | iobj => .cell .core .nominal
  | csubj | ccomp | xcomp => .cell .core .clause
  | obl | vocative | expl | dislocated => .cell .nonCore .nominal
  | advcl => .cell .nonCore .clause
  | advmod | discourse => .cell .nonCore .modifierWord
  | aux | cop | mark => .cell .nonCore .functionWord
  | nmod | appos | nummod => .cell .nominalDependent .nominal
  | acl => .cell .nominalDependent .clause
  | amod => .cell .nominalDependent .modifierWord
  | det | clf | case => .cell .nominalDependent .functionWord
  | conj | cc => .coordination
  | fixed | flat | compound => .multiwordExpression
  | list | parataxis => .loose
  | orphan | goeswith | reparandum => .special
  | punct | root | dep => .other

/-- A relation of the core arguments of a clausal predicate, nominal or clausal. -/
def IsCore (r : DepRel) : Prop := ∃ s, r.kind = .cell .core s

instance : DecidablePred IsCore := fun _ ↦ inferInstanceAs (Decidable (∃ _, _))

end DepRel

end UD
