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

run_cmd Lean.withExporting do
  Lean.Elab.Command.elabCommand (← `(deriving instance Fintype for FunctionalCategory))

run_cmd Lean.withExporting do
  Lean.Elab.Command.elabCommand (← `(deriving instance Fintype for StructuralCategory))


end DepRel

end UD
