module

public import Linglib.Semantics.ClauseLinking.Basic

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# Clause linking

Two linked clauses stand in one of sixteen semantic relations, the subtypes of Dixon's six types
of clause linking. Temporal linking is succession ('and then'), relative time ('after', 'before',
'while') or condition; consequence is cause, result or purpose; possible consequence ('lest')
stands alone; addition is unordered, of two aspects of one event, elaboration or contrast;
alternatives are disjunction, rejection ('instead of') or suggestion ('rather than'); and manner
is real ('like') or hypothetical ('as if'). In most kinds one clause is the focal clause, the
central activity or state, and the other a supporting clause that sets out its temporal milieu,
a condition or a presupposition for it.

## Main definitions

* `Clause.Linking`: the sixteen kinds of clause linking.
* `Clause.LinkingType`: the six types, with `Clause.Linking.type` the type of a kind.
* `Clause.Linking.Role`: focal or supporting clause, with `Clause.Linking.HasFocalClause` for the
  kinds that tell the two apart.

## References

* [dixon-2009]
-/

@[expose] public section

namespace Clause

run_cmd Lean.withExporting do
  Lean.Elab.Command.elabCommand (← `(deriving instance Fintype for LinkingType))
run_cmd Lean.withExporting do
  Lean.Elab.Command.elabCommand (← `(deriving instance Fintype for Linking))

namespace Linking

run_cmd Lean.withExporting do
  Lean.Elab.Command.elabCommand (← `(deriving instance Fintype for Role))

end Linking

end Clause
