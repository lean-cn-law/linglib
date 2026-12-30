module

/-! Lightweight lexical temporal relations; the original typed connective and tense remain in `Connective`. -/

@[expose] public section

namespace Tense

/-- The temporal relations a connective can lexicalize, the connectives of [heinamaki-1974]. -/
inductive Connective.Relation where
  /-- The host begins, or an accomplishment ends, before the complement begins. -/
  | before
  /-- Some part of the host follows the complement. -/
  | after
  /-- The host begins immediately after the complement. -/
  | asSoonAs
  /-- The host and the complement overlap or, when neither takes time, the host follows. -/
  | when_
  /-- The host holds at every time when the complement does. -/
  | whenever
  /-- The host and a complement that takes time overlap. -/
  | while_
  /-- The host holds throughout a complement that takes time. -/
  | asLongAs
  /-- The host holds up to the complement. -/
  | until_
  /-- The host holds, or has held, in the period from the complement to the present. -/
  | since
  deriving DecidableEq, Repr

end Tense
