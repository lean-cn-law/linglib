module

/-! Lightweight label declarations; mathematical instances and theorems are
provided by the original full module. -/

@[expose] public section

namespace ArgumentStructure

/-- The traditional thematic-role labels, read as classes of proto-role entailment profiles. -/
inductive ThetaRole where
  | agent
  | patient
  | theme
  | experiencer
  | goal
  | source
  | instrument
  | stimulus
  /-- The recipient of a transfer, for which [primus-1999] introduces a Recipient Proto-role
  ([levin-rappaport-hovav-2005], p. 60). -/
  | recipient
  deriving DecidableEq, Repr

end ArgumentStructure
