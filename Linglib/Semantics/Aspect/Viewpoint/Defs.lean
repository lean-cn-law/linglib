module

public import Mathlib.Tactic.DeriveFintype
public import Linglib.Semantics.Aspect.Viewpoint.Types

/-! The linguistic viewpoint types live in the lightweight `Types` module.
This original entry retains the finite enumeration instance for semantic
consumers; the constructors and their namespace are unchanged. -/

@[expose] public section

namespace Aspect

deriving instance Fintype for ViewpointType

end Aspect
