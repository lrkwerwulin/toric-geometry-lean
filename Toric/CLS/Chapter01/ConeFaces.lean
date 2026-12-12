module

public import Toric.Cone

/-! Canonical definitions relocated from `Toric/CLS/Chapter01/Cones.lean`.
Original public names and definition bodies are preserved. -/

@[expose] public noncomputable section

namespace Toric.CLS.Chapter01.Cones

variable {n : ℕ}

/-- The source exposed-face relation, using a specified supporting normal.

[source] CLS2011
[locator] Definition 1.2.5, printed p.25 (PDF p.50)
[relation] faithful coordinate formulation
[status] definition; actual mathematical object or predicate.
[scope] This is deliberately not identified with Mathlib IsFaceOf without a bridge theorem.
-/
def IsFace (F C : Cone n) : Prop :=
  ∃ m : RealSpace n, m ∈ dualCone C ∧ F = exposedFace C (realPairing m)

end Toric.CLS.Chapter01.Cones
