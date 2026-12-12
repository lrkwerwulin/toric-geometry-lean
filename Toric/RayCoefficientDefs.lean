module

public import Toric.FanCombinatorics
public import Toric.Torus

/-! Canonical definitions relocated from `Toric/PolytopeSupportStatements.lean`.
Original public names and definition bodies are preserved. -/

@[expose] public noncomputable section
open Toric.FanoMirrorStatements

namespace Toric.PolytopeSupportStatements

variable {n : ℕ}

/-- Integral coefficients indexed by all actual primitive rays.

[source] CLS2011
[locator] Section 4.3, equation (4.3.2), pp. 189-190.
[relation] auxiliary
[status] definition; actual constructed object, map, predicate or structure.
[scope] the coefficient tuple of an invariant divisor, without constructing the geometric divisor.
-/
abbrev DivisorCoefficients {fan : FiniteRationalFan n} (R : RayEnumeration fan) :=
  Fin R.count → ℤ

/-- Coefficients associated with a character exponent.

[source] CLS2011
[locator] Proposition 4.1.2, divisor of a character; Section 4.3, equation (4.3.1).
[relation] auxiliary
[status] definition; actual constructed object, map, predicate or structure.
[scope] the prescribed coefficient vector, not a geometric divisor.
-/
def principalCoefficients {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (m : Lattice n) : DivisorCoefficients R :=
  fun i => pairing m (R.vector i)

end Toric.PolytopeSupportStatements
