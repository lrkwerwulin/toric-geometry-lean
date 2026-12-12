module

public import Toric.FullBook.BasepointFreeAmpleDescent

/-! # Theorem6.2.8 for EVERY actual Cartier divisor

The printed theorem says Cartier divisor; the section constructs P_D from
invariant coefficients. This wrapper explicitly supplies an invariant
representative in the SAME original actual Cartier class and sheaf, and
applies the exact quotient/canonical-ample construction to that representative.
Normal-fan independence is required of EVERY other invariant representative.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements
open Toric.PolytopeSupportStatements Toric.ToricCartierStatements
open Toric.CartierDivisorStatements Toric.CartierSheafStatements

namespace Toric.FullBook.CartierAmpleDescent

open CLS.Chapter02.Polytopes BasepointFreeQuotientPolytopes

variable {n : ℕ} (fan : FiniteRationalFan n)

/-- [source] CLS2011 [locator] Theorem6.2.8 for a Cartier divisor, section6.2 invariant-coefficient polytope convention, and Theorem4.2.1 invariant representation.
[relation] EVERY actual geometrically BPF Cartier divisor on the ORIGINAL complete toric variety has an invariant representative in the SAME actual Cartier class with ACTUAL sheaf isomorphism and geometric generation, followed by the EXACT original quotient/canonical-ample descent for EVERY actual quotient coordinate and original lattice translation. ALL other invariant representatives in that original class have the SAME actual generalized normal fan.
[status] statement; unproved [scope] original fan is the ONLY input. Native geometry, representative coefficients/data/overlap, class/sheaf comparison, original quotient coordinates/translation existence and ALL descent witnesses are outputs. The quotient polytope of an arbitrary divisor means that of its explicitly supplied invariant representative; no unexplained P_D for non-invariant coefficients is invented. -/
def originalInputStatement : Prop := IsComplete fan →
  ∃ (hX : HasColimit (chartDiagram ℂ fan)) (GX : ToricAmbientVarieties.Geometry fan hX),
    letI := GX.integralNormal.1
    letI := GX.torusOpen
    ∀ D : CartierDivisor (gluedFanScheme ℂ fan hX),
      Toric.CartierAmplenessStatements.GloballyGenerated (gluedFanScheme ℂ fan hX)
        (cartierSheaf (gluedFanScheme ℂ fan hX) D) →
      ∃ (R : RayEnumeration fan) (a : DivisorCoefficients R) (d : LocalCartierData fan R a)
        (hu : localEquationsUnitOnOverlapStatement ℂ fan hX R a d GX.charts),
        let DI := toricCartierDivisor ℂ fan hX R a d GX.charts GX.cover hu
        cartierClassMap (gluedFanScheme ℂ fan hX) D =
          cartierClassMap (gluedFanScheme ℂ fan hX) DI ∧
        Nonempty (cartierSheaf (gluedFanScheme ℂ fan hX) D ≅
          cartierSheaf (gluedFanScheme ℂ fan hX) DI) ∧
        Toric.CartierAmplenessStatements.GloballyGenerated (gluedFanScheme ℂ fan hX)
          (cartierSheaf (gluedFanScheme ℂ fan hX) DI) ∧
        (LatticePoints (coefficientPolyhedron R a)).Nonempty ∧
        (∃ r : ℕ, Nonempty (GeneralizedFanSchemes.Coordinates (normalCollection fan R a) r)) ∧
        (∀ (r : ℕ) (E : GeneralizedFanSchemes.Coordinates (normalCollection fan R a) r)
          (m₀ : Lattice n), m₀ ∈ LatticePoints (coefficientPolyhedron R a) →
            BasepointFreeAmpleDescent.Descent fan R a d E m₀ hX GX hu) ∧
        ∀ (R' : RayEnumeration fan) (a' : DivisorCoefficients R')
          (d' : LocalCartierData fan R' a')
          (hu' : localEquationsUnitOnOverlapStatement ℂ fan hX R' a' d' GX.charts),
          cartierClassMap (gluedFanScheme ℂ fan hX) D =
            cartierClassMap (gluedFanScheme ℂ fan hX)
              (toricCartierDivisor ℂ fan hX R' a' d' GX.charts GX.cover hu') →
          normalCollection fan R a = normalCollection fan R' a'

end Toric.FullBook.CartierAmpleDescent
