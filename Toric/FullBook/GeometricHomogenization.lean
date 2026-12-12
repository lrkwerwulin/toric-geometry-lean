module

public import Toric.FullBook.CoxHomogenization
public import Toric.FullBook.CoxTwists

/-! # The geometric global-section comparison for divisor homogenization

The source sheaf is the actual order-bounded Weil divisor sheaf. Its
comparison with supported Laurent polynomials is constrained by the actual
function-field map on every global section.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.PolytopeSupportStatements

namespace Toric.FullBook.GeometricHomogenization

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)
variable (hc : HasColimit (chartDiagram ℂ fan))
variable [IsIntegral (gluedFanScheme ℂ fan hc)] [IsLocallyNoetherian (gluedFanScheme ℂ fan hc)]
variable (hρ : Toric.ToricBoundaryStatements.rayCodimensionStatement ℂ fan hc R)
variable (hDVR : ∀ p : WeilDivisors.PrimeDivisor (gluedFanScheme ℂ fan hc),
  IsDiscreteValuationRing (WeilDivisors.primeLocalRing (gluedFanScheme ℂ fan hc) p))
variable (a : DivisorCoefficients R)

/-- [source] CLS2011 [locator] Proposition 5.4.1(b).
[relation] the actual global complex-section module of the actual invariant Weil divisor sheaf.
[status] construction [scope] uses the canonical fan structure morphism and the previously constructed divisor sheaf. -/
abbrev globalSections := LineBundleSections.GlobalSections (gluedFanScheme ℂ fan hc) (gluedStructureMap ℂ fan hc)
  (CoxTwists.coefficientDivisorSheaf R hc hρ hDVR a)

/-- [source] CLS2011 [locator] the rational-section interpretation in Proposition 5.4.1.
[relation] the value of a global divisor section in the actual function field at an actual point.
[status] construction [scope] the divisor sheaf already imposes constancy and the order inequalities. -/
def rationalValue (s : globalSections R hc hρ hDVR a) (x : gluedFanScheme ℂ fan hc) :
    (gluedFanScheme ℂ fan hc).functionField := by
  let t : DivisorialSheaves.sections (gluedFanScheme ℂ fan hc) hDVR
      (Toric.ToricBoundaryStatements.coefficientWeilDivisor ℂ fan hc R hρ a) ⊤ :=
    LineBundleSections.globalSectionEquiv (gluedFanScheme ℂ fan hc) (gluedStructureMap ℂ fan hc)
      (CoxTwists.coefficientDivisorSheaf R hc hρ hDVR a) s
  exact t.val ⟨x, by trivial⟩

variable [IsOpenImmersion (Toric.ToricBoundaryStatements.fanTorusInclusion ℂ fan hc)]

/-- [source] CLS2011 [locator] Proposition 4.3.3 as used in Proposition 5.4.1.
[relation] the supported Laurent polynomials identify with actual global divisor sections with their prescribed rational-function values.
[status] definition [scope] an arbitrary vector-space isomorphism cannot replace this comparison. -/
structure LaurentComparison where
  linearEquiv : DivisorialModuleStatements.sectionModule (k := ℂ) R a ≃ₗ[ℂ] globalSections R hc hρ hDVR a
  rational_formula : ∀ s x,
    rationalValue R hc hρ hDVR a (linearEquiv s) x =
      Toric.ToricBoundaryStatements.rationalLaurentMap ℂ
        (Toric.ToricBoundaryStatements.fanTorusInclusion ℂ fan hc) s.val

/-- [source] CLS2011 [locator] Proposition 5.4.1, character expansion premise.
[relation] the prescribed Laurent/global-section comparison exists.
[status] statement; unproved [scope] retains the actual fan cover and the independent torus/divisor inputs. -/
def laurentComparisonStatement : Prop :=
  CoxRing.NoTorusFactor R → chartOpenImmersionStatement ℂ fan hc → chartCoverStatement ℂ fan hc →
    Nonempty (LaurentComparison R hc hρ hDVR a)

/-- [source] CLS2011 [locator] Proposition 5.4.1(b).
[relation] the actual global-section homogenization equivalence is obtained by the two prescribed maps.
[status] construction [scope] existence of the Laurent comparison and bijectivity of homogenization remain explicit parameters. -/
def homogenizationEquiv (L : LaurentComparison R hc hρ hDVR a)
    (hb : Function.Bijective (CoxHomogenization.homogenize R a)) :
    globalSections R hc hρ hDVR a ≃ₗ[ℂ] CoxGrading.piece R (Toric.ToricClassStatements.coefficientClassMap R a) :=
  L.linearEquiv.symm.trans (CoxHomogenization.linearEquiv R a hb)

/-- [source] CLS2011 [locator] character-to-monomial rule in Proposition 5.4.1(b).
[relation] the geometric equivalence agrees with the prescribed algebraic homogenization on every Laurent section.
[status] proved [scope] this is a compatibility law for the constructed equivalence, not a proof of its input existence targets. -/
theorem homogenizationEquiv_apply (L : LaurentComparison R hc hρ hDVR a)
    (hb : Function.Bijective (CoxHomogenization.homogenize R a))
    (s : DivisorialModuleStatements.sectionModule (k := ℂ) R a) :
    homogenizationEquiv R hc hρ hDVR a L hb (L.linearEquiv s) = CoxHomogenization.homogenize R a s := by
  simp [homogenizationEquiv, CoxHomogenization.linearEquiv]

/-- [source] CLS2011 [locator] Proposition 5.4.1(b), full prescribed-comparison target.
[relation] the actual divisor section module has the specified Laurent realization and the specified homogenization is bijective.
[status] statement; unproved [scope] these assertions give the constructed global-section/Cox equivalence with its monomial formula. -/
def fullComparisonStatement : Prop :=
  CoxRing.NoTorusFactor R → chartOpenImmersionStatement ℂ fan hc → chartCoverStatement ℂ fan hc →
    Nonempty (LaurentComparison R hc hρ hDVR a) ∧ Function.Bijective (CoxHomogenization.homogenize R a)

end Toric.FullBook.GeometricHomogenization
