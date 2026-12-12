module

public import Toric.FullBook.ToricSplitBundles
public import Toric.FullBook.CoherentSheaves

/-! # The dual Cartier family required by the projectivization convention -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.DualCartierFamilies

open FanoMirrorStatements FanSchemeStatements PolytopeSupportStatements
open ToricBoundaryStatements ToricCartierStatements

variable {n r : ℕ} (fan : FiniteRationalFan n) (R : RayEnumeration fan)
variable (a : Fin r → DivisorCoefficients R) (d : ∀ i, LocalCartierData fan R (a i))

/-- [source] CLS2011 [locator] direct sum O(-D_i) before Proposition 7.3.3.
[relation] negate every original divisor coefficient family.
[status] construction [scope] retains the same ray enumeration. -/
def coefficients : Fin r → DivisorCoefficients R := fun i => -a i

/-- [source] CLS2011 [locator] the local support functions of the dual Cartier family.
[relation] negate the original local support exponents with their ray equations proved.
[status] construction [scope] the resulting positive lifted rays belong to the dual vector bundle. -/
def localData (i : Fin r) : LocalCartierData fan R (coefficients fan R a i) where
  linearPart σ := -(d i).linearPart σ
  localEquation σ := by
    intro ρ hρ
    have h := congrArg Neg.neg ((d i).localEquation σ ρ hρ)
    simpa [coefficients, pairing, Finset.sum_neg_distrib] using h

variable (hB : HasColimit (chartDiagram ℂ fan))
variable [IsIntegral (gluedFanScheme ℂ fan hB)]
variable [IsOpenImmersion (fanTorusInclusion ℂ fan hB)]
variable (ho : chartOpenImmersionStatement ℂ fan hB) (hc : chartCoverStatement ℂ fan hB)
variable (hu : ∀ i, localEquationsUnitOnOverlapStatement ℂ fan hB R (a i) (d i) ho)
variable (hnu : ∀ i, localEquationsUnitOnOverlapStatement ℂ fan hB R
  (coefficients fan R a i) (localData fan R a d i) ho)

/-- [source] CLS2011 [locator] E=direct sum O(D_i) before Proposition 7.3.3.
[relation] the actual original Cartier direct-sum sheaf.
[status] construction [scope] uses the previously constructed finite sheaf biproduct. -/
def positiveSum : (gluedFanScheme ℂ fan hB).Modules :=
  ToricSplitBundles.sectionSheaf fan R a d hB ho hc hu

/-- [source] CLS2011 [locator] the section sheaf of V_E before Proposition 7.3.3.
[relation] the actual Cartier direct sum O(-D_i), with negated local equations.
[status] construction [scope] negative Cartier gluing is a separate explicit geometric input. -/
def negativeSum : (gluedFanScheme ℂ fan hB).Modules :=
  ToricSplitBundles.sectionSheaf fan R (coefficients fan R a) (localData fan R a d) hB ho hc hnu

/-- [source] CLS2011 [locator] the dual bundle convention before Proposition 7.3.3.
[relation] the actual negative Cartier sum is isomorphic to the actual dual of the original sum.
[status] statement; unproved [scope] does not define the negative sum to be the dual sheaf. -/
def dualComparisonStatement : Prop := Nonempty
  (negativeSum fan R a d hB ho hc hnu ≅
    CoherentSheaves.dualSheaf (gluedFanScheme ℂ fan hB) (positiveSum fan R a d hB ho hc hu))

end Toric.FullBook.DualCartierFamilies
