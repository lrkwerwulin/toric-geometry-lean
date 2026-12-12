module

public import Toric.FullBook.GeometricHomogenization
public import Toric.FullBook.CoxHomogenizationProducts

/-! # Multiplication on actual global divisor sections

The Laurent comparisons retain their rational-function formulas. Thus
transporting the concrete Laurent product constructs the geometric product,
and its pointwise rational multiplication rule can be checked independently
of the still-unproved homogenization compatibility target.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.PolytopeSupportStatements
open scoped TensorProduct

namespace Toric.FullBook.GeometricCoxProducts

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)
variable (hc : HasColimit (chartDiagram ℂ fan))
variable [IsIntegral (gluedFanScheme ℂ fan hc)] [IsLocallyNoetherian (gluedFanScheme ℂ fan hc)]
variable (hρ : Toric.ToricBoundaryStatements.rayCodimensionStatement ℂ fan hc R)
variable (hDVR : ∀ p : WeilDivisors.PrimeDivisor (gluedFanScheme ℂ fan hc),
  IsDiscreteValuationRing (WeilDivisors.primeLocalRing (gluedFanScheme ℂ fan hc) p))
variable [IsOpenImmersion (Toric.ToricBoundaryStatements.fanTorusInclusion ℂ fan hc)]
variable (a b : DivisorCoefficients R)

/-- [source] CLS2011 [locator] upper arrow of equation (5.4.3).
[relation] the actual linear multiplication map on global divisor sections, transported from the supported Laurent product through comparisons fixing every rational value.
[status] construction [scope] the three Laurent comparison existence claims remain explicit inputs. -/
def tensorProduct
    (LA : GeometricHomogenization.LaurentComparison R hc hρ hDVR a)
    (LB : GeometricHomogenization.LaurentComparison R hc hρ hDVR b)
    (LAB : GeometricHomogenization.LaurentComparison R hc hρ hDVR (a + b)) :
    (GeometricHomogenization.globalSections R hc hρ hDVR a ⊗[ℂ]
      GeometricHomogenization.globalSections R hc hρ hDVR b) →ₗ[ℂ]
        GeometricHomogenization.globalSections R hc hρ hDVR (a + b) :=
  LAB.linearEquiv.toLinearMap.comp
    ((CoxHomogenizationProducts.sectionTensorProduct R a b).comp
      (TensorProduct.map LA.linearEquiv.symm.toLinearMap LB.linearEquiv.symm.toLinearMap))

/-- [source] CLS2011 [locator] the formula f tensor g maps to fg before equation (5.4.3).
[relation] the constructed tensor-product map multiplies the actual function-field values of every pair of global sections.
[status] proved [scope] uses the prescribed Laurent formulas and the actual function-field ring homomorphism. -/
theorem tensorProduct_rationalValue
    (LA : GeometricHomogenization.LaurentComparison R hc hρ hDVR a)
    (LB : GeometricHomogenization.LaurentComparison R hc hρ hDVR b)
    (LAB : GeometricHomogenization.LaurentComparison R hc hρ hDVR (a + b))
    (s : GeometricHomogenization.globalSections R hc hρ hDVR a)
    (t : GeometricHomogenization.globalSections R hc hρ hDVR b)
    (x : gluedFanScheme ℂ fan hc) :
    GeometricHomogenization.rationalValue R hc hρ hDVR (a + b)
      (tensorProduct R hc hρ hDVR a b LA LB LAB (s ⊗ₜ[ℂ] t)) x =
    GeometricHomogenization.rationalValue R hc hρ hDVR a s x *
      GeometricHomogenization.rationalValue R hc hρ hDVR b t x := by
  change GeometricHomogenization.rationalValue R hc hρ hDVR (a + b)
    (LAB.linearEquiv (CoxHomogenizationProducts.sectionProduct R a b
      (LA.linearEquiv.symm s) (LB.linearEquiv.symm t))) x = _
  rw [LAB.rational_formula]
  change Toric.ToricBoundaryStatements.rationalLaurentMap ℂ
    (Toric.ToricBoundaryStatements.fanTorusInclusion ℂ fan hc)
      ((LA.linearEquiv.symm s).val * (LB.linearEquiv.symm t).val) = _
  rw [map_mul, ← LA.rational_formula (LA.linearEquiv.symm s) x,
    ← LB.rational_formula (LB.linearEquiv.symm t) x]
  simp only [LinearEquiv.apply_symm_apply]

/-- [source] CLS2011 [locator] commutative diagram (5.4.3).
[relation] the actual geometric multiplication map commutes with the prescribed global-section homogenization equivalences and the Cox multiplication map.
[status] statement; unproved [scope] equality of linear maps on the whole tensor product, using the same comparisons on all three divisors. -/
def compatibilityStatement
    (LA : GeometricHomogenization.LaurentComparison R hc hρ hDVR a)
    (LB : GeometricHomogenization.LaurentComparison R hc hρ hDVR b)
    (LAB : GeometricHomogenization.LaurentComparison R hc hρ hDVR (a + b))
    (ha : Function.Bijective (CoxHomogenization.homogenize R a))
    (hb : Function.Bijective (CoxHomogenization.homogenize R b))
    (hab : Function.Bijective (CoxHomogenization.homogenize R (a + b))) : Prop :=
  (GeometricHomogenization.homogenizationEquiv R hc hρ hDVR (a + b) LAB hab).toLinearMap.comp
      (tensorProduct R hc hρ hDVR a b LA LB LAB) =
    (CoxHomogenizationProducts.coxTensorProduct R a b).comp
      (TensorProduct.map
        (GeometricHomogenization.homogenizationEquiv R hc hρ hDVR a LA ha).toLinearMap
        (GeometricHomogenization.homogenizationEquiv R hc hρ hDVR b LB hb).toLinearMap)

/-- [source] CLS2011 [locator] equation (5.4.1), read in the inverse direction.
[relation] the actual global-section isomorphism from O(D) to O(D+div(chi^m)), induced by the specified Laurent exponent translation by -m.
[status] construction [scope] the prescribed Laurent realizations remain explicit; the sign follows the divisor inequality convention. -/
def principalEquiv (m : Toric.Lattice n)
    (LA : GeometricHomogenization.LaurentComparison R hc hρ hDVR a)
    (LC : GeometricHomogenization.LaurentComparison R hc hρ hDVR (a + principalCoefficients R m)) :
    GeometricHomogenization.globalSections R hc hρ hDVR a ≃ₗ[ℂ]
      GeometricHomogenization.globalSections R hc hρ hDVR (a + principalCoefficients R m) :=
  (LA.linearEquiv.symm.trans (DivisorialModuleStatements.principalSectionEquiv R a m)).trans
    LC.linearEquiv

/-- [source] CLS2011 [locator] principal-section multiplication in equation (5.4.1).
[relation] the constructed geometric principal equivalence multiplies rational values by chi^(-m).
[status] proved conditional comparison [scope] the sole additional premise is the separately stated formula for the existing concrete Laurent principalSectionEquiv. -/
theorem principalEquiv_rationalValue (m : Toric.Lattice n)
    (LA : GeometricHomogenization.LaurentComparison R hc hρ hDVR a)
    (LC : GeometricHomogenization.LaurentComparison R hc hρ hDVR (a + principalCoefficients R m))
    (h : DivisorialModuleStatements.principalSectionFormulaStatement (k := ℂ) R a m)
    (s : GeometricHomogenization.globalSections R hc hρ hDVR a)
    (x : gluedFanScheme ℂ fan hc) :
    GeometricHomogenization.rationalValue R hc hρ hDVR (a + principalCoefficients R m)
      (principalEquiv R hc hρ hDVR a m LA LC s) x =
    Toric.ToricBoundaryStatements.rationalLaurentMap ℂ
      (Toric.ToricBoundaryStatements.fanTorusInclusion ℂ fan hc) (Toric.chi (-m)) *
      GeometricHomogenization.rationalValue R hc hρ hDVR a s x := by
  change GeometricHomogenization.rationalValue R hc hρ hDVR (a + principalCoefficients R m)
    (LC.linearEquiv (DivisorialModuleStatements.principalSectionEquiv R a m
      (LA.linearEquiv.symm s))) x = _
  rw [LC.rational_formula, h (LA.linearEquiv.symm s), map_mul,
    ← LA.rational_formula (LA.linearEquiv.symm s) x]
  simp only [LinearEquiv.apply_symm_apply]

/-- [source] CLS2011 [locator] commutative diagram (5.4.2).
[relation] the geometric principal equivalence preserves the prescribed homogenized Cox polynomial for every global section.
[status] statement; unproved [scope] both coefficient classes are interpreted in the same actual Cox ring; equality is not replaced by existence of unrelated isomorphisms. -/
def principalCompatibilityStatement (m : Toric.Lattice n)
    (LA : GeometricHomogenization.LaurentComparison R hc hρ hDVR a)
    (LC : GeometricHomogenization.LaurentComparison R hc hρ hDVR (a + principalCoefficients R m))
    (ha : Function.Bijective (CoxHomogenization.homogenize R a))
    (hc' : Function.Bijective (CoxHomogenization.homogenize R (a + principalCoefficients R m))) : Prop :=
  ∀ s, ((GeometricHomogenization.homogenizationEquiv R hc hρ hDVR (a + principalCoefficients R m)
      LC hc' (principalEquiv R hc hρ hDVR a m LA LC s)).val : CoxRing.Ring R) =
    (GeometricHomogenization.homogenizationEquiv R hc hρ hDVR a LA ha s).val

end Toric.FullBook.GeometricCoxProducts
