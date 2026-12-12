module

public import Toric.FullBook.ToricConeTheorems
public import Toric.FullBook.RationalCurveIntersections
public import Toric.FullBook.ToricDivisors
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Actual Q-Cartier ray classes and the fixed maps of CLS 6.4.1 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ToricBoundaryStatements
open scoped BigOperators

namespace Toric.FullBook.ToricRayClasses

variable {n : ℕ} (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram ℂ fan))
variable (G : ToricAmbientVarieties.Geometry fan h) (R : RayEnumeration fan)

/-- [source] CLS2011 [locator] the original invariant D_rho in Proposition 6.4.1 and Q-Cartierness before it.
[relation] actual ray-point geometry and positive Cartier lifts of the ORIGINAL actual ray Weil divisors, with every ORIGINAL order coefficient fixed.
[status] structure definition [scope] no divisor class, numerical vector or intersection map is a field. Existence is a conclusion under simpliciality. -/
structure Data where
  codimension : rayCodimensionStatement ℂ fan h R
  injective : rayPointInjectivityStatement ℂ fan h R
  multiple : ∀ ρ : Fin R.count,
    RationalCurveIntersections.CartierMultiple (ToricAmbientVarieties.ambient fan h G)
      (coefficientWeilDivisor ℂ fan h R codimension (Pi.single ρ 1))

/-- [source] CLS2011 [locator] simplicial Q-Cartierness before Proposition 6.4.1, using Proposition 4.2.7.
[relation] the ORIGINAL simplicial fan has actual ray Weil divisors and exact positive Cartier coefficient lifts.
[status] statement; unproved [scope] the primitive scheme points and lifts are conclusions, not arbitrary numerical basis classes. Completeness and projectivity are not imposed. -/
def dataExistenceStatement : Prop := ToricDivisors.IsSimplicial fan → Nonempty (Data fan h G R)

/-- [source] CLS2011 [locator] alpha in Proposition 6.4.1.
[relation] evaluate the ORIGINAL real character vector against every ORIGINAL primitive ray vector.
[status] construction [scope] an actual real-linear map on the original coordinate lattice realification, with the original pairing. -/
def alpha : RealSpace n →ₗ[ℝ] (Fin R.count → ℝ) where
  toFun m ρ := realPairing m (realize (R.vector ρ))
  map_add' m l := by funext ρ; simp
  map_smul' a m := by funext ρ; simp

/-- [source] CLS2011 [locator] alpha-star(e_rho)=u_rho in Proposition 6.4.1.
[relation] the ORIGINAL finite real linear-combination map of the actual primitive ray vectors.
[status] construction [scope] no arbitrary map to the cocharacter space is supplied. -/
def alphaStar : (Fin R.count → ℝ) →ₗ[ℝ] RealSpace n :=
  Fintype.linearCombination ℝ (fun ρ => realize (R.vector ρ))

/-- [source] CLS2011 [locator] alpha-star(e_rho)=u_rho in Proposition 6.4.1.
[relation] the FIXED original ray map has exactly the specified value on every standard basis vector.
[status] proved [scope] original primitive ray vectors, not dimension-only matching. -/
theorem alphaStar_basis (ρ : Fin R.count) : alphaStar fan R (Pi.single ρ 1) = realize (R.vector ρ) := by
  simp [alphaStar, Fintype.linearCombination_apply_single]

variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G))
variable (D : Data fan h G R)

/-- [source] CLS2011 [locator] the actual real class [D_rho] in Proposition 6.4.1.
[relation] divide the ORIGINAL actual Cartier multiple class by its positive multiplier in the ORIGINAL numerical real tensor space.
[status] construction [scope] every Cartier coefficient equals that multiple of the ORIGINAL actual ray Weil divisor; no arbitrary real divisor basis is used. -/
def basisClass (ρ : Fin R.count) : NumericalSpaces.DivisorSpace (ToricAmbientVarieties.ambient fan h G) K :=
  (1 / ((D.multiple ρ).multiplier : ℝ)) •
    NumericalSpaces.divisorClass (ToricAmbientVarieties.ambient fan h G) K (D.multiple ρ).divisor

/-- [source] CLS2011 [locator] beta(e_rho)=[D_rho] in Proposition 6.4.1.
[relation] the actual real linear-combination map of the ORIGINAL Q-Cartier ray classes.
[status] construction [scope] the target is the original numerical tensor space; actual sheaf-Picard comparison is supplied separately by PicardLattices. -/
def beta : (Fin R.count → ℝ) →ₗ[ℝ]
    NumericalSpaces.DivisorSpace (ToricAmbientVarieties.ambient fan h G) K :=
  Fintype.linearCombination ℝ (basisClass fan h G R K D)

/-- [source] CLS2011 [locator] beta(e_rho)=[D_rho] in Proposition 6.4.1.
[relation] the constructed beta has its prescribed ORIGINAL actual Q-Cartier ray class on every standard basis vector.
[status] proved [scope] no arbitrary basis identification is assumed. -/
theorem beta_basis (ρ : Fin R.count) : beta fan h G R K D (Pi.single ρ 1) =
    basisClass fan h G R K D ρ := by
  simp [beta, Fintype.linearCombination_apply_single]

/-- [source] CLS2011 [locator] D_rho dot C used in beta-star of Proposition 6.4.1.
[relation] the ORIGINAL rational cohomological normalization-pullback intersection of the actual ray Weil divisor with the actual original complete curve.
[status] construction [scope] the numerator is the actual Cartier lift intersection and the denominator its positive multiplier, precisely equation (6.3.1). -/
def rayIntersection (C : CompleteCurves.Curve (ToricAmbientVarieties.ambient fan h G))
    (ρ : Fin R.count) : ℚ :=
  RationalCurveIntersections.number (ToricAmbientVarieties.ambient fan h G) C (K.normalization C)
    (coefficientWeilDivisor ℂ fan h R D.codimension (Pi.single ρ 1)) (D.multiple ρ)

variable (P : NumericalSpaces.Pairing (ToricAmbientVarieties.ambient fan h G) K)

/-- [source] CLS2011 [locator] beta-star([C])=(D_rho dot C)_rho in Proposition 6.4.1.
[relation] the ACTUAL prescribed intersection pairing evaluates each ORIGINAL Q-Cartier ray class on the original numerical curve vector.
[status] construction [scope] every coordinate is fixed by the original ray class and original representative-constrained pairing; no arbitrary coefficient functional is supplied. -/
def betaStar : NumericalSpaces.CurveSpace (ToricAmbientVarieties.ambient fan h G) K →ₗ[ℝ]
    (Fin R.count → ℝ) :=
  LinearMap.pi (fun ρ : Fin R.count => P.map (basisClass fan h G R K D ρ))

/-- [source] CLS2011 [locator] beta-star([C])=(D_rho dot C)_rho in Proposition 6.4.1.
[relation] EVERY original curve generator has the ORIGINAL actual rational Q-Cartier ray intersections as its exact beta-star coordinates.
[status] statement; unproved [scope] compares the already constructed map and already constructed cohomological rational numbers, not an arbitrary numerical description chosen as input. -/
def betaStarCurveStatement : Prop :=
  ∀ (C : CompleteCurves.Curve (ToricAmbientVarieties.ambient fan h G)) (ρ : Fin R.count),
    betaStar fan h G R K D P
      (NumericalSpaces.curveClass (ToricAmbientVarieties.ambient fan h G) K C) ρ =
        (rayIntersection fan h G R K D C ρ : ℝ)

end Toric.FullBook.ToricRayClasses
