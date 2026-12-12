module

public import Toric.FullBook.ToricWallIntersections

/-! # The unique integral smooth wall relation and its actual intersections -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements

namespace Toric.FullBook.SmoothWallIntersections

variable {n : ℕ} (fan : FiniteRationalFan n) (R : RayEnumeration fan)
variable (W : ToricWalls.Wall fan) (A : ToricWallRelations.Layout fan R W)

/-- [source] CLS2011 [locator] normalized integral wall relation (6.4.6).
[relation] ORIGINAL integer coefficients, zero off the ORIGINAL wall union, coefficient ONE on BOTH original opposite rays, and the exact original primitive-vector zero relation.
[status] structure definition [scope] existence and uniqueness under the original smooth-fan hypothesis are separate targets; actual intersections are not fields of the relation. -/
structure NormalizedRelation where
  coefficient : Fin R.count → ℤ
  outside : ∀ ρ, ρ ∉ ToricWallRelations.support fan R W A → coefficient ρ = 0
  leftOne : coefficient A.leftRay = 1
  rightOne : coefficient A.rightRay = 1
  equation : ToricRayClasses.alphaStar fan R (fun ρ => (coefficient ρ : ℝ)) = 0

/-- [source] CLS2011 [locator] (6.4.6) as a wall relation of (6.4.4).
[relation] the ORIGINAL normalized integral coefficients give an ACTUAL real wall relation with both positive opposite coefficients.
[status] proved construction [scope] the original coefficient values and zero equation are retained exactly. -/
def toReal (q : NormalizedRelation fan R W A) : ToricWallRelations.Relation fan R W A where
  coefficient ρ := (q.coefficient ρ : ℝ)
  outside ρ hρ := by simp only [q.outside ρ hρ, Int.cast_zero]
  leftPositive := by simpa only [q.leftOne, Int.cast_one] using (zero_lt_one : (0 : ℝ) < 1)
  rightPositive := by simpa only [q.rightOne, Int.cast_one] using (zero_lt_one : (0 : ℝ) < 1)
  equation := q.equation

/-- [source] CLS2011 [locator] coefficient preservation from (6.4.6) to (6.4.4).
[relation] every underlying real wall coefficient is EXACTLY the cast of its ORIGINAL normalized integer coefficient.
[status] proved [scope] no rescaling or arbitrary real wall relation is inserted. -/
theorem toReal_coefficient (q : NormalizedRelation fan R W A) (ρ : Fin R.count) :
    (toReal fan R W A q).coefficient ρ = (q.coefficient ρ : ℝ) := rfl

/-- [source] CLS2011 [locator] unique integral expression (6.4.6).
[relation] any two ORIGINAL normalized integral wall relations have EXACTLY the SAME full original coefficient vector.
[status] statement; unproved [scope] smoothness is retained and equality includes all zero coordinates outside the original wall union. -/
def uniquenessStatement : Prop := IsSmooth fan →
  ∀ q t : NormalizedRelation fan R W A, q.coefficient = t.coefficient

variable (h : HasColimit (chartDiagram ℂ fan)) (G : ToricAmbientVarieties.Geometry fan h)
variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G))
variable [IsIntegral (ToricAmbientVarieties.ambient fan h G).scheme]
variable (D : ToricRayClasses.Data fan h G R)

/-- [source] CLS2011 [locator] smooth wall-intersection formulas (6.4.6)--(6.4.7).
[relation] every ACTUAL original ray-wall rational intersection equals the corresponding ORIGINAL normalized integral wall coefficient, including opposite values one and zero off the original wall union.
[status] statement; unproved [scope] the original cohomological intersection and original integer relation are constructed independently. This is a formula, not the indexed Example 6.4.6 or Example 6.4.7. -/
def formulaStatement (P : ToricWallCurves.Properties fan h W)
    (q : NormalizedRelation fan R W A) : Prop :=
  ∀ ρ : Fin R.count,
    ToricWallIntersections.number fan h G R K D W P ρ = (q.coefficient ρ : ℚ)

/-- [source] CLS2011 [locator] the smooth specialization before Example 6.4.6.
[relation] all original cone multiplicities equal one, and every original wall has its original precise layout, actual orbit curve and normalized integer relation satisfying the ACTUAL intersection formula for EVERY normalized relation.
[status] statement; unproved [scope] original wall-curve and normalized-relation nonemptiness are conclusions, preventing a vacuous universal formula. No completeness or projectivity is added. -/
def conclusions : Prop :=
  (∀ C : ConeIndex fan, ConeMultiplicities.multiplicity fan R C = 1) ∧
  ∀ W : ToricWalls.Wall fan, ∃ A : ToricWallRelations.Layout fan R W,
    Nonempty (NormalizedRelation fan R W A) ∧
    ∃ P : ToricWallCurves.Properties fan h W,
      ∀ q : NormalizedRelation fan R W A, formulaStatement fan R W A h G K D P q

/-- [source] CLS2011 [locator] equations (6.4.6)--(6.4.7) on the original smooth fan.
[relation] the ORIGINAL smooth fan satisfies all actual normalized integral wall-intersection conclusions.
[status] statement; unproved [scope] no support, completeness or projectivity restriction is added to the original smooth domain. -/
def fullStatement : Prop := IsSmooth fan → conclusions fan R h G K D

/-- [source] CLS2011 [locator] original-fan form of the smooth wall-intersection specialization.
[relation] the ORIGINAL fan supplies its actual geometry and numerical context, and smoothness yields original exact Q-Cartier ray lifts, actual wall curves and original normalized integer intersection formulas.
[status] statement; unproved [scope] all geometric/numerical/relation existence is concluded, not supplied as a desired certificate. -/
def originalInputStatement : Prop := ∃ h : HasColimit (chartDiagram ℂ fan),
  ∃ G : ToricAmbientVarieties.Geometry fan h,
    letI : IsIntegral (ToricAmbientVarieties.ambient fan h G).scheme :=
      (ToricAmbientVarieties.ambient fan h G).integral
    ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G),
      IsSmooth fan → ∃ D : ToricRayClasses.Data fan h G R,
        conclusions fan R h G K D

end Toric.FullBook.SmoothWallIntersections
