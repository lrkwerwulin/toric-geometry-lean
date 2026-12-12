module

public import Toric.FullBook.ToricWallRelations
public import Toric.FullBook.ToricWallCurves

/-! # Actual rational wall intersections and original multiplicity formulas -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ConeFaceStatements

namespace Toric.FullBook.ToricWallIntersections

variable {n : ℕ} (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram ℂ fan))
variable (G : ToricAmbientVarieties.Geometry fan h) (R : RayEnumeration fan)
variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G))
variable [IsIntegral (ToricAmbientVarieties.ambient fan h G).scheme]
variable (D : ToricRayClasses.Data fan h G R)

/-- [source] CLS2011 [locator] D_rho dot V(tau) in Lemma 6.4.2 and Proposition 6.4.4.
[relation] the ORIGINAL rational normalization-pullback cohomological intersection with the ORIGINAL canonical reduced wall orbit curve.
[status] construction [scope] the ray Weil divisor, positive exact Cartier lift, original curve and normalization are the already specified actual objects; no free numerical coefficient is supplied. -/
def number (W : ToricWalls.Wall fan) (P : ToricWallCurves.Properties fan h W)
    (ρ : Fin R.count) : ℚ :=
  ToricRayClasses.rayIntersection fan h G R K D (ToricWallCurves.curve fan h W G P) ρ

/-- [source] CLS2011 [locator] equation (6.4.2), NOT the indexed Lemma 6.4.2.
[relation] EVERY original irreducible complete curve gives an exact zero relation on the ORIGINAL primitive rays using its ACTUAL rational ray-divisor intersections.
[status] statement; unproved [scope] the full target below assumes only simpliciality, WITHOUT convex support, completeness or projectivity. This is separate from the more restricted exact-sequence theorem. -/
def curveRelationStatement : Prop :=
  ∀ C : CompleteCurves.Curve (ToricAmbientVarieties.ambient fan h G),
    ToricRayClasses.alphaStar fan R (fun ρ =>
      (ToricRayClasses.rayIntersection fan h G R K D C ρ : ℝ)) = 0

variable (W : ToricWalls.Wall fan) (A : ToricWallRelations.Layout fan R W)
variable (P : ToricWallCurves.Properties fan h W)

/-- [source] CLS2011 [locator] Lemma 6.4.2; Proposition 6.4.4(b).
[relation] BOTH actual opposite-ray intersection numbers equal the ORIGINAL full-span lattice-index ratios mult(tau)/mult(sigma) and mult(tau)/mult(sigma-prime).
[status] statement; unproved [scope] all three ACTUAL native indices are required positive as conclusions, so no infinite-index zero denominator is silently accepted. -/
def oppositeStatement : Prop :=
  0 < ConeMultiplicities.multiplicity fan R W.face ∧
  0 < ConeMultiplicities.multiplicity fan R W.left ∧
  0 < ConeMultiplicities.multiplicity fan R W.right ∧
  number fan h G R K D W P A.leftRay =
    (ConeMultiplicities.multiplicity fan R W.face : ℚ) /
      (ConeMultiplicities.multiplicity fan R W.left : ℚ) ∧
  number fan h G R K D W P A.rightRay =
    (ConeMultiplicities.multiplicity fan R W.face : ℚ) /
      (ConeMultiplicities.multiplicity fan R W.right : ℚ)

/-- [source] CLS2011 [locator] Corollary 6.4.3.
[relation] if the ORIGINAL wall and opposite ray generate an ORIGINAL smooth full cone, the ACTUAL ray-wall intersection is exactly one, for either side.
[status] statement; unproved [scope] smoothness is the ORIGINAL independent integral-basis cone predicate, not imposed on the whole fan or defined by the desired intersection value. -/
def smoothConeStatement : Prop :=
  (SmoothLatticeCone W.left.val → number fan h G R K D W P A.leftRay = 1) ∧
  (SmoothLatticeCone W.right.val → number fan h G R K D W P A.rightRay = 1)

/-- [source] CLS2011 [locator] Proposition 6.4.4, including ALL of (a),(b),(c).
[relation] ACTUAL cohomological ray-wall intersections are ONE positive multiple of EVERY original wall-relation vector; outside intersections vanish, both opposite multiplicity ratios hold, and EVERY shared ray has BOTH prescribed coefficient-ratio formulas.
[status] statement; unproved [scope] numbers and wall-relation vectors were constructed independently. The two denominators use the correct left alpha and right beta signs. No completeness, convexity or projectivity is added to the simplicial full target. -/
def wallFormulaStatement : Prop :=
  (∀ ρ : Fin R.count, ρ ∉ ToricWallRelations.support fan R W A → number fan h G R K D W P ρ = 0) ∧
  oppositeStatement fan h G R K D W A P ∧
  ∀ q : ToricWallRelations.Relation fan R W A,
    (∃ c : ℝ, 0 < c ∧ ∀ ρ, (number fan h G R K D W P ρ : ℝ) = c * q.coefficient ρ) ∧
    ∀ ρ : Fin R.count, ρ ∈ PrimitiveRelations.coneRays fan R W.face →
      (number fan h G R K D W P ρ : ℝ) =
        q.coefficient ρ * (ConeMultiplicities.multiplicity fan R W.face : ℝ) /
          (q.coefficient A.leftRay * (ConeMultiplicities.multiplicity fan R W.left : ℝ)) ∧
      (number fan h G R K D W P ρ : ℝ) =
        q.coefficient ρ * (ConeMultiplicities.multiplicity fan R W.face : ℝ) /
          (q.coefficient A.rightRay * (ConeMultiplicities.multiplicity fan R W.right : ℝ))

/-- [source] CLS2011 [locator] the wall-intersection statements of section 6.4, equations (6.4.2)--(6.4.5).
[relation] all original cone indices are positive, smooth original indices equal one, every actual complete curve gives its original intersection relation, and every actual wall has its precise layout/positive relation/orbit curve satisfying ALL actual intersection formulas.
[status] statement; unproved [scope] nonemptiness of actual wall curves and wall relations is a conclusion; universal formulas cannot be discharged vacuously by omitting those objects. -/
def conclusions : Prop :=
  (∀ C : ConeIndex fan, 0 < ConeMultiplicities.multiplicity fan R C) ∧
  (∀ C : ConeIndex fan, ConeMultiplicities.smoothOneStatement fan R C) ∧
  curveRelationStatement fan h G R K D ∧
  ∀ W : ToricWalls.Wall fan, ∃ A : ToricWallRelations.Layout fan R W,
    Nonempty (ToricWallRelations.Relation fan R W A) ∧
    ∃ P : ToricWallCurves.Properties fan h W,
      oppositeStatement fan h G R K D W A P ∧
      smoothConeStatement fan h G R K D W A P ∧ wallFormulaStatement fan h G R K D W A P

/-- [source] CLS2011 [locator] Lemma 6.4.2, Corollary 6.4.3 and Proposition 6.4.4 in their original source domain.
[relation] the ORIGINAL simplicial fan satisfies all actual intersection/multiplicity assertions on its actual original curve data.
[status] statement; unproved [scope] no additional hypothesis on support, completeness or projectivity. -/
def fullStatement : Prop := ToricDivisors.IsSimplicial fan → conclusions fan h G R K D

/-- [source] CLS2011 [locator] section 6.4 original-fan form of the wall-intersection targets.
[relation] the ORIGINAL fan supplies its actual geometry/numerical context and, under simpliciality ONLY, actual Q-Cartier ray lifts and ALL actual curve/wall/multiplicity conclusions.
[status] statement; unproved [scope] no input pairing, curve, fan replacement, exact sequence or desired intersection coefficient is supplied. -/
def originalInputStatement : Prop := ∃ h : HasColimit (chartDiagram ℂ fan),
  ∃ G : ToricAmbientVarieties.Geometry fan h,
    letI : IsIntegral (ToricAmbientVarieties.ambient fan h G).scheme :=
      (ToricAmbientVarieties.ambient fan h G).integral
    ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G),
      ToricDivisors.IsSimplicial fan → ∃ D : ToricRayClasses.Data fan h G R,
        conclusions fan h G R K D

end Toric.FullBook.ToricWallIntersections
