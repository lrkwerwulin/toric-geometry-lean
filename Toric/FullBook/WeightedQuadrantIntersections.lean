module

public import Toric.FullBook.WeightedQuadrantFan
public import Toric.FullBook.WallIntersectionFormula

/-! # Actual Cartier and rational intersections in CLS Examples 6.3.9 and 6.4.5 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements
open Toric.ToricBoundaryStatements Toric.PolytopeSupportStatements Toric.ToricCartierStatements
open Toric.CartierDivisorStatements

namespace Toric.FullBook.WeightedQuadrantIntersections

variable (A : WeightedQuadrantFan.Data) (h : HasColimit (chartDiagram ℂ A.fan))
variable (G : ToricAmbientVarieties.Geometry A.fan h)
variable [IsIntegral (gluedFanScheme ℂ A.fan h)]
variable [IsIntegral (ToricAmbientVarieties.ambient A.fan h G).scheme]
variable [IsOpenImmersion (fanTorusInclusion ℂ A.fan h)]
variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient A.fan h G))
local instance : IsLocallyNoetherian (ToricAmbientVarieties.ambient A.fan h G).scheme :=
  CompleteCurves.locallyNoetherian (ToricAmbientVarieties.ambient A.fan h G)

/-- [source] CLS2011 [locator] D=aD_1+bD_2+cD_0 in Example 6.3.9.
[relation] the ACTUAL original coefficient Weil divisor on the exact original fan scheme, with coefficients c,a,b at labels 0,1,2.
[status] construction [scope] uses original scheme ray points and codimension-one support; not an abstract divisor coefficient vector. -/
def weilDivisor (hc : rayCodimensionStatement ℂ A.fan h A.rays) (a b c : ℤ) :
    AlgebraicCycle.weilDivisors (ToricAmbientVarieties.ambient A.fan h G).scheme ℤ :=
  coefficientWeilDivisor ℂ A.fan h A.rays hc (WeightedQuadrantFan.coefficients A a b c)

/-- [source] CLS2011 [locator] the geometric Cartier congruence in Example 6.3.9.
[relation] the ACTUAL original Weil divisor is locally principal if and only if 2a+3b is congruent to c modulo SIX.
[status] statement; unproved [scope] Cartierness is the independent actual local-order predicate, not defined by congruence or local character existence. -/
def cartierCriterionStatement (hc : rayCodimensionStatement ℂ A.fan h A.rays) : Prop :=
  ∀ a b c : ℤ, WeilDivisors.IsCartier (ToricAmbientVarieties.ambient A.fan h G).scheme
    (weilDivisor A h G hc a b c) ↔ WeightedQuadrantFan.Congruence a b c

variable (P : ToricWallCurves.Properties A.fan h A.wall)

/-- [source] CLS2011 [locator] the curve C=V(tau) in Example 6.3.9.
[relation] the ACTUAL canonical reduced orbit curve of the ORIGINAL wall with ray (2,3).
[status] construction [scope] the closed support, original scheme inclusion and normalization are the already defined actual objects. -/
def curve : CompleteCurves.Curve (ToricAmbientVarieties.ambient A.fan h G) :=
  ToricWallCurves.curve A.fan h A.wall G P

/-- [source] CLS2011 [locator] the extension to ALL integer coefficients in Example 6.3.9.
[relation] EVERY original coefficient divisor is actually Q-Cartier and admits an EXACT positive Cartier lift, and EVERY such original lift has its ORIGINAL cohomological rational intersection equal to (2a+3b-c)/6.
[status] statement; unproved [scope] rational values are actual normalization-pullback integer degrees divided by the positive original multiplier, not numerical values assigned by definition. Lift existence is a conclusion, preventing vacuity. -/
def rationalFormulaStatement (hc : rayCodimensionStatement ℂ A.fan h A.rays) : Prop :=
  ∀ a b c : ℤ,
    RationalCurveIntersections.IsQCartier (ToricAmbientVarieties.ambient A.fan h G)
      (weilDivisor A h G hc a b c) ∧
    Nonempty (RationalCurveIntersections.CartierMultiple (ToricAmbientVarieties.ambient A.fan h G)
      (weilDivisor A h G hc a b c)) ∧
    ∀ M : RationalCurveIntersections.CartierMultiple (ToricAmbientVarieties.ambient A.fan h G)
        (weilDivisor A h G hc a b c),
      RationalCurveIntersections.number (ToricAmbientVarieties.ambient A.fan h G)
        (curve A h G P) (K.normalization (curve A h G P)) (weilDivisor A h G hc a b c) M =
          WeightedQuadrantFan.value a b c

/-- [source] CLS2011 [locator] the Cartier-character pairing computation in Example 6.3.9.
[relation] EVERY original integral local Cartier presentation assembles its ACTUAL original divisor and its ACTUAL integer curve intersection, cast to Q, is the prescribed original slope (2a+3b-c)/6.
[status] statement; unproved [scope] actual overlap-unit compatibility is an existence conclusion. Original local characters, geometry and cohomological degrees are retained independently of the arithmetic expression. -/
def cartierFormulaStatement : Prop := ∀ (a b c : ℤ)
  (d : LocalCartierData A.fan A.rays (WeightedQuadrantFan.coefficients A a b c)),
    ∃ hu : localEquationsUnitOnOverlapStatement ℂ A.fan h A.rays
        (WeightedQuadrantFan.coefficients A a b c) d G.charts,
      (CurveIntersections.number (ToricAmbientVarieties.ambient A.fan h G)
        (curve A h G P) (K.normalization (curve A h G P))
        (toricCartierDivisor ℂ A.fan h A.rays (WeightedQuadrantFan.coefficients A a b c)
          d G.charts G.cover hu) : ℚ) = WeightedQuadrantFan.value a b c

/-- [source] CLS2011 [locator] the three explicit geometric intersections in Examples 6.3.9 and 6.4.5.
[relation] ORIGINAL actual ray intersections at original labels 1,2,0 are respectively 1/3,1/2,-1/6.
[status] statement; unproved [scope] these are the actual original Q-Cartier ray-divisor numbers on the actual original wall curve, not just the formal positive ray relation. -/
def rayNumbersStatement (D : ToricRayClasses.Data A.fan h G A.rays) : Prop :=
  ToricWallIntersections.number A.fan h G A.rays K D A.wall P (WeightedQuadrantFan.rayIndex A 1) = 1 / 3 ∧
  ToricWallIntersections.number A.fan h G A.rays K D A.wall P (WeightedQuadrantFan.rayIndex A 2) = 1 / 2 ∧
  ToricWallIntersections.number A.fan h G A.rays K D A.wall P (WeightedQuadrantFan.rayIndex A 0) = -(1 / 6)

/-- [source] CLS2011 [locator] ALL explicit assertions of Examples 6.3.9 and 6.4.5 on their ORIGINAL prescribed fan.
[relation] the original fan support, congruence, actual local character parts, original integral basis/lift, ACTUAL subgroup multiplicities, actual geometric Cartier criterion and ALL actual Cartier/rational intersection formulas hold together.
[status] statement; unproved [scope] the ORIGINAL complete wall curve and exact ray lifts are existence conclusions, with no ambient completeness/projectivity premise. -/
def fullStatement : Prop :=
  WeightedQuadrantFan.supportStatement A ∧ WeightedQuadrantFan.localCartierStatement A ∧
  WeightedQuadrantFan.localPartsStatement A ∧ WeightedQuadrantFan.basisStatement ∧
  WeightedQuadrantFan.liftStatement A ∧ WeightedQuadrantFan.multiplicitiesStatement A ∧
  ∃ D : ToricRayClasses.Data A.fan h G A.rays,
    cartierCriterionStatement A h G D.codimension ∧
    ∃ P : ToricWallCurves.Properties A.fan h A.wall,
      rationalFormulaStatement A h G K P D.codimension ∧
      cartierFormulaStatement A h G K P ∧ rayNumbersStatement A h G K P D

/-- [source] CLS2011 [locator] Examples 6.3.9 and 6.4.5 from the ORIGINAL fixed displayed vectors.
[relation] the exact prescribed fan, actual original colimit geometry, normalization context, actual ray divisor lifts and original wall curve exist and satisfy ALL explicit source assertions.
[status] statement; unproved [scope] no input fan, numerical pairing, abstract curve, assigned intersection number or desired multiplicity is supplied. -/
def originalInputStatement : Prop := ∃ A : WeightedQuadrantFan.Data,
  ∃ h : HasColimit (chartDiagram ℂ A.fan), ∃ G : ToricAmbientVarieties.Geometry A.fan h,
    letI : IsIntegral (gluedFanScheme ℂ A.fan h) := G.integralNormal.1
    letI : IsIntegral (ToricAmbientVarieties.ambient A.fan h G).scheme :=
      (ToricAmbientVarieties.ambient A.fan h G).integral
    letI : IsOpenImmersion (fanTorusInclusion ℂ A.fan h) := G.torusOpen
    ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient A.fan h G),
      fullStatement A h G K

end Toric.FullBook.WeightedQuadrantIntersections
