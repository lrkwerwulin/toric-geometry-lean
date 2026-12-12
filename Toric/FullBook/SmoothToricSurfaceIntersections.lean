module

public import Toric.FullBook.CompleteToricSurfaces

/-! # Original cyclic self-intersection formulas and positivity on smooth complete toric surfaces -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.CartierDivisorStatements
open scoped BigOperators Classical

namespace Toric.FullBook.SmoothToricSurfaceIntersections

variable (fan : FiniteRationalFan 2) (R : RayEnumeration fan)
variable (h : HasColimit (chartDiagram ℂ fan)) (G : ToricAmbientVarieties.Geometry fan h)
variable [IsIntegral (gluedFanScheme ℂ fan h)]
variable [IsIntegral (ToricAmbientVarieties.ambient fan h G).scheme]

/-- [source] CLS2011 [locator] ORIGINAL Cartier prime divisors in the SMOOTH part of Example 6.4.7.
[relation] SAME native exact original ray Weil/Cartier lifts, with EVERY original positive multiplier equal to ONE.
[status] structure definition [scope] no original self-intersection, chosen coefficient b_i, curve basis or positivity criterion is a field. Smoothness implies existence as a conclusion below. -/
structure CartierRays where
  rays : ToricRayClasses.Data fan h G R
  one : ∀ ρ : Fin R.count, (rays.multiple ρ).multiplier = 1

variable (J : CartierRays fan R h G) (T : CompleteToricSurfaces.Realization fan R h)
variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G))

/-- [source] CLS2011 [locator] ORIGINAL D_i in Example 6.4.7.
[relation] the ORIGINAL multiplier-one actual Cartier ray divisor at the EXACT original cyclic label.
[status] construction [scope] every original Weil order is fixed by the native exact lift, not by a desired intersection number. -/
def divisor (i : Fin R.count) : CartierDivisor (ToricAmbientVarieties.ambient fan h G).scheme :=
  (J.rays.multiple (T.cycle.order i)).divisor

/-- [source] CLS2011 [locator] ORIGINAL sum_i a_i D_i in Example 6.4.7.
[relation] the ACTUAL original Cartier sum with the ORIGINAL cyclic integer coefficients.
[status] construction [scope] no nefness/ample property is defined by the proposed coefficient test. -/
def coefficientDivisor (a : Fin R.count → ℤ) : CartierDivisor (ToricAmbientVarieties.ambient fan h G).scheme :=
  ∑ i, a i • divisor fan R h G J T i

/-- [source] CLS2011 [locator] ORIGINAL geometric D_i dot D_j in Example 6.4.7.
[relation] the ACTUAL integer cohomological normalization-pullback intersection with the ORIGINAL canonical complete ray curve.
[status] construction [scope] retains the original Cartier divisor, original closed curve and actual original normalization map; no cyclic matrix coefficient is assigned as the degree. -/
def number (i j : Fin R.count) : ℤ :=
  CurveIntersections.number (ToricAmbientVarieties.ambient fan h G)
    (CompleteToricSurfaces.curve fan R h G T j)
    (K.normalization (CompleteToricSurfaces.curve fan R h G T j)) (divisor fan R h G J T i)

/-- [source] CLS2011 [locator] ORIGINAL b_i=D_i^2 in Example 6.4.7.
[relation] the ORIGINAL self coefficient is the ALREADY CONSTRUCTED actual cohomological self-intersection number.
[status] construction [scope] b_i is not an arbitrary integer selected to satisfy the desired wall relation. -/
def selfIntersection (i : Fin R.count) : ℤ := number fan R h G J T K i i

/-- [source] CLS2011 [locator] ORIGINAL cyclic wall relation in the smooth part of Example 6.4.7.
[relation] original previous vector plus ACTUAL original self-intersection times original current vector plus original next vector is ZERO.
[status] statement; unproved [scope] previous/next are exact wrap-around indices in the original exhaustive clockwise cycle. -/
def wallRelationStatement : Prop := ∀ i : Fin R.count,
  ToricSurfaceCycles.vector fan R T.cycle
      (ToricSurfaceCycles.previousIndex R.count T.cycle.atLeastThree i) +
    selfIntersection fan R h G J T K i • ToricSurfaceCycles.vector fan R T.cycle i +
    ToricSurfaceCycles.vector fan R T.cycle
      (ToricSurfaceCycles.nextIndex R.count T.cycle.atLeastThree i) = 0

/-- [source] CLS2011 [locator] ORIGINAL a_(i-1)+b_i*a_i+a_(i+1) in Example 6.4.7.
[relation] the original cyclic expression uses the ACTUAL original self-intersection, not freely supplied wall coefficients.
[status] construction [scope] every original index and integer divisor coefficient is retained. -/
def cyclicValue (a : Fin R.count → ℤ) (i : Fin R.count) : ℤ :=
  a (ToricSurfaceCycles.previousIndex R.count T.cycle.atLeastThree i) +
    selfIntersection fan R h G J T K i * a i +
    a (ToricSurfaceCycles.nextIndex R.count T.cycle.atLeastThree i)

/-- [source] CLS2011 [locator] ORIGINAL D dot D_i formula in Example 6.4.7.
[relation] for EVERY original integer coefficient divisor and EVERY original ray curve, ACTUAL normalization-pullback cohomological intersection equals the exact original cyclic expression.
[status] statement; unproved [scope] the geometric number and original cyclic expression were constructed independently. -/
def formulaStatement : Prop := ∀ (a : Fin R.count → ℤ) (i : Fin R.count),
  CurveIntersections.number (ToricAmbientVarieties.ambient fan h G)
    (CompleteToricSurfaces.curve fan R h G T i)
    (K.normalization (CompleteToricSurfaces.curve fan R h G T i))
    (coefficientDivisor fan R h G J T a) = cyclicValue fan R h G J T K a i

/-- [source] CLS2011 [locator] BOTH nef and ample tests in the smooth part of Example 6.4.7.
[relation] ACTUAL ALL-curve nefness is equivalent to all original cyclic numbers being nonnegative, and ACTUAL projective-embedding ampleness to all being STRICTLY positive.
[status] statement; unproved [scope] independent geometric predicates are retained. Completeness AND smoothness remain premises of the full source statement, not properties defined by these desired tests. -/
def positivityStatement : Prop := ∀ a : Fin R.count → ℤ,
  (NefDivisors.IsNef (ToricAmbientVarieties.ambient fan h G) K
      (coefficientDivisor fan R h G J T a) ↔ ∀ i : Fin R.count, 0 ≤ cyclicValue fan R h G J T K a i) ∧
  (VeryAmple.IsAmpleDivisor (ToricAmbientVarieties.ambient fan h G).scheme
      (ToricAmbientVarieties.ambient fan h G).base (coefficientDivisor fan R h G J T a) ↔
        ∀ i : Fin R.count, 0 < cyclicValue fan R h G J T K a i)

/-- [source] CLS2011 [locator] the ORIGINAL smooth complete surface portion of Example 6.4.7.
[relation] original COMPLETE and SMOOTH hypotheses yield NONEMPTY original curve/cycle data and ONE family of original multiplier-one Cartier rays satisfying ALL actual wall/intersection/positivity assertions for EVERY original exhaustive cycle.
[status] statement; unproved [scope] no desired self coefficients, matrix or numerical function is supplied as input, and empty-cycle vacuity is excluded by an explicit existence conclusion. -/
def fullStatement : Prop := IsComplete fan → IsSmooth fan →
  Nonempty (CompleteToricSurfaces.Realization fan R h) ∧
  ∃ J : CartierRays fan R h G, ∀ T : CompleteToricSurfaces.Realization fan R h,
    wallRelationStatement fan R h G J T K ∧ formulaStatement fan R h G J T K ∧
    positivityStatement fan R h G J T K

/-- [source] CLS2011 [locator] ORIGINAL input form of the smooth complete surface assertions in Example 6.4.7.
[relation] ORIGINAL fan/ray enumeration supplies actual original geometry and normalization context satisfying every original actual cyclic formula under the exact complete/smooth source hypotheses.
[status] statement; unproved [scope] all original Cartier/cycle/curve data are conclusions, with no arbitrary b_i, replacement curve model or desired positivity certificate assumed. -/
def originalInputStatement : Prop := ∃ h : HasColimit (chartDiagram ℂ fan),
  ∃ G : ToricAmbientVarieties.Geometry fan h,
    letI : IsIntegral (gluedFanScheme ℂ fan h) := G.integralNormal.1
    letI : IsIntegral (ToricAmbientVarieties.ambient fan h G).scheme :=
      (ToricAmbientVarieties.ambient fan h G).integral
    ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G),
      fullStatement fan R h G K

end Toric.FullBook.SmoothToricSurfaceIntersections
