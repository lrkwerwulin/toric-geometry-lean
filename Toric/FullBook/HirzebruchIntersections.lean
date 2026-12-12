module

public import Toric.FullBook.HirzebruchFans
public import Toric.FullBook.SheafPicardReal

/-! # Actual Hirzebruch Cartier divisors, integral Picard coordinates and curve intersections -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ToricBoundaryStatements
open Toric.CartierDivisorStatements Toric.CartierWeilStatements
open Toric.PolytopeSupportStatements Toric.ToricCartierStatements
open scoped BigOperators Classical

namespace Toric.FullBook.HirzebruchIntersections

variable (r : ℕ) (A : HirzebruchFans.Data r) (h : HasColimit (chartDiagram ℂ A.fan))
variable (G : ToricAmbientVarieties.Geometry A.fan h)
variable [IsIntegral (gluedFanScheme ℂ A.fan h)]
variable [IsIntegral (ToricAmbientVarieties.ambient A.fan h G).scheme]
local instance : IsLocallyNoetherian (ToricAmbientVarieties.ambient A.fan h G).scheme :=
  CompleteCurves.locallyNoetherian (ToricAmbientVarieties.ambient A.fan h G)

/-- [source] CLS2011 [locator] the ORIGINAL Cartier prime divisors of the smooth H_r in Examples 6.1.16 and 6.4.6.
[relation] ORIGINAL actual ray points and ACTUAL Cartier divisors with EVERY original Weil coefficient fixed to the original single-ray divisor.
[status] structure definition [scope] no Picard coordinates, desired matrix, intersection number or ampleness criterion is supplied as a field. Existence is a conclusion. -/
structure CartierRays where
  rays : ToricRayClasses.Data A.fan h G A.rays
  one : ∀ ρ : Fin A.rays.count, (rays.multiple ρ).multiplier = 1

/-- [source] CLS2011 [locator] ORIGINAL Cartier ray divisors on smooth H_r in Example 6.4.6.
[relation] use the EXACT original native Cartier lift whose original positive multiplier is ONE; native data fix EVERY original Weil coefficient.
[status] construction [scope] no duplicate divisor, coefficient cycle or extra numerical representative is substituted. -/
def CartierRays.divisor (J : CartierRays r A h G) (ρ : Fin A.rays.count) :
    CartierDivisor (ToricAmbientVarieties.ambient A.fan h G).scheme := (J.rays.multiple ρ).divisor

/-- [source] CLS2011 [locator] the original Cartier rays as positive Cartier lifts in section 6.4.
[relation] construct the ORIGINAL native ray data using the actual ray divisors with multiplier EXACTLY ONE.
[status] proved construction [scope] every native order coefficient stays the original one; no degree or coordinate functional is inserted. -/
def rayData (J : CartierRays r A h G) : ToricRayClasses.Data A.fan h G A.rays := J.rays

/-- [source] CLS2011 [locator] original four divisors AND original four complete wall curves, Examples 6.3.23 and 6.4.6.
[relation] exact original ray Cartier divisors, original prescribed fan walls and properties of their FIXED canonical reduced orbit curves.
[status] structure definition [scope] no numerical class basis, matrix, pairing or desired equality is a field. All existence is a conclusion below. -/
structure Realization where
  cartier : CartierRays r A h G
  walls : HirzebruchFans.Walls r A
  curves : ∀ i : Fin 4, ToricWallCurves.Properties A.fan h (walls.wall i)

variable (T : Realization r A h G)

/-- [source] CLS2011 [locator] ORIGINAL D_1,...,D_4 of Examples 6.1.16,6.3.23,6.4.6.
[relation] the ACTUAL Cartier ray divisor at the EXACT original displayed label.
[status] construction [scope] Lean indices 0,1,2,3 mean the source labels 1,2,3,4. -/
def divisor (i : Fin 4) : CartierDivisor (gluedFanScheme ℂ A.fan h) :=
  CartierRays.divisor r A h G T.cartier (HirzebruchFans.rayIndex r A i)

/-- [source] CLS2011 [locator] ORIGINAL C_i=V(tau_i) of Examples 6.3.23 and 6.4.6.
[relation] the ACTUAL canonical reduced orbit curve for the EXACT original wall ray.
[status] construction [scope] its original support and embedding are fixed, not a chosen parametrized curve. -/
def curve (i : Fin 4) : CompleteCurves.Curve (ToricAmbientVarieties.ambient A.fan h G) :=
  ToricWallCurves.curve A.fan h (T.walls.wall i) G (T.curves i)

/-- [source] CLS2011 [locator] D_i=V(tau_i) in Example 6.3.23.
[relation] each ORIGINAL divisor generic-ray closure is EXACTLY the ORIGINAL canonical reduced wall-curve support.
[status] statement; unproved [scope] equality concerns actual closed subsets of the original scheme, not formal matching names. -/
def supportStatement : Prop := ∀ i : Fin 4,
  rayClosedSet ℂ A.fan h A.rays (HirzebruchFans.rayIndex r A i) =
    ((curve r A h G T i).support : Set (ToricAmbientVarieties.ambient A.fan h G).scheme)

/-- [source] CLS2011 [locator] sum_i a_i D_i in Example 6.1.16.
[relation] the ACTUAL original finite Cartier-divisor sum with the ORIGINAL integer coefficients.
[status] construction [scope] no source linear equivalence or positivity criterion is assumed by the sum. -/
def coefficientDivisor (a : Fin 4 → ℤ) : CartierDivisor (gluedFanScheme ℂ A.fan h) :=
  ∑ i, a i • divisor r A h G T i

/-- [source] CLS2011 [locator] aD_3+bD_4 in Examples 6.1.16 and 6.3.23.
[relation] the ACTUAL original Cartier combination in the specific ORIGINAL basis candidates.
[status] construction [scope] their basis property is a conclusion, not a replacement coordinate group. -/
def basisDivisor (a b : ℤ) : CartierDivisor (gluedFanScheme ℂ A.fan h) :=
  a • divisor r A h G T 2 + b • divisor r A h G T 3

/-- [source] CLS2011 [locator] Pic(H_r) has ORIGINAL basis [D_3],[D_4] in Examples 6.1.16 and 6.3.23.
[relation] the ACTUAL fixed integer linear-combination map to the ORIGINAL principal-Cartier class quotient.
[status] construction [scope] not an arbitrary equivalence with Z^2; both original divisor classes are fixed first. -/
def picardBasisMap : Lattice 2 →ₗ[ℤ] CartierClassGroup (gluedFanScheme ℂ A.fan h) :=
  Fintype.linearCombination ℤ ![cartierClassMap _ (divisor r A h G T 2),
    cartierClassMap _ (divisor r A h G T 3)]

/-- [source] CLS2011 [locator] the ORIGINAL Picard basis assertion in Examples 6.1.16 and 6.3.23.
[relation] the fixed ORIGINAL Cartier basis map is bijective, and its ACTUAL native sheaf-Picard comparison gives a bijective map to the ORIGINAL invertible-sheaf isomorphism quotient as well.
[status] statement; unproved [scope] original sheaf tensor/group comparison existence is concluded; no arbitrary abstract rank-two Picard group is supplied. -/
def picardBasisStatement : Prop := Function.Bijective (picardBasisMap r A h G T) ∧
  ∃ R : SheafPicardReal.Realization (gluedFanScheme ℂ A.fan h),
    Function.Bijective (((SheafPicardReal.cartierEquiv _ R).toIntLinearEquiv.toLinearMap).comp
      (picardBasisMap r A h G T))

/-- [source] CLS2011 [locator] arbitrary divisor class formula and original ray linear equivalences in Example 6.1.16.
[relation] the ACTUAL original Cartier quotient class of sum_i a_i D_i is precisely (a_1-r*a_2+a_3)[D_3]+(a_2+a_4)[D_4].
[status] statement; unproved [scope] retains the ORIGINAL integer coefficient map and ORIGINAL quotient by principal Cartier divisors. -/
def classFormulaStatement : Prop := ∀ a : Fin 4 → ℤ,
  cartierClassMap _ (coefficientDivisor r A h G T a) =
    cartierClassMap _ (basisDivisor r A h G T (a 0 - (r : ℤ) * a 1 + a 2) (a 1 + a 3))

/-- [source] CLS2011 [locator] ORIGINAL coefficients of aD_3+bD_4 in Example 6.1.16.
[relation] the exact ORIGINAL ray coefficient function is (0,0,a,b) at original source labels 1,2,3,4.
[status] construction [scope] expressed in the SAME original native ray enumeration, with its original label bijection. -/
def basisCoefficients (a b : ℤ) : DivisorCoefficients A.rays :=
  fun ρ => ![0, 0, a, b] (HirzebruchFans.labelEquiv.symm (A.index ρ))

/-- [source] CLS2011 [locator] the FOUR original m_sigma in Example 6.1.16.
[relation] on the ORIGINAL right cones of walls 1,2,3,4, the integral Cartier characters are (0,0),(-a,0),(-a,b),(rb,b), respectively.
[status] construction [scope] source sigma_1,...,sigma_4 are matched by their explicit original ray equations, not by unavailable figure positions. -/
def rightPart (a b : ℤ) : Fin 4 → Lattice 2 :=
  ![![0, 0], ![-a, 0], ![-a, b], ![(r : ℤ) * b, b]]

variable [IsOpenImmersion (fanTorusInclusion ℂ A.fan h)]

/-- [source] CLS2011 [locator] ALL original local Cartier formulas in Example 6.1.16.
[relation] actual original integral local character data exist for EVERY aD_3+bD_4; EVERY such data has the FOUR precise original character vectors and assembles EXACTLY the already fixed original Cartier divisor.
[status] statement; unproved [scope] actual overlap-unit compatibility and representative equality are conclusions. Local functions or Cartier representatives are not chosen to satisfy a desired degree. -/
def localCharacterStatement : Prop := ∀ a b : ℤ,
  Nonempty (LocalCartierData A.fan A.rays (basisCoefficients r A a b)) ∧
  ∀ d : LocalCartierData A.fan A.rays (basisCoefficients r A a b),
    (∀ i : Fin 4, d.linearPart (T.walls.wall i).right = rightPart r a b i) ∧
    (ToricPositivity.StrictlyConvexSupport d ↔ 0 < a ∧ 0 < b) ∧
    (ToricPositivity.SourceConvex (fanSupport A.fan) (chosenSupportFunction d) ↔ 0 ≤ a ∧ 0 ≤ b) ∧
    ∃ hu : localEquationsUnitOnOverlapStatement ℂ A.fan h A.rays
        (basisCoefficients r A a b) d G.charts,
      toricCartierDivisor ℂ A.fan h A.rays (basisCoefficients r A a b) d G.charts G.cover hu =
        basisDivisor r A h G T a b

/-- [source] CLS2011 [locator] complete original intersection data in Example 6.4.6 and Proposition 6.4.4(a).
[relation] the ORIGINAL integral four-ray matrix has diagonal (0,-r,0,r), adjacent cyclic entries ONE and opposite entries ZERO.
[status] construction [scope] equality with actual geometric intersections is a separate target. -/
def matrix (i j : Fin 4) : ℤ :=
  if i = j then HirzebruchFans.diagonal r i
  else if j = HirzebruchFans.previous i ∨ j = HirzebruchFans.next i then 1 else 0

variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient A.fan h G))

/-- [source] CLS2011 [locator] D_i dot V(tau_j) in Example 6.4.6.
[relation] the ORIGINAL actual integer normalization-pullback cohomological intersection of the ORIGINAL Cartier ray divisor with the ORIGINAL canonical complete wall curve.
[status] construction [scope] no matrix entry or supplied intersection coefficient is used in the definition. -/
def number (i j : Fin 4) : ℤ :=
  CurveIntersections.number (ToricAmbientVarieties.ambient A.fan h G) (curve r A h G T j)
    (K.normalization (curve r A h G T j)) (divisor r A h G T i)

/-- [source] CLS2011 [locator] ALL original ray intersections of Example 6.4.6.
[relation] EVERY ACTUAL original cohomological ray/curve intersection equals the corresponding explicit ORIGINAL matrix entry.
[status] statement; unproved [scope] includes every diagonal, both cyclic orders and both opposite zeros, all with original labels fixed. -/
def matrixStatement : Prop := ∀ i j : Fin 4, number r A h G T K i j = matrix r i j

/-- [source] CLS2011 [locator] ORIGINAL finite curve combinations in Exercise 6.4.2.
[relation] x[C_3]+y[C_4] as an ACTUAL proper integral cycle on the ORIGINAL surface.
[status] construction [scope] both curve generators are the original closed curves; their basis assertion is separate. -/
def basisCycle (x y : ℤ) : NumericalEquivalence.Cycle (ToricAmbientVarieties.ambient A.fan h G) :=
  Finsupp.single (curve r A h G T 2) x + Finsupp.single (curve r A h G T 3) y

/-- [source] CLS2011 [locator] explicit intersection form requested in Exercise 6.4.2(a), using Example 6.4.6.
[relation] the ACTUAL original divisor/proper-cycle pairing in the ORIGINAL D_3,D_4 basis is a*y+b*x+r*b*y, hence self value 2ab+r*b^2.
[status] statement; unproved [scope] this is the original geometric intersection, not a new bilinear form assigned as a replacement. -/
def integralPairingStatement : Prop :=
  (∀ a b x y : ℤ,
    NumericalEquivalence.intersection (ToricAmbientVarieties.ambient A.fan h G) K
      (basisDivisor r A h G T a b) (basisCycle r A h G T x y) = a * y + b * x + (r : ℤ) * b * y) ∧
  ∀ a b : ℤ,
    NumericalEquivalence.intersection (ToricAmbientVarieties.ambient A.fan h G) K
      (basisDivisor r A h G T a b) (basisCycle r A h G T a b) = 2 * a * b + (r : ℤ) * b ^ 2

/-- [source] CLS2011 [locator] ample criterion of Example 6.1.16, nef/basepoint-free criterion of Example 6.3.23.
[relation] for EVERY ORIGINAL integer coefficient divisor, actual projective-embedding ampleness is strict positivity of BOTH original class coefficients, and actual ALL-curve nefness/global generation are their nonnegative versions.
[status] statement; unproved [scope] actual nefness and ampleness are independently defined geometric predicates; r=0 is retained. -/
def positivityStatement : Prop := ∀ a : Fin 4 → ℤ,
  (VeryAmple.IsAmpleDivisor (gluedFanScheme ℂ A.fan h) (gluedStructureMap ℂ A.fan h)
      (coefficientDivisor r A h G T a) ↔ 0 < a 0 - (r : ℤ) * a 1 + a 2 ∧ 0 < a 1 + a 3) ∧
  (NefDivisors.IsNef (ToricAmbientVarieties.ambient A.fan h G) K
      (coefficientDivisor r A h G T a) ↔ 0 ≤ a 0 - (r : ℤ) * a 1 + a 2 ∧ 0 ≤ a 1 + a 3) ∧
  (ToricNumericalCriteria.BasepointFree A.fan h (coefficientDivisor r A h G T a) ↔
    0 ≤ a 0 - (r : ℤ) * a 1 + a 2 ∧ 0 ≤ a 1 + a 3)

/-- [source] CLS2011 [locator] original H_r geometry, Picard and intersection assertions of Examples 6.1.16,6.3.23,6.4.6.
[relation] actual original smooth/projective/proper geometry, ray divisors, original curves and ALL original integral class/intersection/positivity assertions exist together.
[status] statement; unproved [scope] neither actual matrix equalities nor Picard coordinates/positivity are supplied as input certificates. -/
def fullStatement : Prop :=
  HirzebruchFans.geometryStatement r A ∧
  Smooth (gluedStructureMap ℂ A.fan h) ∧ IsProper (gluedStructureMap ℂ A.fan h) ∧
  ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ A.fan h) ∧
  ∃ T : Realization r A h G, supportStatement r A h G T ∧ picardBasisStatement r A h G T ∧
    classFormulaStatement r A h G T ∧ localCharacterStatement r A h G T ∧ matrixStatement r A h G T K ∧
    integralPairingStatement r A h G T K ∧ positivityStatement r A h G T K

/-- [source] CLS2011 [locator] original-input H_r statements in Examples 6.1.16,6.3.23,6.4.6 and Exercise 6.4.2.
[relation] EVERY original natural r yields the exact original split fan, colimit geometry and actual original normalization context satisfying all precise geometric, Picard, intersection and positivity assertions.
[status] statement; unproved [scope] only r is an input; original fan, divisors, curves, group comparisons and desired formulas are conclusions, including r=0. -/
def originalInputStatement : Prop := ∃ A : HirzebruchFans.Data r,
  ∃ h : HasColimit (chartDiagram ℂ A.fan), ∃ G : ToricAmbientVarieties.Geometry A.fan h,
    letI : IsIntegral (gluedFanScheme ℂ A.fan h) := G.integralNormal.1
    letI : IsIntegral (ToricAmbientVarieties.ambient A.fan h G).scheme :=
      (ToricAmbientVarieties.ambient A.fan h G).integral
    letI : IsOpenImmersion (fanTorusInclusion ℂ A.fan h) := G.torusOpen
    ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient A.fan h G),
      fullStatement r A h G K

end Toric.FullBook.HirzebruchIntersections
