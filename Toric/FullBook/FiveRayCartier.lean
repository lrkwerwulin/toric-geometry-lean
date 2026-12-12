module

public import Toric.FullBook.FiveRayClassSpace
public import Toric.FullBook.PrimitiveSupportCriteria

/-! # Actual original Cartier generators and the integral Picard scope of the five-ray fans -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements
open Toric.PolytopeSupportStatements Toric.ToricBoundaryStatements Toric.ToricCartierStatements
open Toric.CartierDivisorStatements Toric.CartierPicardStatements
open scoped BigOperators Classical

namespace Toric.FullBook.FiveRayCartier

/-- [source] CLS2011 [locator] original and coarsened Picard spaces in Example6.4.12.
[relation] two original integral generators for each triangulation, one for the coarse original fan.
[status] construction [scope] actual basis/bijectivity is a conclusion, not imposed by this index count. -/
def rank (phase : Fin 3) : ℕ := if phase = 2 then 1 else 2

/-- [source] CLS2011 [locator] Picard computation from original rays in Example6.4.12.
[relation] ORIGINAL generator coefficients: phase0 uses D1,2D2; phase1 uses 2D1,D2; phase2 uses 2(D1+D2).
[status] construction [scope] this NATURAL IMAGE calculation is separate from the source ABSTRACT isomorphism to its BOTH-even model, which is retained in FiveRayNefChambers. Original PDF is unavailable; no author erratum is asserted. -/
def generatorVector (phase : Fin 3) (i : Fin (rank phase)) : Fin 5 → ℤ :=
  if phase = 0 then (if i.val = 0 then ![0, 1, 0, 0, 0] else ![0, 0, 2, 0, 0])
  else if phase = 1 then (if i.val = 0 then ![0, 2, 0, 0, 0] else ![0, 0, 1, 0, 0])
  else ![0, 2, 2, 0, 0]

/-- [source] CLS2011 [locator] integral Cartier coefficient calculation for Example6.4.12.
[relation] original coefficient parity: phase0 requires b even; phase1 a even; phase2 a=b even.
[status] definition [scope] independent arithmetic condition; its equivalence to native local data and geometric Cartierness is separately targeted. -/
def Parity (phase : Fin 3) (a b : ℤ) : Prop :=
  if phase = 0 then 2 ∣ b else if phase = 1 then 2 ∣ a else a = b ∧ 2 ∣ a

/-- [source] CLS2011 [locator] nef coordinate tests of Example6.4.12 and Exercise6.4.5(d).
[relation] exact inequalities a>=b>=0, b>=a>=0 and a=b>=0, in the SAME original D1,D2 class coordinates.
[status] definition [scope] the latter two are derived from the written fan modification and original ray relations, not a visual reading of Figure19. Actual nefness is defined independently. -/
def NefCondition (phase : Fin 3) (a b : ℝ) : Prop :=
  if phase = 0 then b ≤ a ∧ 0 ≤ b else if phase = 1 then a ≤ b ∧ 0 ≤ a else a = b ∧ 0 ≤ a

/-- [source] CLS2011 [locator] ample coordinate tests in Example6.4.12 and the derived two other original fans.
[relation] strict inequalities on the original rank-two chambers and relative positive diagonal for the original rank-one coarse fan.
[status] definition [scope] independently defined projective-embedding ampleness is not replaced by these arithmetic tests. -/
def AmpleCondition (phase : Fin 3) (a b : ℝ) : Prop :=
  if phase = 0 then b < a ∧ 0 < b else if phase = 1 then a < b ∧ 0 < a else a = b ∧ 0 < a

variable {phase : Fin 3} (A : FiveRayFans.Data phase) (h : HasColimit (chartDiagram ℂ A.fan))
variable (G : ToricAmbientVarieties.Geometry A.fan h)
variable [IsIntegral (gluedFanScheme ℂ A.fan h)]
variable [IsIntegral (ToricAmbientVarieties.ambient A.fan h G).scheme]
variable [IsOpenImmersion (fanTorusInclusion ℂ A.fan h)]

/-- [source] CLS2011 [locator] actual integral Cartier generators for Example6.4.12.
[relation] native ORIGINAL integral local characters for each FIXED original generator, with actual original chart-overlap unit compatibility.
[status] structure definition [scope] no Picard coordinate equality, desired rank, nef cone or degree is a field. Existence is concluded. -/
structure Generators where
  parts : ∀ i : Fin (rank phase),
    LocalCartierData A.fan A.rays (FiveRayFans.coefficients A (generatorVector phase i))
  overlap : ∀ i, localEquationsUnitOnOverlapStatement ℂ A.fan h A.rays
    (FiveRayFans.coefficients A (generatorVector phase i)) (parts i) G.charts

/-- [source] CLS2011 [locator] actual Cartier representatives of the Picard generators in Example6.4.12.
[relation] assemble the FIXED original generator from its native local characters on the actual original fan scheme.
[status] construction [scope] a desired class or matrix is not used to select a divisor. -/
def generator (J : Generators A h G) (i : Fin (rank phase)) : CartierDivisor (gluedFanScheme ℂ A.fan h) :=
  toricCartierDivisor ℂ A.fan h A.rays (FiveRayFans.coefficients A (generatorVector phase i))
    (J.parts i) G.charts G.cover (J.overlap i)

/-- [source] CLS2011 [locator] original Picard coefficient representatives in Example6.4.12.
[relation] EVERY actual original Weil order coefficient of EVERY assembled generator is its exact original prescribed ray coefficient.
[status] statement; unproved [scope] equality of actual original divisors is retained before passing to any class quotient. -/
def coefficientsStatement (J : Generators A h G) : Prop :=
  letI : IsLocallyNoetherian (gluedFanScheme ℂ A.fan h) :=
    CompleteCurves.locallyNoetherian (ToricAmbientVarieties.ambient A.fan h G)
  ∀ i : Fin (rank phase), toricCartierCoefficientStatement ℂ A.fan h A.rays
    (FiveRayFans.coefficients A (generatorVector phase i)) (J.parts i) G.charts G.cover (J.overlap i)

/-- [source] CLS2011 [locator] original integral Picard generators of Example6.4.12.
[relation] the FIXED original finite integer combination of ACTUAL Cartier quotient classes.
[status] construction [scope] an unspecified abstract free group cannot substitute for this original map. -/
def basisMap (J : Generators A h G) : (Fin (rank phase) → ℤ) →ₗ[ℤ]
    CartierClassGroup (gluedFanScheme ℂ A.fan h) :=
  Fintype.linearCombination ℤ (fun i => cartierClassMap _ (generator A h G J i))

/-- [source] CLS2011 [locator] actual Picard group computation for the three fans in Example6.4.12.
[relation] the FIXED original generator map is bijective onto ALL actual Cartier classes, and the native fixed sheaf comparison makes it bijective onto ALL actual invertible-sheaf Picard classes.
[status] statement; unproved [scope] original phase0 D1 is retained in the natural image; the source ABSTRACT BOTH-even group isomorphism is separately retained, without identifying it with the natural embedding. -/
def basisStatement (J : Generators A h G)
    (S : SheafPicardReal.Realization (ToricAmbientVarieties.ambient A.fan h G).scheme) : Prop :=
  Function.Bijective (basisMap A h G J) ∧ Function.Bijective
    ((SheafPicardReal.cartierEquiv _ S).toIntLinearEquiv.toLinearMap.comp (basisMap A h G J))

/-- [source] CLS2011 [locator] integral aD1+bD2 in Example6.4.12.
[relation] native integral local Cartier equations exist EXACTLY for the original parity domain.
[status] statement; unproved [scope] this is an independent native equation criterion; actual geometric Cartierness is a separate target. -/
def localCartierStatement : Prop := ∀ a b : ℤ,
  Nonempty (LocalCartierData A.fan A.rays (FiveRayFans.coefficients A ![0, a, b, 0, 0])) ↔ Parity phase a b

/-- [source] CLS2011 [locator] the geometric Cartier coefficient computation behind Example6.4.12.
[relation] the ACTUAL original Weil divisor aD1+bD2 is geometrically locally principal EXACTLY on the original parity domain.
[status] statement; unproved [scope] no individual Q-Cartier ray is required on the nonsimplicial phase2 fan. -/
def cartierCriterionStatement (hc : rayCodimensionStatement ℂ A.fan h A.rays) : Prop :=
  letI : IsLocallyNoetherian (gluedFanScheme ℂ A.fan h) :=
    CompleteCurves.locallyNoetherian (ToricAmbientVarieties.ambient A.fan h G)
  ∀ a b : ℤ, WeilDivisors.IsCartier (gluedFanScheme ℂ A.fan h)
    (coefficientWeilDivisor ℂ A.fan h A.rays hc (FiveRayFans.coefficients A ![0, a, b, 0, 0])) ↔
      Parity phase a b

/-- [source] CLS2011 [locator] arbitrary original Picard combinations in Example6.4.12.
[relation] the ACTUAL original Cartier sum of the fixed integral generator representatives.
[status] construction [scope] no desired nefness, class relation or coordinate equality defines the sum. -/
def divisor (J : Generators A h G) (x : Fin (rank phase) → ℤ) : CartierDivisor (gluedFanScheme ℂ A.fan h) :=
  ∑ i, x i • generator A h G J i

/-- [source] CLS2011 [locator] original a,b divisor coordinates in Example6.4.12.
[relation] take the original D1,D2 coefficients of the EXACT original generator combination.
[status] construction [scope] all phases use the same original ray labels. -/
def originalCoordinates (x : Fin (rank phase) → ℤ) : Lattice 2 :=
  ![(∑ i, x i • generatorVector phase i) 1, (∑ i, x i • generatorVector phase i) 2]

/-- [source] CLS2011 [locator] nef/ample divisors in Example6.4.12 and Exercise6.4.5(d).
[relation] EVERY original integer generator combination is geometrically nef/ample EXACTLY when its original a,b coordinates satisfy the stated chamber conditions.
[status] statement; unproved [scope] actual nefness tests ALL original complete curves and ampleness uses actual projective embeddings. -/
def positivityStatement (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient A.fan h G))
    (J : Generators A h G) : Prop := ∀ x : Fin (rank phase) → ℤ,
  (NefDivisors.IsNef (ToricAmbientVarieties.ambient A.fan h G) K (divisor A h G J x) ↔
    NefCondition phase (originalCoordinates x 0) (originalCoordinates x 1)) ∧
  (VeryAmple.IsAmpleDivisor (gluedFanScheme ℂ A.fan h) (gluedStructureMap ℂ A.fan h)
    (divisor A h G J x) ↔ AmpleCondition phase (originalCoordinates x 0) (originalCoordinates x 1))

/-- [source] CLS2011 [locator] original Picard/positivity assertions of Example6.4.12 and the derived two other fans.
[relation] actual original geometric Cartier representatives, full Picard bases and EVERY original integral positivity test exist for each prescribed original fan.
[status] statement; unproved [scope] the natural-image parity computation and the source ABSTRACT BOTH-even group-isomorphism model remain distinct. All technical geometry/group/representative witnesses are conclusions. -/
def fullStatement (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient A.fan h G)) : Prop :=
  FiveRayFans.fanProperties A ∧ localCartierStatement A ∧
  ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ A.fan h) ∧
  ∃ hc : rayCodimensionStatement ℂ A.fan h A.rays, cartierCriterionStatement A h G hc ∧
    ∃ J : Generators A h G, coefficientsStatement A h G J ∧
      ∃ S : SheafPicardReal.Realization (ToricAmbientVarieties.ambient A.fan h G).scheme,
        basisStatement A h G J S ∧ positivityStatement A h G K J

/-- [source] CLS2011 [locator] Example6.4.12 and Exercise6.4.5(d) from the original five-ray prescriptions.
[relation] the prescribed ORIGINAL fan and actual geometry have actual Cartier generators, actual Picard groups and all original coordinate criteria, with no technical input certificates.
[status] statement; unproved [scope] only phase0,1,2 is input; all original fan/geometry/intersection/group data are conclusions. -/
def originalInputStatement (phase : Fin 3) : Prop := ∃ A : FiveRayFans.Data phase,
  ∃ h : HasColimit (chartDiagram ℂ A.fan), ∃ G : ToricAmbientVarieties.Geometry A.fan h,
    letI : IsIntegral (gluedFanScheme ℂ A.fan h) := G.integralNormal.1
    letI : IsIntegral (ToricAmbientVarieties.ambient A.fan h G).scheme :=
      (ToricAmbientVarieties.ambient A.fan h G).integral
    letI : IsOpenImmersion (fanTorusInclusion ℂ A.fan h) := G.torusOpen
    ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient A.fan h G), fullStatement A h G K

end Toric.FullBook.FiveRayCartier
