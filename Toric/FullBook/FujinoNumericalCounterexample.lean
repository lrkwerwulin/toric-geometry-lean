module

public import Toric.FullBook.FujinoCartierCalculations
public import Toric.FullBook.ToricNefProjectivity

/-! # The actual Picard, zero-curve and nef-interior counterexample of CLS 6.3.26 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements
open Toric.ToricBoundaryStatements Toric.PolytopeSupportStatements Toric.ToricCartierStatements
open Toric.CartierDivisorStatements Toric.CartierPicardStatements
open scoped BigOperators Classical

namespace Toric.FullBook.FujinoNumericalCounterexample

variable (A : FujinoCounterexampleFan.Data) (h : HasColimit (chartDiagram ℂ A.fan))
variable (G : ToricAmbientVarieties.Geometry A.fan h)
variable [hIGlued : IsIntegral (gluedFanScheme ℂ A.fan h)]
variable [hIAmbient : IsIntegral (ToricAmbientVarieties.ambient A.fan h G).scheme]
variable [hTorusOpen : IsOpenImmersion (fanTorusInclusion ℂ A.fan h)]

/-- [source] CLS2011 [locator] D=3(D_1+D_4) in Example 6.3.26 and Exercise 6.3.5(c).
[relation] the EXACT original six integer Weil coefficients (3,0,0,3,0,0), transferred through the original exhaustive labeling.
[status] construction [scope] neither D_1 nor D_4 is assumed individually Q-Cartier on this nonsimplicial fan. -/
def generatorCoefficients : DivisorCoefficients A.rays :=
  FujinoCounterexampleFan.coefficients A FujinoCartierCalculations.generatorVector

/-- [source] CLS2011 [locator] the original Cartier divisor 3(D_1+D_4) in Example 6.3.26.
[relation] ORIGINAL native integral local characters with the prescribed coefficients and ORIGINAL actual character-unit overlap compatibility.
[status] structure definition [scope] the actual divisor is assembled below. Picard rank, nefness, intersections and ampleness are NOT fields; existence is concluded. -/
structure Generator where
  parts : LocalCartierData A.fan A.rays (generatorCoefficients A)
  overlap : localEquationsUnitOnOverlapStatement ℂ A.fan h A.rays
    (generatorCoefficients A) parts G.charts

/-- [source] CLS2011 [locator] D=3(D_1+D_4) in Example 6.3.26.
[relation] the ACTUAL Cartier divisor assembled from the original rational characters chi^(-m_sigma) on the original fan charts.
[status] construction [scope] not an arbitrary divisor chosen by its desired numerical class. Exact original Weil coefficients are a separate target. -/
def divisor (J : Generator A h G) : CartierDivisor (gluedFanScheme ℂ A.fan h) :=
  toricCartierDivisor ℂ A.fan h A.rays (generatorCoefficients A) J.parts G.charts G.cover J.overlap

/-- [source] CLS2011 [locator] the literal original representative 3(D_1+D_4) in Example 6.3.26.
[relation] EVERY actual original order coefficient of the assembled Cartier divisor is exactly the prescribed original ray cycle coefficient.
[status] statement; unproved [scope] no Picard or numerical quotient is used to weaken this equality of original divisor representatives. -/
def coefficientsStatement (J : Generator A h G) : Prop :=
  letI : IsLocallyNoetherian (gluedFanScheme ℂ A.fan h) :=
    CompleteCurves.locallyNoetherian (ToricAmbientVarieties.ambient A.fan h G)
  toricCartierCoefficientStatement ℂ A.fan h A.rays (generatorCoefficients A) J.parts
    G.charts G.cover J.overlap

/-- [source] CLS2011 [locator] Pic(X)=3Z[D_1+D_4] in Example 6.3.26 and Exercise 6.3.5(b).
[relation] the FIXED original map a maps to the actual principal-Cartier quotient class of a times 3(D_1+D_4).
[status] construction [scope] the original geometric generator is fixed before its basis property; an abstract rank-one group is not substituted. -/
def picardGeneratorMap (J : Generator A h G) : ℤ →+ CartierClassGroup (gluedFanScheme ℂ A.fan h) where
  toFun a := a • cartierClassMap _ (divisor A h G J)
  map_zero' := zero_zsmul _
  map_add' _a _b := add_zsmul _ _ _

/-- [source] CLS2011 [locator] Pic(X) is exactly 3Z[D_1+D_4], isomorphic to Z, in Example 6.3.26.
[relation] the FIXED original generator map is bijective BOTH for the actual Cartier quotient and, through the native representative-preserving map, for the actual invertible-sheaf Picard group.
[status] statement; unproved [scope] includes ALL original Cartier classes, not only invariant coefficient inputs. No arbitrary group isomorphism replaces the actual generator. -/
def picardStatement (J : Generator A h G)
    (S : SheafPicardReal.Realization (ToricAmbientVarieties.ambient A.fan h G).scheme) : Prop :=
  Function.Bijective (picardGeneratorMap A h G J) ∧
    Function.Bijective ((SheafPicardReal.cartierEquiv _ S).toAddMonoidHom.comp
      (picardGeneratorMap A h G J))

variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient A.fan h G))
variable (P : ToricWallCurves.Properties A.fan h A.wall)

/-- [source] CLS2011 [locator] C=V(tau) in Example 6.3.26.
[relation] the ACTUAL original canonical reduced irreducible COMPLETE wall curve, with its original embedding into X.
[status] construction [scope] it is not defined as the zero numerical vector; actual numerical triviality is a separate target. -/
def curve : CompleteCurves.Curve (ToricAmbientVarieties.ambient A.fan h G) :=
  ToricWallCurves.curve A.fan h A.wall G P

/-- [source] CLS2011 [locator] D dot C=0 for ALL Cartier divisors in Example 6.3.26.
[relation] EVERY original Cartier divisor, including non-invariant ones, has ZERO ACTUAL normalization-pullback cohomological degree on the fixed ORIGINAL curve.
[status] statement; unproved [scope] no Q-Cartierness of individual original ray divisors or projectivity assumption is imposed. -/
def zeroIntersectionStatement : Prop := ∀ D : CartierDivisor (gluedFanScheme ℂ A.fan h),
  CurveIntersections.number (ToricAmbientVarieties.ambient A.fan h G)
    (curve A h G P) (K.normalization (curve A h G P)) D = 0

/-- [source] CLS2011 [locator] C numerically equivalent to zero in Example 6.3.26.
[relation] the ORIGINAL single actual curve cycle is trivial against ALL original Cartier divisors and its ACTUAL numerical real class is zero.
[status] statement; unproved [scope] the original curve remains an actual nonempty irreducible complete curve, not a formal zero cycle. -/
def zeroNumericalStatement : Prop :=
  NumericalEquivalence.CycleTrivial (ToricAmbientVarieties.ambient A.fan h G) K
    (Finsupp.single (curve A h G P) 1) ∧
  NumericalSpaces.curveClass (ToricAmbientVarieties.ambient A.fan h G) K (curve A h G P) = 0

variable (J : Generator A h G)
variable (S : SheafPicardReal.Realization (ToricAmbientVarieties.ambient A.fan h G).scheme)
variable (B : PicardLattices.NumericalComparison (ToricAmbientVarieties.ambient A.fan h G) K S)

/-- [source] CLS2011 [locator] [D_1+D_4] in the real Picard space in Example 6.3.26.
[relation] ONE THIRD of the ACTUAL sheaf-Picard real class of the ORIGINAL Cartier divisor 3(D_1+D_4).
[status] construction [scope] D_1+D_4 is not assumed Cartier or Q-Cartier. This real class is defined using the actual integral Cartier generator. -/
def realGenerator : SheafPicardReal.Space (ToricAmbientVarieties.ambient A.fan h G).scheme S :=
  (1 / 3 : ℝ) • SheafPicardReal.value _ S (cartierToPicard _ (divisor A h G J))

/-- [source] CLS2011 [locator] Nef(X)={a[D_1+D_4] | a>=0} in Example 6.3.26.
[relation] the ACTUAL original nef set in the ORIGINAL sheaf-Picard tensor space is EXACTLY the nonnegative half-line of the FIXED original real generator.
[status] statement; unproved [scope] the original numerical comparison fixes EVERY Cartier divisor; no arbitrary rank-one cone or substituted basis is used. -/
def nefHalfLineStatement : Prop :=
  PicardLattices.nefSheafSet (ToricAmbientVarieties.ambient A.fan h G) K S B =
    {x | ∃ a : ℝ, 0 ≤ a ∧ x = a • realGenerator A h G J S}

/-- [source] CLS2011 [locator] full-dimensional nef cone and nonample interior class in Example 6.3.26.
[relation] ACTUAL Nef(X) spans ACTUAL original Pic(X)_R, while ORIGINAL 3(D_1+D_4) is nef and its ACTUAL sheaf class is interior yet its independently defined geometric ampleness FAILS.
[status] statement; unproved [scope] interior is in the canonical real module topology on the original sheaf-Picard space. All-curve nefness and projective-embedding ampleness are independent geometric predicates. -/
def interiorFailureStatement : Prop :=
  letI := SheafPicardReal.topology (ToricAmbientVarieties.ambient A.fan h G).scheme S
  ToricNefProjectivity.NefFullDimensional A.fan h G K S B ∧
    NefDivisors.IsNef (ToricAmbientVarieties.ambient A.fan h G) K (divisor A h G J) ∧
    SheafPicardReal.value _ S (cartierToPicard _ (divisor A h G J)) ∈
      interior (PicardLattices.nefSheafSet (ToricAmbientVarieties.ambient A.fan h G) K S B) ∧
    ¬ VeryAmple.IsAmpleDivisor (gluedFanScheme ℂ A.fan h) (gluedStructureMap ℂ A.fan h)
      (divisor A h G J)

/-- [source] CLS2011 [locator] no ample divisors and nonprojectivity in Example 6.3.26.
[relation] the ORIGINAL structure map is NOT projective and NO original Cartier divisor is geometrically ample.
[status] statement; unproved [scope] source completeness is a conclusion in fullStatement, not replaced by projectivity or simpliciality. -/
def nonprojectivityStatement : Prop :=
  ¬ ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ A.fan h) ∧
    ∀ D : CartierDivisor (gluedFanScheme ℂ A.fan h),
      ¬ VeryAmple.IsAmpleDivisor (gluedFanScheme ℂ A.fan h) (gluedStructureMap ℂ A.fan h) D

section
omit hIGlued hTorusOpen

/-- [source] CLS2011 [locator] failure of Proposition 6.3.24 outside simpliciality, in Example 6.3.26.
[relation] full ACTUAL nef dimension together with original nonprojectivity contradicts the projectivity biconditional for the SAME original variety.
[status] proved conditional logical implication [scope] does not prove the geometric hypotheses of this concrete counterexample. -/
theorem criterion_fails
    (hd : ToricNefProjectivity.NefFullDimensional A.fan h G K S B)
    (hn : ¬ ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ A.fan h)) :
    ¬ ToricNefProjectivity.criterion A.fan h G K S B := by
  intro hc
  exact hn (hc.mpr hd)

end

/-- [source] CLS2011 [locator] ALL written assertions of Example 6.3.26 and Exercise 6.3.5(b)(c).
[relation] the EXACT original complete nonsimplicial fan has its ORIGINAL actual rank-one Picard generator, actual complete numerically zero wall curve, actual nef half-line/full dimension, nonample interior class and nonprojectivity.
[status] statement; unproved [scope] all ray geometry, original Cartier generator, actual curve properties and native sheaf/numerical comparison exist as conclusions. No individually Q-Cartier rays are requested. -/
def fullStatement : Prop := FujinoCounterexampleFan.fanStatement A ∧
  FujinoCartierCalculations.localDataStatement A ∧
  rayCodimensionStatement ℂ A.fan h A.rays ∧ rayPointInjectivityStatement ℂ A.fan h A.rays ∧
  nonprojectivityStatement A h ∧
  ∃ J : Generator A h G, coefficientsStatement A h G J ∧
    ∃ P : ToricWallCurves.Properties A.fan h A.wall,
      zeroIntersectionStatement A h G K P ∧ zeroNumericalStatement A h G K P ∧
      ∃ S : SheafPicardReal.Realization (ToricAmbientVarieties.ambient A.fan h G).scheme,
        PicardLattices.IsLattice (ToricAmbientVarieties.ambient A.fan h G) S ∧
        picardStatement A h G J S ∧
        ∃ B : PicardLattices.NumericalComparison (ToricAmbientVarieties.ambient A.fan h G) K S,
          nefHalfLineStatement A h G K J S B ∧ interiorFailureStatement A h G K J S B

/-- [source] CLS2011 [locator] Example 6.3.26 from its SIX fixed original vectors and cones.
[relation] the ORIGINAL concrete fan, actual original colimit geometry and all actual Picard/curve/nef/interior counterexample data exist and satisfy the full source assertions.
[status] statement; unproved [scope] this closed proposition has NO technical input fan, divisor, curve, numerical context, intersection value or comparison certificate. Principal geometric conclusions remain unproved. -/
def originalInputStatement : Prop := ∃ A : FujinoCounterexampleFan.Data,
  ∃ h : HasColimit (chartDiagram ℂ A.fan), ∃ G : ToricAmbientVarieties.Geometry A.fan h,
    letI : IsIntegral (gluedFanScheme ℂ A.fan h) := G.integralNormal.1
    letI : IsIntegral (ToricAmbientVarieties.ambient A.fan h G).scheme :=
      (ToricAmbientVarieties.ambient A.fan h G).integral
    letI : IsOpenImmersion (fanTorusInclusion ℂ A.fan h) := G.torusOpen
    ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient A.fan h G),
      fullStatement A h G K

end Toric.FullBook.FujinoNumericalCounterexample
