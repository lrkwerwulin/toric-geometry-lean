module

public import Toric.FullBook.HirzebruchIntersections
public import Toric.FullBook.MoriExtremalRays

/-! # Actual Hirzebruch numerical coordinates, cones, pairing and extremal walls -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.CartierDivisorStatements
open Toric.ToricBoundaryStatements

namespace Toric.FullBook.HirzebruchCones

variable (r : ℕ) (A : HirzebruchFans.Data r) (h : HasColimit (chartDiagram ℂ A.fan))
variable (G : ToricAmbientVarieties.Geometry A.fan h)
variable [hIGlued : IsIntegral (gluedFanScheme ℂ A.fan h)]
variable [hIAmbient : IsIntegral (ToricAmbientVarieties.ambient A.fan h G).scheme]

variable (T : HirzebruchIntersections.Realization r A h G)
variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient A.fan h G))

/-- [source] CLS2011 [locator] ORIGINAL [D_3],[D_4] divisor coordinates in Example 6.3.23.
[relation] the ACTUAL real linear-combination map of the ORIGINAL numerical Cartier classes of D_3,D_4.
[status] construction [scope] the map is fixed on the original divisor classes; no unrelated R^2 equivalence is supplied. -/
def divisorMap : (Fin 2 → ℝ) →ₗ[ℝ] NumericalSpaces.DivisorSpace (ToricAmbientVarieties.ambient A.fan h G) K :=
  Fintype.linearCombination ℝ ![
    NumericalSpaces.divisorClass (ToricAmbientVarieties.ambient A.fan h G) K
      (HirzebruchIntersections.divisor r A h G T 2),
    NumericalSpaces.divisorClass (ToricAmbientVarieties.ambient A.fan h G) K
      (HirzebruchIntersections.divisor r A h G T 3)]

/-- [source] CLS2011 [locator] ORIGINAL [V(tau_3)],[V(tau_4)] curve coordinates in Example 6.3.23.
[relation] the ACTUAL real linear-combination map of the ORIGINAL canonical complete curves C_3,C_4.
[status] construction [scope] divisor and curve spaces are distinct actual numerical tensor spaces; their original coordinate maps are constructed independently. -/
def curveMap : (Fin 2 → ℝ) →ₗ[ℝ] NumericalSpaces.CurveSpace (ToricAmbientVarieties.ambient A.fan h G) K :=
  Fintype.linearCombination ℝ ![
    NumericalSpaces.curveClass (ToricAmbientVarieties.ambient A.fan h G) K
      (HirzebruchIntersections.curve r A h G T 2),
    NumericalSpaces.curveClass (ToricAmbientVarieties.ambient A.fan h G) K
      (HirzebruchIntersections.curve r A h G T 3)]

/-- [source] CLS2011 [locator] ORIGINAL divisor/curve bases in Example 6.3.23 and Exercise 6.4.2.
[relation] BOTH already constructed ORIGINAL real coordinate maps are bijective.
[status] definition [scope] this exact basis assertion is a conclusion below, not an arbitrary coordinate realization assumed as input. -/
def Coordinates : Prop := Function.Bijective (divisorMap r A h G T K) ∧
  Function.Bijective (curveMap r A h G T K)

/-- [source] CLS2011 [locator] actual divisor coordinates in Example 6.3.23.
[relation] turn the FIXED original divisor-class map into an equivalence using its precise actual basis proof.
[status] construction conditional on the named original basis assertion [scope] the forward map stays the already constructed original class combination. -/
def divisorEquiv (E : Coordinates r A h G T K) :
    (Fin 2 → ℝ) ≃ₗ[ℝ] NumericalSpaces.DivisorSpace (ToricAmbientVarieties.ambient A.fan h G) K :=
  LinearEquiv.ofBijective (divisorMap r A h G T K) E.1

/-- [source] CLS2011 [locator] actual curve coordinates in Example 6.3.23.
[relation] turn the FIXED original canonical-curve-class map into an equivalence using its precise actual basis proof.
[status] construction conditional on the named original basis assertion [scope] the forward map stays the original actual curve combination. -/
def curveEquiv (E : Coordinates r A h G T K) :
    (Fin 2 → ℝ) ≃ₗ[ℝ] NumericalSpaces.CurveSpace (ToricAmbientVarieties.ambient A.fan h G) K :=
  LinearEquiv.ofBijective (curveMap r A h G T K) E.2

/-- [source] CLS2011 [locator] the ORIGINAL coordinate maps of Example 6.3.23.
[relation] the constructed curve equivalence has EXACTLY the original curve-class combination as forward map.
[status] proved conditional on the named actual basis assertion [scope] identifies the map, not only an isomorphism type or dimension. -/
theorem curveEquiv_apply (E : Coordinates r A h G T K) (x : Fin 2 → ℝ) :
    curveEquiv r A h G T K E x = curveMap r A h G T K x := rfl

/-- [source] CLS2011 [locator] original curve-coordinate vectors in Example 6.3.23.
[relation] ORIGINAL coordinates of C_1,C_2,C_3,C_4 are (1,0),(-r,1),(1,0),(0,1).
[status] construction [scope] equality with actual numerical curves is independently required below. -/
def curveCoordinates : Fin 4 → (Fin 2 → ℝ) := ![![1, 0], ![-(r : ℝ), 1], ![1, 0], ![0, 1]]

/-- [source] CLS2011 [locator] the ORIGINAL curve-class equalities used in Example 6.3.23.
[relation] EVERY ORIGINAL canonical wall-curve numerical class equals its prescribed original curve-coordinate map value.
[status] statement; unproved [scope] retains C_1=C_3 and C_2=-r*C_3+C_4 in the ACTUAL original curve space, not only formal divisor coefficients. -/
def curveCoordinatesStatement : Prop := ∀ i : Fin 4,
  NumericalSpaces.curveClass (ToricAmbientVarieties.ambient A.fan h G) K
    (HirzebruchIntersections.curve r A h G T i) = curveMap r A h G T K (curveCoordinates r i)

/-- [source] CLS2011 [locator] ORIGINAL nef cone of Example 6.3.23, using the written ample criterion of Example 6.1.16.
[relation] the ACTUAL nef cone is the ACTUAL nonnegative span of ORIGINAL [D_3],[D_4], and the fixed original divisor coordinates test membership by BOTH coordinates nonnegative.
[status] statement; unproved [scope] actual nef cone is independently constructed from all original nef Cartier classes; no original figure has been visually inferred. -/
def nefStatement : Prop :=
  NefMoriCones.nefCone (ToricAmbientVarieties.ambient A.fan h G) K =
    Submodule.span (Nonneg ℝ) {
      NumericalSpaces.divisorClass (ToricAmbientVarieties.ambient A.fan h G) K
        (HirzebruchIntersections.divisor r A h G T 2),
      NumericalSpaces.divisorClass (ToricAmbientVarieties.ambient A.fan h G) K
        (HirzebruchIntersections.divisor r A h G T 3)} ∧
  ∀ x : Fin 2 → ℝ, divisorMap r A h G T K x ∈ NefMoriCones.nefCone (ToricAmbientVarieties.ambient A.fan h G) K ↔
    0 ≤ x 0 ∧ 0 ≤ x 1

/-- [source] CLS2011 [locator] ORIGINAL Mori cone of Example 6.3.23.
[relation] the ACTUAL original Mori closure equals the nonnegative span of ORIGINAL C_2,C_3, with coordinate test y>=0 and x+r*y>=0 in the FIXED original C_3,C_4 coordinates.
[status] statement; unproved [scope] no abstract planar cone is substituted for the actual numerical cone; r=0 is retained. -/
def moriStatement : Prop :=
  NefMoriCones.moriCone (ToricAmbientVarieties.ambient A.fan h G) K =
    Submodule.span (Nonneg ℝ) {
      NumericalSpaces.curveClass (ToricAmbientVarieties.ambient A.fan h G) K
        (HirzebruchIntersections.curve r A h G T 1),
      NumericalSpaces.curveClass (ToricAmbientVarieties.ambient A.fan h G) K
        (HirzebruchIntersections.curve r A h G T 2)} ∧
  ∀ x : Fin 2 → ℝ, curveMap r A h G T K x ∈ NefMoriCones.moriCone (ToricAmbientVarieties.ambient A.fan h G) K ↔
    0 ≤ x 1 ∧ 0 ≤ x 0 + (r : ℝ) * x 1

variable (P : NumericalSpaces.Pairing (ToricAmbientVarieties.ambient A.fan h G) K)

/-- [source] CLS2011 [locator] explicit ORIGINAL duality in Exercise 6.4.2, using Example 6.4.6.
[relation] the ORIGINAL representative-constrained actual numerical pairing in the independently constructed ORIGINAL divisor/curve coordinates is x_0*y_1+x_1*y_0+r*x_1*y_1.
[status] statement; unproved [scope] the actual pairing is not defined by assigning the desired Gram matrix. -/
def pairingStatement : Prop := ∀ x y : Fin 2 → ℝ,
  P.map (divisorMap r A h G T K x) (curveMap r A h G T K y) =
    x 0 * y 1 + x 1 * y 0 + (r : ℝ) * x 1 * y 1

/-- [source] CLS2011 [locator] BOTH actual cone polarities in Exercise 6.4.2(b).
[relation] ORIGINAL actual nef and Mori cones are mutual nonnegative polars through the ORIGINAL actual representative-constrained intersection pairing.
[status] statement; unproved [scope] quantifies over ALL actual real vectors in both original spaces; no dot product on unrelated coordinate copies is substituted. -/
def dualityStatement : Prop :=
  (∀ d : NumericalSpaces.DivisorSpace (ToricAmbientVarieties.ambient A.fan h G) K,
    d ∈ NefMoriCones.nefCone (ToricAmbientVarieties.ambient A.fan h G) K ↔
      ∀ c : NumericalSpaces.CurveSpace (ToricAmbientVarieties.ambient A.fan h G) K,
        c ∈ NefMoriCones.moriCone (ToricAmbientVarieties.ambient A.fan h G) K → 0 ≤ P.map d c) ∧
  (∀ c : NumericalSpaces.CurveSpace (ToricAmbientVarieties.ambient A.fan h G) K,
    c ∈ NefMoriCones.moriCone (ToricAmbientVarieties.ambient A.fan h G) K ↔
      ∀ d : NumericalSpaces.DivisorSpace (ToricAmbientVarieties.ambient A.fan h G) K,
        d ∈ NefMoriCones.nefCone (ToricAmbientVarieties.ambient A.fan h G) K → 0 ≤ P.map d c)

/-- [source] CLS2011 [locator] ORIGINAL extreme-wall assertion of Example 6.3.23, including the zero-parameter scope check.
[relation] original walls 1,2,3 are actual Mori-extremal, and original wall 4 is extremal EXACTLY in the included r=0 case.
[status] statement; unproved [scope] positive-r source assertion is retained separately. This explicit r=0 extension follows the original class equalities and is recorded as a contextual scope inference, not an author erratum. -/
def extremalCriterionStatement : Prop := ∀ i : Fin 4,
  MoriExtremalRays.IsExtremalWall A.fan h G K (T.walls.wall i) (T.curves i) ↔ i ≠ 3 ∨ r = 0

/-- [source] CLS2011 [locator] LITERAL unqualified fourth-wall sentence of Example 6.3.23.
[relation] the ORIGINAL fourth wall is NOT an actual Mori-extremal wall.
[status] literal-source proposition only; unproved and NOT accepted over all natural r [scope] the original family explicitly includes H_0, for which the source curve equalities make this unqualified sentence incompatible with the second wall being extremal. The positive-r source statement is separate. -/
def literalFourthNonextremal : Prop :=
  ¬ MoriExtremalRays.IsExtremalWall A.fan h G K (T.walls.wall 3) (T.curves 3)

/-- [source] CLS2011 [locator] scope-correct positive-parameter extreme-wall assertion of Example 6.3.23.
[relation] for r>0 EXACTLY original walls 1,2,3 are actual Mori-extremal and original wall 4 is not.
[status] statement; unproved [scope] preserves the literal source conclusion in its nondegenerate positive-r domain without discarding the original H_0 family. -/
def positiveSourceStatement : Prop := 0 < r →
  (∀ i : Fin 4, i ≠ 3 → MoriExtremalRays.IsExtremalWall A.fan h G K (T.walls.wall i) (T.curves i)) ∧
    literalFourthNonextremal r A h G T K

section
omit hIGlued hIAmbient

/-- [source] CLS2011 [locator] the r=0 scope consistency check of the original class/extremality clauses in Example 6.3.23.
[relation] equality of the ORIGINAL second/fourth curve classes and extremality of the ORIGINAL second wall rule out the unqualified literal fourth-wall sentence.
[status] proved conditional on the precise original geometric class equality/extremality [scope] not a new proof of those geometric hypotheses or a claimed author erratum. -/
theorem literal_incompatible_of_equal
    (heq : NumericalSpaces.curveClass (ToricAmbientVarieties.ambient A.fan h G) K
        (HirzebruchIntersections.curve r A h G T 1) =
      NumericalSpaces.curveClass (ToricAmbientVarieties.ambient A.fan h G) K
        (HirzebruchIntersections.curve r A h G T 3))
    (hex : MoriExtremalRays.IsExtremalWall A.fan h G K (T.walls.wall 1) (T.curves 1)) :
    ¬ literalFourthNonextremal r A h G T K := by
  intro hn
  apply hn
  change MoriExtremalRays.IsExtremalClass _ _
    (NumericalSpaces.curveClass _ _ (HirzebruchIntersections.curve r A h G T 3))
  rw [← heq]
  exact hex

end

/-- [source] CLS2011 [locator] actual nef boundary lattice points after Example 6.3.23.
[relation] the ORIGINAL integral Cartier class lies on the ACTUAL nef frontier exactly when its original coefficients are nonnegative with at least one zero; this is equivalent to actual global generation without actual ampleness.
[status] statement; unproved [scope] frontier uses canonical moduleTopology on the ACTUAL numerical divisor space. No original polytope picture is inferred. -/
def boundaryStatement : Prop :=
  letI := ToricConeTheorems.divisorTopology A.fan h G K
  ∀ a b : ℤ,
    (NumericalSpaces.divisorClass (ToricAmbientVarieties.ambient A.fan h G) K
      (HirzebruchIntersections.basisDivisor r A h G T a b) ∈
        frontier (NefMoriCones.nefCone (ToricAmbientVarieties.ambient A.fan h G) K :
          Set (NumericalSpaces.DivisorSpace (ToricAmbientVarieties.ambient A.fan h G) K)) ↔
      0 ≤ a ∧ 0 ≤ b ∧ (a = 0 ∨ b = 0)) ∧
    ((0 ≤ a ∧ 0 ≤ b ∧ (a = 0 ∨ b = 0)) ↔
      ToricNumericalCriteria.BasepointFree A.fan h (HirzebruchIntersections.basisDivisor r A h G T a b) ∧
        ¬ VeryAmple.IsAmpleDivisor (gluedFanScheme ℂ A.fan h) (gluedStructureMap ℂ A.fan h)
          (HirzebruchIntersections.basisDivisor r A h G T a b))

/-- [source] CLS2011 [locator] ORIGINAL Hirzebruch coordinate/cone/duality assertions of Example 6.3.23 and Exercise 6.4.2.
[relation] actual original bases, all exact original curve coordinates, both ACTUAL cones, genuine wall extremality with explicit zero case, actual nef frontier, and an EXISTING nondegenerate original geometric pairing with exact Gram formula and BOTH polar equalities.
[status] statement; unproved [scope] only the positive-r literal sentence is accepted; actual basis and pairing existence are conclusions, preventing unrelated or missing coordinate/pairing models. -/
def conclusions : Prop := Coordinates r A h G T K ∧ curveCoordinatesStatement r A h G T K ∧
  nefStatement r A h G T K ∧ moriStatement r A h G T K ∧
  extremalCriterionStatement r A h G T K ∧ positiveSourceStatement r A h G T K ∧
  boundaryStatement r A h G T K ∧
  ∃ P : NumericalSpaces.Pairing (ToricAmbientVarieties.ambient A.fan h G) K,
    NumericalSpaces.Nondegenerate (ToricAmbientVarieties.ambient A.fan h G) K P ∧
      pairingStatement r A h G T K P ∧ dualityStatement r A h G K P

/-- [source] CLS2011 [locator] original-input form of Examples 6.1.16,6.3.23,6.4.6 and Exercise 6.4.2.
[relation] the ORIGINAL natural parameter supplies original exact fan/geometry/Cartier divisors/complete curves and all exact original class, integral intersection, positivity, real coordinate, cone and duality conclusions TOGETHER.
[status] statement; unproved [scope] original bases, pairing and actual matrix laws are conclusions, not desired input certificates. Raw source scope inconsistency at r=0 is explicitly retained separately. -/
def originalInputStatement : Prop := ∃ A : HirzebruchFans.Data r,
  ∃ h : HasColimit (chartDiagram ℂ A.fan), ∃ G : ToricAmbientVarieties.Geometry A.fan h,
    letI : IsIntegral (gluedFanScheme ℂ A.fan h) := G.integralNormal.1
    letI : IsIntegral (ToricAmbientVarieties.ambient A.fan h G).scheme :=
      (ToricAmbientVarieties.ambient A.fan h G).integral
    letI : IsOpenImmersion (fanTorusInclusion ℂ A.fan h) := G.torusOpen
    ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient A.fan h G),
      HirzebruchFans.geometryStatement r A ∧
      Smooth (gluedStructureMap ℂ A.fan h) ∧ IsProper (gluedStructureMap ℂ A.fan h) ∧
      ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ A.fan h) ∧
      ∃ T : HirzebruchIntersections.Realization r A h G,
        HirzebruchIntersections.supportStatement r A h G T ∧
        HirzebruchIntersections.picardBasisStatement r A h G T ∧
        HirzebruchIntersections.classFormulaStatement r A h G T ∧
        HirzebruchIntersections.localCharacterStatement r A h G T ∧
        HirzebruchIntersections.matrixStatement r A h G T K ∧
        HirzebruchIntersections.integralPairingStatement r A h G T K ∧
        HirzebruchIntersections.positivityStatement r A h G T K ∧ conclusions r A h G T K

end Toric.FullBook.HirzebruchCones
