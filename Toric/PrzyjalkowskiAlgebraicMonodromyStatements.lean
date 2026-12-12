module
public import Toric.PrzyjalkowskiComplexPointsStatements
public import Toric.PrzyjalkowskiTameStatements
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

/-!
# Algebraic potentials, actual large circles, and sweeping monodromy

This module closes the object-level bridge from an actual algebraic potential
to actual relative singular cohomology and its monodromy.  The topological
spaces are constructed from complex-valued scheme points.  A mapping-torus
presentation is required to commute with the actual potential and to restrict
to the actual fibre inclusion.  Its existence is an explicit Ehresmann target,
not an unexplained comparison isomorphism.

The infinity circle is c+r exp(-2*pi*i*t): it is positively oriented in the
coordinate 1/(w-c) at infinity.  The mapping-torus convention (a,0)~(T(a),1)
and the distinguished fibre at time one require reversing the cylinder time
in the projection equation.  Thus forward transport along the specified
infinity circle is the stated clutching map T, and the sweeping boundary is
T-id with the chain-homotopy convention already fixed in mathlib.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.PrzyjalkowskiAlgebraicMonodromyStatements

open PrzyjalkowskiGeometryStatements PrzyjalkowskiRelativeMonodromyStatements
open PrzyjalkowskiRelativeCohomologyStatements PrzyjalkowskiComplexPointsStatements
open PrzyjalkowskiTameStatements
open ProjectiveLineCoordinateStatements
variable {X : Scheme.{0}}

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, loop through the regular value b
[relation] An actual continuous closed loop with its specified base value.
[status] definition
[scope] This structure contains a continuous map on the actual unit interval.
-/
structure BasedComplexLoop (b : ℂ) where
  path : C(unitInterval, ℂ)
  atZero : path 0 = b
  atOne : path 1 = b

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, embedded circle C
[relation] Exact injectivity modulo the two identified endpoints of the interval.
[status] definition
[scope] This excludes a multiple traversal or an additional self intersection.
-/
def IsSimpleComplexLoop {b : ℂ} (γ : BasedComplexLoop b) : Prop :=
  ∀ t u, γ.path t = γ.path u ↔ t = u ∨ (t = 0 ∧ u = 1) ∨ (t = 1 ∧ u = 0)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Sections VI.1.2 and VI.2.1, counter-clockwise loop around infinity
[relation] Actual exponential parametrization, clockwise in the affine coordinate.
[status] definition
[scope] The local coordinate at infinity, 1/(w-c), traverses counter-clockwise.
-/
def infinityCirclePath (c : ℂ) (r : ℝ) : C(unitInterval, ℂ) where
  toFun t := c + (r : ℂ) * Complex.exp (-((t : ℝ) : ℂ) * (2 * Real.pi * Complex.I))
  continuous_toFun := by fun_prop

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Sections VI.1.2 and VI.2.1; Complex.exp_two_pi_mul_I
[relation] The actual closed infinity circle with basepoint c+r.
[status] definition
[scope] Its simplicity is separately asserted for positive radius.
-/
def infinityCircleLoop (c : ℂ) (r : ℝ) : BasedComplexLoop (c + (r : ℂ)) where
  path := infinityCirclePath c r
  atZero := by simp [infinityCirclePath]
  atOne := by simp [infinityCirclePath, Complex.exp_neg, Complex.exp_two_pi_mul_I]

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, embedded infinity circle
[relation] Well-definedness target that a positive-radius parametrization traverses the circle once.
[status] statement
[scope] This is a precise property of the actual exponential map.
-/
def infinityCircleSimpleStatement (c : ℂ) (r : ℝ) (_hr : 0 < r) : Prop :=
  IsSimpleComplexLoop (infinityCircleLoop c r)

/--
[source] Serre1956; Mathlib401d
[locator] Section 2, number 5, underlying algebraic point of a complex point
[relation] The image of the unique point of Spec(C) under the actual scheme morphism.
[status] definition
[scope] Used only to test the actual algebraic smooth locus.
-/
def underlyingComplexPoint (s : X ⟶ Spec (CommRingCat.of ℂ)) (p : ComplexPoint s) : X :=
  p.val ⟨⊥, inferInstance⟩

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, singular values of w
[relation] Actual potential values of complex points outside the algebraic smooth locus.
[status] definition
[scope] Local finite presentation makes the smooth locus the standard open scheme locus.
-/
def criticalComplexValues (s : X ⟶ Spec (CommRingCat.of ℂ))
    (w : X ⟶ affineLine ℂ) [LocallyOfFinitePresentation w] : Set ℂ :=
  {z | ∃ p : ComplexPoint s, complexPotentialValue s w p = z ∧
    underlyingComplexPoint s p ∉ w.smoothLocus}

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, absence of singular values in the infinity-side disc
[relation] All actual finite critical values lie strictly inside the affine circle.
[status] definition
[scope] Thus the disc containing infinity in the projective line has no critical value.
-/
def CriticalValuesInsideCircle (s : X ⟶ Spec (CommRingCat.of ℂ))
    (w : X ⟶ affineLine ℂ) [LocallyOfFinitePresentation w] (c : ℂ) (r : ℝ) : Prop :=
  ∀ z ∈ criticalComplexValues s w, ‖z - c‖ < r

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, M = w inverse-image of C
[relation] The actual topological preimage of the image of the specified complex loop.
[status] definition
[scope] Its topology is the induced topology from the actual complex-point space.
-/
def loopPreimage (s : X ⟶ Spec (CommRingCat.of ℂ)) (w : X ⟶ affineLine ℂ)
    {b : ℂ} (γ : BasedComplexLoop b) : TopCat.{0} :=
  TopCat.of {p : ComplexPoint s // complexPotentialValue s w p ∈ Set.range γ.path}

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, inclusion M into V
[relation] Actual continuous subtype inclusion of the loop preimage.
[status] definition
[scope] This inclusion will induce the pair map gamma_i on relative singular homology.
-/
def loopPreimageInclusion (s : X ⟶ Spec (CommRingCat.of ℂ)) (w : X ⟶ affineLine ℂ)
    {b : ℂ} (γ : BasedComplexLoop b) : loopPreimage s w γ ⟶ complexPoints s :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, canonical cylinder quotient map
[relation] The actual class of (a,t) in the mapping torus.
[status] definition
[scope] Uses exactly the endpoint relation fixed in RelativeMonodromyStatements.
-/
def mappingTorusCylinderPoint (A : TopCat.{0}) (T : A ≃ₜ A) (a : A) (t : unitInterval) :
    mappingTorus A T :=
  Quotient.mk _ (a, t)

/--
[source] Przyjalkowski2018v2; Serre1956; Mathlib401d
[locator] Section VI.2.1, Ehresmann fibration and its mapping-torus presentation
[relation] An actual fibre-preserving homeomorphism to the actual algebraic loop preimage.
[status] definition
[scope] The potential equation and distinguished-fibre equation prevent arbitrary identifications.
-/
structure AlgebraicLoopPresentation (s : X ⟶ Spec (CommRingCat.of ℂ))
    (w : X ⟶ affineLine ℂ) {b : ℂ} (γ : BasedComplexLoop b) where
  clutching : complexTopologicalFiber s w b ≃ₜ complexTopologicalFiber s w b
  fiberEmbedding : mappingTorusFiberEmbeddingStatement (complexTopologicalFiber s w b) clutching
  identification : mappingTorus (complexTopologicalFiber s w b) clutching ≃ₜ loopPreimage s w γ
  fiberCompatibility : ∀ a,
    (identification (mappingTorusFiberInclusion _ clutching a)).val = a.val
  projectionCompatibility : ∀ a t,
    complexPotentialValue s w
      (identification (mappingTorusCylinderPoint _ clutching a t)).val =
      γ.path (unitInterval.symm t)

/--
[source] Przyjalkowski2018v2; Serre1956; Mathlib401d
[locator] Section VI.2.1, Ehresmann's lemma followed by the mapping-torus description
[relation] Existence of a potential-compatible mapping-torus presentation for a large regular circle.
[status] statement
[scope] Properness, smoothness of the total variety, over-C compatibility, radius and critical-value exclusion are explicit.
-/
def algebraicInfinityPresentationExistsStatement (s : X ⟶ Spec (CommRingCat.of ℂ))
    (w : X ⟶ affineLine ℂ) [LocallyOfFinitePresentation w]
    (_hw : w ≫ affineLineStructureMap ℂ = s) (_hp : IsProper w) (_hs : Smooth s)
    (c : ℂ) (r : ℝ) (_hr : 0 < r) (_hc : CriticalValuesInsideCircle s w c r) : Prop :=
  Nonempty (AlgebraicLoopPresentation s w (infinityCircleLoop c r))

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, the actual inclusion (M,V_b) into (V,V_b)
[relation] The pair extension induced by the specified homeomorphism and the actual subtype inclusion.
[status] definition
[scope] Ambient and fibre spaces are the complex points of the original algebraic potential.
-/
def algebraicPresentationExtension (s : X ⟶ Spec (CommRingCat.of ℂ))
    (w : X ⟶ affineLine ℂ) {b : ℂ} {γ : BasedComplexLoop b}
    (P : AlgebraicLoopPresentation s w γ) :
    PairExtension (mappingTorusPair (complexTopologicalFiber s w b) P.clutching P.fiberEmbedding) where
  ambient := complexPoints s
  inclusion := complexFiberInclusion s w b
  isEmbedding := Topology.IsEmbedding.subtypeVal
  ambientMap := TopCat.ofHom
    ⟨fun m => (P.identification m).val, continuous_subtype_val.comp P.identification.continuous⟩
  ambientIsEmbedding := Topology.IsEmbedding.subtypeVal.comp P.identification.isEmbedding
  commutes := by
    ext a
    exact P.fiberCompatibility a

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Sections VI.1.2 and VI.2.1, geometric input to the actual relative-monodromy construction
[relation] Instantiates the rational sweeping model from actual algebraic complex points and a compatible presentation.
[status] definition
[scope] Further inputs are only the named prism-descent and universal-coefficient proofs.
-/
def algebraicRationalSweepingModel (s : X ⟶ Spec (CommRingCat.of ℂ))
    (w : X ⟶ affineLine ℂ) {b : ℂ} {γ : BasedComplexLoop b}
    (P : AlgebraicLoopPresentation s w γ)
    (hs : canonicalSweepingWellDefinedStatement (R := ℚ)
      (complexTopologicalFiber s w b) P.clutching P.fiberEmbedding)
    (hu : ∀ i, kroneckerComparisonStatement ℚ (algebraicPotentialPair s w b) i) :
    RationalSweepingModel where
  fiber := complexTopologicalFiber s w b
  fiberTransport := P.clutching
  fiberEmbedding := P.fiberEmbedding
  sweepingWellDefined := hs
  extension := algebraicPresentationExtension s w P
  kronecker := hu

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definition 6.24 and Section VI.1.2, geometric relative cohomological monodromy
[relation] Actual linear operator on the actual relative singular cohomology of the algebraic potential.
[status] definition
[scope] It is derived from the potential-compatible mapping torus, not supplied independently.
-/
def algebraicRelativeMonodromy (s : X ⟶ Spec (CommRingCat.of ℂ))
    (w : X ⟶ affineLine ℂ) {b : ℂ} {γ : BasedComplexLoop b}
    (P : AlgebraicLoopPresentation s w γ)
    (hs : canonicalSweepingWellDefinedStatement (R := ℚ)
      (complexTopologicalFiber s w b) P.clutching P.fiberEmbedding)
    (hu : ∀ i, kroneckerComparisonStatement ℚ (algebraicPotentialPair s w b) i) (i : ℕ) :
    Module.End ℚ (algebraicRelativeCohomology s w b i) :=
  modelCohomologyMonodromy (algebraicRationalSweepingModel s w P hs hu) i

/--
[source] Przyjalkowski2018v2; Serre1956; Mathlib401d
[locator] Section VI.2.1, local triviality of the potential
[relation] The actual inverse image of a complex subset under the algebraic potential on points.
[status] definition
[scope] The topology is the actual subspace topology.
-/
def potentialPreimage (s : X ⟶ Spec (CommRingCat.of ℂ)) (w : X ⟶ affineLine ℂ)
    (U : Set ℂ) : TopCat.{0} :=
  TopCat.of {p : ComplexPoint s // complexPotentialValue s w p ∈ U}

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Sections VI.1.2 and VI.2.1, locally trivial fibration near infinity
[relation] Local triviality is an actual homeomorphism over an actual complex open neighborhood.
[status] definition
[scope] This condition also detects nonproper bifurcation values; critical-point exclusion alone is insufficient in the nonproper case.
-/
def PotentialLocallyTrivialAt (s : X ⟶ Spec (CommRingCat.of ℂ))
    (w : X ⟶ affineLine ℂ) (z : ℂ) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
    ∃ e : potentialPreimage s w U ≃ₜ ({u : ℂ // u ∈ U} × complexTopologicalFiber s w z),
      ∀ p, (e p).1.val = complexPotentialValue s w p.val

/--
[source] Przyjalkowski2018v2; KKP2017; Mathlib401d
[locator] Section VI.1.2, the regular neighborhood of infinity
[relation] The specified circle lies in a full outer region of actual local topological triviality.
[status] definition
[scope] Positive radius and all values on or outside the affine circle are included.
-/
def IsAdmissibleInfinityCircle (s : X ⟶ Spec (CommRingCat.of ℂ))
    (w : X ⟶ affineLine ℂ) (c : ℂ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ z : ℂ, r ≤ ‖z - c‖ → PotentialLocallyTrivialAt s w z

/--
[source] Przyjalkowski2018v2; Serre1956; Mathlib401d
[locator] Section VI.2.1, application of Ehresmann's lemma
[relation] Proper smooth algebraic data with no outer critical values give actual outer local triviality.
[status] statement
[scope] This is the algebraic-to-topological comparison theorem needed before invoking the circle-bundle argument.
-/
def properAdmissibleInfinityCircleStatement (s : X ⟶ Spec (CommRingCat.of ℂ))
    (w : X ⟶ affineLine ℂ) [LocallyOfFinitePresentation w]
    (_hw : w ≫ affineLineStructureMap ℂ = s) (_hp : IsProper w) (_hs : Smooth s)
    (c : ℂ) (r : ℝ) (_hr : 0 < r) (_hc : CriticalValuesInsideCircle s w c r) : Prop :=
  IsAdmissibleInfinityCircle s w c r

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, a locally trivial circle fibration is a mapping torus
[relation] A potential-compatible mapping-torus presentation exists on the admissible infinity circle.
[status] statement
[scope] Works with the actual possibly noncompact fibre; local triviality is expressed by explicit homeomorphisms.
-/
def admissibleCirclePresentationStatement (s : X ⟶ Spec (CommRingCat.of ℂ))
    (w : X ⟶ affineLine ℂ) (c : ℂ) (r : ℝ)
    (_ha : IsAdmissibleInfinityCircle s w c r) : Prop :=
  Nonempty (AlgebraicLoopPresentation s w (infinityCircleLoop c r))

/--
[source] Przyjalkowski2018v2; KKP2017; Mathlib401d
[locator] Sections VI.1.2 and VI.2.1, tame monodromy at infinity
[relation] Actual geometric and well-definedness data needed to construct tame relative monodromy.
[status] definition
[scope] The ambient scheme, complex topology, fibre, circle, homeomorphism and induced operators are all fixed by explicit constructions.
-/
structure TameInfinitySweepingData {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
    {h₁ : chartPolynomialBijectiveStatement 1} (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) where
  center : ℂ
  radius : ℝ
  admissible : IsAdmissibleInfinityCircle (tameOpenStructureMap C)
    (tameOpenPotential C hp) center radius
  presentation : AlgebraicLoopPresentation (tameOpenStructureMap C)
    (tameOpenPotential C hp) (infinityCircleLoop center radius)
  sweepingWellDefined : canonicalSweepingWellDefinedStatement (R := ℚ)
    (complexTopologicalFiber (tameOpenStructureMap C) (tameOpenPotential C hp)
      (center + (radius : ℂ))) presentation.clutching presentation.fiberEmbedding
  kronecker : ∀ i, kroneckerComparisonStatement ℚ
    (algebraicPotentialPair (tameOpenStructureMap C) (tameOpenPotential C hp)
      (center + (radius : ℂ))) i

/--
[source] Przyjalkowski2018v2; KKP2017; Mathlib401d
[locator] Section VI.1.2, existence of the monodromy transformation on relative cohomology
[relation] Existence target for the actual admissible circle and compatible sweeping construction.
[status] statement
[scope] Includes all explicit topological and universal-coefficient well-definedness obligations; it does not posit a free operator.
-/
def tameInfinitySweepingExistsStatement {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
    {h₁ : chartPolynomialBijectiveStatement 1} (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) (_hn : 0 < n) : Prop :=
  Nonempty (TameInfinitySweepingData C hp)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Sections VI.1.2 and VI.2.1, actual H and T from a tame compactification
[relation] The rational sweeping model determined by the actual tame open variety and potential.
[status] definition
[scope] This specializes the earlier actual relative-chain and dual-cochain constructions.
-/
def tameInfinityModel {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
    {h₁ : chartPolynomialBijectiveStatement 1} (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) (D : TameInfinitySweepingData C hp) :
    RationalSweepingModel :=
  algebraicRationalSweepingModel (tameOpenStructureMap C) (tameOpenPotential C hp)
    D.presentation D.sweepingWellDefined D.kronecker

/--
[source] Przyjalkowski2018v2; KKP2017; Mathlib401d
[locator] Section VI.1.2, paragraph preceding Definition 6.8
[relation] Degreewise unipotence bound for the actual tame relative-cohomology monodromy.
[status] statement
[scope] This is the normal-crossings monodromy theorem as an unproved target about the constructed operator.
-/
def tameDegreewiseUnipotenceStatement {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
    {h₁ : chartPolynomialBijectiveStatement 1} (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) (D : TameInfinitySweepingData C hp)
    (i : ℕ) : Prop :=
  (modelCohomologyMonodromy (tameInfinityModel C hp D) i - 1) ^ (i + 1) = 0

/--
[source] Przyjalkowski2018v2; KKP2017; Hironaka1975; Mathlib401d
[locator] Section VI.1.2, unipotence plus cohomological dimension of an n-dimensional complex pair
[relation] A single explicit cutoff for the actual graded monodromy logarithm.
[status] statement
[scope] Uses vanishing outside degrees zero through 2n, which remains a classical comparison theorem to prove.
-/
def tameUniformUnipotenceStatement {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
    {h₁ : chartPolynomialBijectiveStatement 1} (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) (D : TameInfinitySweepingData C hp) : Prop :=
  ∀ i : ℤ, (gradedRelativeMonodromy (tameInfinityModel C hp D) i - 1) ^ (2 * n + 1) = 0

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.1.2, a finite cutoff defining N = log T
[relation] Uses the explicit 2n+1 cutoff and its named unipotence proof.
[status] definition
[scope] This is proof-carrying truncation data for the already constructed operator.
-/
def tameUnipotenceWitness {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
    {h₁ : chartPolynomialBijectiveStatement 1} (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) (D : TameInfinitySweepingData C hp)
    (hu : tameUniformUnipotenceStatement C hp D) :
    RelativeMonodromyUnipotence (tameInfinityModel C hp D) where
  cutoff := 2 * n + 1
  positive := Nat.succ_pos _
  vanishes := hu

/--
[source] Przyjalkowski2018v2; Hironaka1975; Mathlib401d
[locator] Section VI.1.2; finite triangulation of complex algebraic pairs
[relation] Finite-dimensionality of the actual relative cohomology of the tame open pair.
[status] statement
[scope] This proposition supplies the precise finiteness input for dimensions in Definition 6.9.
-/
def tameRelativeCohomologyFiniteStatement {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
    {h₁ : chartPolynomialBijectiveStatement 1} (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) (D : TameInfinitySweepingData C hp) : Prop :=
  HasFiniteRelativeCohomology (tameInfinityModel C hp D)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definition 6.8, maximal nilpotency in the specified degree
[relation] The literal degreewise Fano-type condition on actual tame relative cohomology and log T.
[status] definition
[scope] The integer a is explicit, so no nonvanishing assumption is silently imposed on a zero group.
-/
def TameFanoTypeInDegree {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
    {h₁ : chartPolynomialBijectiveStatement 1} (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) (D : TameInfinitySweepingData C hp)
    (hu : tameUniformUnipotenceStatement C hp D) (a : ℤ) : Prop :=
  RelativeFanoTypeInDegree (tameInfinityModel C hp D) (tameUnipotenceWitness C hp D hu) n a

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definition 6.9, h^(p,q) with the review's corrected indexing
[relation] Actual monodromy Hodge-number formula attached to the actual tame algebraic model.
[status] definition
[scope] Finiteness and unipotence proofs are explicit; the Fano-type hypothesis controls the intended interpretation.
-/
def tameHHodgeNumber {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
    {h₁ : chartPolynomialBijectiveStatement 1} (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) (D : TameInfinitySweepingData C hp)
    (hu : tameUniformUnipotenceStatement C hp D)
    (hf : tameRelativeCohomologyFiniteStatement C hp D) (p q : ℤ) : ℕ :=
  relativeLandauGinzburgHodgeNumber (tameInfinityModel C hp D)
    (tameUnipotenceWitness C hp D hu) hf n p q

/--
[source] Przyjalkowski2018v2; KKP2017; Mathlib401d
[locator] Definition 6.9, independence of the admissible circle and compatible trivialization
[relation] Well-definedness target comparing the actual dimensions from two complete geometric constructions.
[status] statement
[scope] Neither an identification of the different fibres nor an equality of arbitrary operators is assumed.
-/
def tameHHodgeChoiceIndependenceStatement {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
    {h₁ : chartPolynomialBijectiveStatement 1} (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C)
    (D E : TameInfinitySweepingData C hp)
    (huD : tameUniformUnipotenceStatement C hp D)
    (huE : tameUniformUnipotenceStatement C hp E)
    (hfD : tameRelativeCohomologyFiniteStatement C hp D)
    (hfE : tameRelativeCohomologyFiniteStatement C hp E) (p q : ℤ) : Prop :=
  tameHHodgeNumber C hp D huD hfD p q = tameHHodgeNumber C hp E huE hfE p q

end Toric.PrzyjalkowskiAlgebraicMonodromyStatements
