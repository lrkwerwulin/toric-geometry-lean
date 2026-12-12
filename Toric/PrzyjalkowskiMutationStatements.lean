module
public import Toric.PrzyjalkowskiMinkowskiStatements
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Logic.Relation

/-!
# Algebraic and combinatorial mutations

The primary source is Akhtar--Coates--Galkin--Kasprzyk, arXiv:1212.1785,
Definitions 2.5, 3.1, 3.3, Lemma 2.8 and Propositions 3.8, 3.15.
The review mentions these constructions in Remarks 5.4--5.5.
Rational pullbacks use the actual fraction field of the Laurent group algebra.
Negative slice divisibility is explicit, so a birational substitution is never
silently treated as a Laurent polynomial. Combinatorial factors use the vertex
inclusion of the source, which is strictly weaker than a Minkowski factorization
of every full negative slice. No maximal-mutability classification is claimed.
All Statement names denote unproved propositions.
-/

@[expose] public noncomputable section

namespace Toric.PrzyjalkowskiMutationStatements

open FanoMirrorStatements PrzyjalkowskiNewtonStatements PrzyjalkowskiPeriodStatements
open PrzyjalkowskiMinkowskiStatements
open scoped BigOperators

variable {n : ℕ}

/-- The fraction field of the actual Laurent group algebra.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Section 2; Mathlib FractionRing.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] This is the actual field of rational functions on the torus, not an abstract placeholder.
-/
abbrev LaurentFractionField (n : ℕ) := FractionRing (LaurentAlgebra ℂ n)

/-- Canonical inclusion of Laurent functions in the rational function field.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Section 2.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Injectivity follows from the integral-domain structure and is recorded separately.
-/
def toLaurentFraction (f : LaurentAlgebra ℂ n) : LaurentFractionField n :=
  algebraMap (LaurentAlgebra ℂ n) (LaurentFractionField n) f

/-- An integral primitive covector.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Definition 3.1.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Surjectivity of the integer pairing is the basis-independent primitiveness criterion.
-/
def IsPrimitiveCovector (w : Lattice n) : Prop :=
  Function.Surjective (fun m : Lattice n => pairing m w)

/-- The real height functional induced by the integer covector.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Definition 3.1.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The pairing uses the local lattice realization and real bilinear pairing.
-/
def realHeight (w : Lattice n) (x : RealSpace n) : ℝ :=
  realPairing (realize w) x

/-- The actual finite-support homogeneous part of a Laurent polynomial.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Example 2.2, height decomposition.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Retains the monomial of height h; it is not the coefficient polynomial after splitting a lattice basis.
-/
def heightPart (f : LaurentAlgebra ℂ n) (w : Lattice n) (h : ℤ) :
    LaurentAlgebra ℂ n :=
  ∑ m ∈ laurentSupport f, if pairing m w = h then (f.coeff m) • chi m else 0

/-- The finite set of heights occurring in a Laurent polynomial.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Example 2.2.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Empty for the zero Laurent polynomial.
-/
def occurringHeights (f : LaurentAlgebra ℂ n) (w : Lattice n) : Finset ℤ :=
  (laurentSupport f).image (fun m => pairing m w)

/-- Height-zero Laurent functions.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Example 2.2, factor independent of the changed coordinate.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] This invariant formulation says every nonzero exponent is in the covector kernel.
-/
def HasHeightZero (A : LaurentAlgebra ℂ n) (w : Lattice n) : Prop :=
  ∀ m ∈ laurentSupport A, pairing m w = 0

/-- The actual rational pullback of a Laurent polynomial by a mutation.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Example 2.2 and Definition 2.5.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Each character chi(m) is multiplied by A raised to the integer height. A nonzero and height-zero hypothesis belongs to mutation predicates.
-/
def mutationPullback (w : Lattice n) (A f : LaurentAlgebra ℂ n) :
    LaurentFractionField n :=
  ∑ m ∈ laurentSupport f,
    toLaurentFraction ((f.coeff m) • chi m) * toLaurentFraction A ^ (pairing m w)

/-- Divisibility of all negative homogeneous parts.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Example 2.2 and Remark 2.3.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Only finitely many heights occur; writing all negative heights includes the trivially divisible zero parts.
-/
def NegativeHeightDivisibility (w : Lattice n) (A f : LaurentAlgebra ℂ n) : Prop :=
  ∀ h : ℤ, h < 0 → A ^ (-h).toNat ∣ heightPart f w h

/-- Elementary mutation between actual Laurent polynomials.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Definition 2.5, generalized as Remark 2.6.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The target is required to lie in the Laurent algebra by an equality in its actual fraction field.
-/
def IsElementaryMutation (f g : LaurentAlgebra ℂ n) (w : Lattice n)
    (A : LaurentAlgebra ℂ n) : Prop :=
  IsPrimitiveCovector w ∧ A ≠ 0 ∧ HasHeightZero A w ∧
    mutationPullback w A f = toLaurentFraction g

/-- A mutation allowing lattice coordinate changes before and after.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Definition 2.5.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] GL(n,Z) changes are actual additive lattice equivalences.
-/
def IsMutationStep (f g : LaurentAlgebra ℂ n) : Prop :=
  ∃ e₁ e₂ : Lattice n ≃+ Lattice n, ∃ w : Lattice n,
    ∃ A : LaurentAlgebra ℂ n,
      IsElementaryMutation (monomialSubstitution e₁ f) (monomialSubstitution e₂ g) w A

/-- Mutation equivalence as a finite chain.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] Review Remark 5.4; ACGK Section 2.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Reflexive transitive closure records an actual finite chain of mutation steps.
-/
def MutationEquivalent (f g : LaurentAlgebra ℂ n) : Prop :=
  Relation.ReflTransGen IsMutationStep f g

/-- Integral points in a prescribed height slice.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Definition 3.1, w_h(P).
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] This is the convex hull of lattice points in the slice, not the whole real slice.
-/
def latticeHeightSlice (P : Set (RealSpace n)) (w : Lattice n) (h : ℤ) :
    Set (RealSpace n) :=
  convexHull ℝ (realize '' {m : Lattice n | realize m ∈ P ∧ pairing m w = h})

/-- A nonnegative real dilation of a set.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Definition 3.3.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Defined for all integer scalars as a pointwise image; usage below selects nonnegative integers.
-/
def dilateSet (h : ℤ) (P : Set (RealSpace n)) : Set (RealSpace n) :=
  (fun x => (h : ℝ) • x) '' P

/-- Extreme-point criterion for vertices of a convex polytope.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Definition 3.3, V(P); CLS Chapter 2.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The open-segment criterion avoids choosing a redundant finite vertex presentation.
-/
def IsPolytopeVertex (P : Set (RealSpace n)) (x : RealSpace n) : Prop :=
  x ∈ P ∧ ∀ y ∈ P, ∀ z ∈ P, ∀ t : ℝ, 0 < t → t < 1 →
    x = (1 - t) • y + t • z → y = z

/-- Attained minimum and maximum integer heights.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Definition 3.1.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Attainment is included so arbitrary larger interval bounds cannot change the intended data.
-/
def HasHeightBounds (P : Set (RealSpace n)) (w : Lattice n) (lo hi : ℤ) : Prop :=
  (∀ x ∈ P, (lo : ℝ) ≤ realHeight w x ∧ realHeight w x ≤ (hi : ℝ)) ∧
  (∃ x ∈ P, realHeight w x = (lo : ℝ)) ∧
  (∃ x ∈ P, realHeight w x = (hi : ℝ))

/-- Valid factor and negative-height remainders for a combinatorial mutation.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Definition 3.3.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The vertex inclusion is weaker than equality with every negative slice, as required by the source. Empty G_h is allowed.
-/
def IsCombinatorialFactor (P F : Set (RealSpace n)) (w : Lattice n)
    (lo hi : ℤ) (G : ℤ → Set (RealSpace n)) : Prop :=
  IsLatticePolytope P ∧ IsPrimitiveCovector w ∧ HasHeightBounds P w lo hi ∧
  IsLatticePolytope F ∧ F.Nonempty ∧ (∀ x ∈ F, realHeight w x = 0) ∧
  ∀ h : ℤ, lo ≤ h → h < 0 →
    IsLatticePolytope (G h) ∧
    {x | IsPolytopeVertex P x ∧ realHeight w x = (h : ℝ)} ⊆
      minkowskiSum (G h) (dilateSet (-h) F) ∧
    minkowskiSum (G h) (dilateSet (-h) F) ⊆ latticeHeightSlice P w h

/-- The actual convex-hull construction of a combinatorial mutation.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Definition 3.3.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The two bounded integer height ranges are explicit; factor validity is a separate predicate.
-/
def combinatorialMutation (P F : Set (RealSpace n)) (w : Lattice n)
    (lo hi : ℤ) (G : ℤ → Set (RealSpace n)) : Set (RealSpace n) :=
  convexHull ℝ ({x | ∃ h : ℤ, lo ≤ h ∧ h < 0 ∧ x ∈ G h} ∪
    {x | ∃ h : ℤ, 0 ≤ h ∧ h ≤ hi ∧
      x ∈ minkowskiSum (latticeHeightSlice P w h) (dilateSet h F)})

/-- The lattice-point counting function of dilates.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Proposition 3.15.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Nat.card is total; finiteness of the bounded polar is an explicit dependency in the relevant theorem.
-/
def latticePointCount (P : Set (RealSpace n)) (k : ℕ) : ℕ :=
  Nat.card {m : Lattice n // realize m ∈ dilateSet (k : ℤ) P}

/-- The actual Ehrhart coefficient series of a real polytope.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Proposition 3.15.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The coefficient counts actual integer points, not a freely supplied sequence.
-/
def ehrhartSeries (P : Set (RealSpace n)) : PowerSeries ℕ :=
  PowerSeries.mk (latticePointCount P)

/-- Injectivity of the Laurent fraction inclusion.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] Mathlib FractionRing; derived well-definedness.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] Supplies the equality reflection needed to regard a rational pullback as a unique Laurent polynomial.
-/
def laurentFractionInjectiveStatement : Prop :=
  Function.Injective (@toLaurentFraction n)

/-- Coefficient formula for homogeneous parts.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Example 2.2.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] The predicate is equality of actual coefficients.
-/
def heightPartCoefficientStatement (f : LaurentAlgebra ℂ n) (w m : Lattice n)
    (h : ℤ) : Prop :=
  (heightPart f w h).coeff m = if pairing m w = h then f.coeff m else 0

/-- Reconstruction from the finitely many homogeneous parts.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Example 2.2.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] Includes f=0 with an empty sum.
-/
def heightReconstructionStatement (f : LaurentAlgebra ℂ n) (w : Lattice n) : Prop :=
  f = ∑ h ∈ occurringHeights f w, heightPart f w h

/-- The rational mutation pullback is multiplicative.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Section 2, birational pullback.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] A is required nonzero; the map is not falsely asserted multiplicative for A=0 with negative exponents.
-/
def mutationMultiplicativeStatement (w : Lattice n) (A f g : LaurentAlgebra ℂ n) : Prop :=
  A ≠ 0 → mutationPullback w A (f * g) =
    mutationPullback w A f * mutationPullback w A g

/-- The rational mutation pullback is additive.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Section 2, birational pullback.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] Finite-support cancellation is included.
-/
def mutationAdditiveStatement (w : Lattice n) (A f g : LaurentAlgebra ℂ n) : Prop :=
  mutationPullback w A (f + g) = mutationPullback w A f + mutationPullback w A g

/-- A nonzero height-zero factor is fixed by its mutation.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Example 2.2.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] This is the key identity for constructing the inverse birational map.
-/
def mutationFixesFactorStatement (w : Lattice n) (A : LaurentAlgebra ℂ n) : Prop :=
  A ≠ 0 → HasHeightZero A w → mutationPullback w A A = toLaurentFraction A

/-- The negative-height divisibility criterion for a Laurent target.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Example 2.2 and Remark 2.3.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] Equivalence is stated before choosing any quotient representative; no quotient is picked without a divisibility witness.
-/
def mutationLaurentCriterionStatement (w : Lattice n) (A f : LaurentAlgebra ℂ n) : Prop :=
  IsPrimitiveCovector w → A ≠ 0 → HasHeightZero A w →
    (NegativeHeightDivisibility w A f ↔
      ∃ g : LaurentAlgebra ℂ n, mutationPullback w A f = toLaurentFraction g)

/-- Uniqueness of a Laurent target for the fixed rational mutation.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Section 2; fraction-ring injectivity.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] No existence conclusion is bundled into uniqueness.
-/
def mutationTargetUniqueStatement (w : Lattice n) (A f g₁ g₂ : LaurentAlgebra ℂ n) : Prop :=
  mutationPullback w A f = toLaurentFraction g₁ →
  mutationPullback w A f = toLaurentFraction g₂ → g₁ = g₂

/-- The inverse mutation uses the negative height covector.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Definition 2.5.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] The factor remains the same because it is homogeneous of height zero.
-/
def elementaryMutationInverseStatement (f g : LaurentAlgebra ℂ n) (w : Lattice n)
    (A : LaurentAlgebra ℂ n) : Prop :=
  IsElementaryMutation f g w A → IsElementaryMutation g f (-w) A

/-- Mutation preserves every constant term of powers.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Lemma 2.8.
[relation] literature_statement
[status] statement; proposition defined without a proof.
[scope] This is a formal algebraic period statement; no analytic contour is asserted here.
-/
def elementaryMutationPeriodStatement (f g : LaurentAlgebra ℂ n) (w : Lattice n)
    (A : LaurentAlgebra ℂ n) : Prop :=
  IsElementaryMutation f g w A → constantTermSeries f = constantTermSeries g

/-- Finite mutation chains preserve the formal period.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Lemma 2.8; review Remark 5.5.
[relation] literature_statement
[status] statement; proposition defined without a proof.
[scope] The chain uses actual Laurent targets at each step.
-/
def mutationEquivalentPeriodStatement (f g : LaurentAlgebra ℂ n) : Prop :=
  MutationEquivalent f g → constantTermSeries f = constantTermSeries g

/-- Mutation equivalence is an equivalence relation.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] Review Remark 5.4; ACGK Section 2.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] Symmetry depends on the inverse elementary mutation target above.
-/
def mutationEquivalenceRelationStatement : Prop :=
  Equivalence (@MutationEquivalent n)

/-- Valid combinatorial mutation remains a lattice polytope.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Definition 3.3.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] The bounded height interval and finite lattice-hull property are necessary.
-/
def combinatorialMutationLatticeStatement (P F : Set (RealSpace n)) (w : Lattice n)
    (lo hi : ℤ) (G : ℤ → Set (RealSpace n)) : Prop :=
  IsCombinatorialFactor P F w lo hi G →
    IsLatticePolytope (combinatorialMutation P F w lo hi G)

/-- The resulting polytope is independent of negative-height remainders.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Proposition 3.8.
[relation] literature_statement
[status] statement; proposition defined without a proof.
[scope] Both choices satisfy the exact factor conditions; no independence of the factor F is claimed.
-/
def combinatorialMutationIndependentStatement (P F : Set (RealSpace n)) (w : Lattice n)
    (lo hi : ℤ) (G G' : ℤ → Set (RealSpace n)) : Prop :=
  IsCombinatorialFactor P F w lo hi G →
  IsCombinatorialFactor P F w lo hi G' →
    combinatorialMutation P F w lo hi G = combinatorialMutation P F w lo hi G' 

/-- Dual Ehrhart coefficients are preserved under mutation.

[source] Przyjalkowski2018v2; ACGK2012; MathlibPinned
[locator] ACGK Proposition 3.15.
[relation] literature_statement
[status] statement; proposition defined without a proof.
[scope] Origin interiority ensures bounded polars; the theorem concerns the dual polytopes, not the original Ehrhart series.
-/
def mutationDualEhrhartStatement (P F : Set (RealSpace n)) (w : Lattice n)
    (lo hi : ℤ) (G : ℤ → Set (RealSpace n)) : Prop :=
  IsCombinatorialFactor P F w lo hi G → (0 : RealSpace n) ∈ interior P →
    ehrhartSeries (negativePolar (combinatorialMutation P F w lo hi G)) =
      ehrhartSeries (negativePolar P)

end Toric.PrzyjalkowskiMutationStatements
