module
public import Toric.PrzyjalkowskiMonodromyStatements
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Rational mixed Hodge structures and actual double-graded Hodge numbers
The rational realization, its scalar extension, the conjugation induced by
complex conjugation and the two filtrations are actual mathematical objects.
Purity means opposed induced filtrations on each actual weight quotient.
This module does not assert that an arbitrary filtration on a geometric
cohomology group is the canonical mixed Hodge structure on vanishing cycles.
-/
@[expose] public noncomputable section
open scoped TensorProduct BigOperators
namespace Toric.PrzyjalkowskiMixedHodgeStatements
open PrzyjalkowskiMonodromyStatements
universe u v
variable (V : Type u) [AddCommGroup V] [Module ℚ V]

/-- The actual complexification of a rational vector space.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Definitions 2.1.1, 2.1.9 and 2.3.1; induced filtrations 1.1.8–1.1.10.
[relation] explicit_rational_mixed_Hodge_construction
[status] definition; actual construction.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
abbrev Complexification := ℂ ⊗[ℚ] V

/-- The rational-linear map v ↦ 1 tensor v.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Definitions 2.1.1, 2.1.9 and 2.3.1; induced filtrations 1.1.8–1.1.10.
[relation] explicit_rational_mixed_Hodge_construction
[status] definition; actual construction.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def rationalRealization : V →ₗ[ℚ] Complexification V :=
  TensorProduct.mk ℚ ℂ V 1

/-- Conjugation on the actual scalar extension, induced on the first factor.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Definitions 2.1.1, 2.1.9 and 2.3.1; induced filtrations 1.1.8–1.1.10.
[relation] explicit_rational_mixed_Hodge_construction
[status] definition; actual construction.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def complexConjugation : Complexification V →ₗ[ℚ] Complexification V :=
  TensorProduct.map (Complex.conjAe.restrictScalars ℚ).toLinearMap
    (LinearMap.id : V →ₗ[ℚ] V)

/-- The complex span of the rational image of a rational subspace.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Definitions 2.1.1, 2.1.9 and 2.3.1; induced filtrations 1.1.8–1.1.10.
[relation] explicit_rational_mixed_Hodge_construction
[status] definition; actual construction.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def complexifiedSubspace (U : Submodule ℚ V) : Submodule ℂ (Complexification V) :=
  Submodule.span ℂ (rationalRealization V '' (U : Set V))

/-- Conjugate of an actual complex subspace.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Definitions 2.1.1, 2.1.9 and 2.3.1; induced filtrations 1.1.8–1.1.10.
[relation] explicit_rational_mixed_Hodge_construction
[status] definition; actual construction.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def conjugateSubspace (U : Submodule ℂ (Complexification V)) :
    Submodule ℂ (Complexification V) :=
  Submodule.span ℂ (complexConjugation V '' (U : Set (Complexification V)))

/-- A decreasing filtration is bounded, exhaustive and separated.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Definitions 2.1.1, 2.1.9 and 2.3.1; induced filtrations 1.1.8–1.1.10.
[relation] explicit_rational_mixed_Hodge_construction
[status] definition; actual construction.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def IsFiniteDecreasing {K : Type*} [Field K] {M : Type*}
    [AddCommGroup M] [Module K M] (F : ℤ → Submodule K M) : Prop :=
  Antitone F ∧ (∃ a : ℤ, ∀ i ≤ a, F i = ⊤) ∧ (∃ b : ℤ, ∀ i ≥ b, F i = ⊥)

/-- The complexified weight filtration.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Definitions 2.1.1, 2.1.9 and 2.3.1; induced filtrations 1.1.8–1.1.10.
[relation] explicit_rational_mixed_Hodge_construction
[status] definition; actual construction.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def complexWeightFiltration (W : ℤ → Submodule ℚ V) :
    ℤ → Submodule ℂ (Complexification V) := fun m => complexifiedSubspace V (W m)

/-- The actual quotient W_m(C)/W_(m-1)(C).

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Definitions 2.1.1, 2.1.9 and 2.3.1; induced filtrations 1.1.8–1.1.10.
[relation] explicit_rational_mixed_Hodge_construction
[status] definition; actual construction.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
abbrev ComplexWeightGraded (W : ℤ → Submodule ℚ V) (m : ℤ) :=
  WeightGraded (complexWeightFiltration V W) m

/-- A filtration induced on the weight subquotient by intersection and quotient image.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Definitions 2.1.1, 2.1.9 and 2.3.1; induced filtrations 1.1.8–1.1.10.
[relation] explicit_rational_mixed_Hodge_construction
[status] definition; actual construction.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def inducedWeightFiltration (W : ℤ → Submodule ℚ V)
    (F : ℤ → Submodule ℂ (Complexification V)) (m p : ℤ) :
    Submodule ℂ (ComplexWeightGraded V W m) :=
  ((F p).comap (complexWeightFiltration V W m).subtype).map
    (previousStep (complexWeightFiltration V W) m).mkQ

/-- Opposed filtrations characterize purity of a fixed weight.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Definitions 2.1.1, 2.1.9 and 2.3.1; induced filtrations 1.1.8–1.1.10.
[relation] explicit_rational_mixed_Hodge_construction
[status] definition; actual construction.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def IsPureOnWeight (W : ℤ → Submodule ℚ V)
    (F : ℤ → Submodule ℂ (Complexification V)) (m : ℤ) : Prop :=
  ∀ p : ℤ, IsCompl (inducedWeightFiltration V W F m p)
    (inducedWeightFiltration V W (fun q => conjugateSubspace V (F q)) m (m-p+1))

/-- A rational mixed Hodge structure on the actual rational vector space.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Definitions 2.1.1, 2.1.9 and 2.3.1; induced filtrations 1.1.8–1.1.10.
[relation] explicit_rational_mixed_Hodge_construction
[status] definition; actual construction.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
structure MixedHodgeStructure where
  weight : ℤ → Submodule ℚ V
  hodge : ℤ → Submodule ℂ (Complexification V)
  finiteDimension : FiniteDimensional ℚ V
  weightFinite : IsFiniteIncreasing weight
  hodgeFinite : IsFiniteDecreasing hodge
  pure : ∀ m : ℤ, IsPureOnWeight V weight hodge m

variable {V}

/-- The actual next step inside the p-th Hodge piece of the weight quotient.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Definitions 2.1.1, 2.1.9 and 2.3.1; induced filtrations 1.1.8–1.1.10.
[relation] explicit_rational_mixed_Hodge_construction
[status] definition; actual construction.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def nextHodgeStep (H : MixedHodgeStructure V) (m p : ℤ) :
    Submodule ℂ (inducedWeightFiltration V H.weight H.hodge m p) :=
  (inducedWeightFiltration V H.weight H.hodge m (p+1)).comap
    (inducedWeightFiltration V H.weight H.hodge m p).subtype

/-- Actual double-graded vector space Gr_F^p Gr_W^(p+q).

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Definitions 2.1.1, 2.1.9 and 2.3.1; induced filtrations 1.1.8–1.1.10.
[relation] explicit_rational_mixed_Hodge_construction
[status] definition; actual construction.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
abbrev MixedHodgeGraded (H : MixedHodgeStructure V) (p q : ℤ) :=
  (inducedWeightFiltration V H.weight H.hodge (p+q) p) ⧸ nextHodgeStep H (p+q) p

/-- Hodge number computed from the actual double quotient.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Section 2.3; Przyjalkowski Definition 6.12, i^(p,q) of a mixed Hodge structure.
[relation] explicit_rational_mixed_Hodge_construction
[status] definition; actual construction.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def mixedHodgeNumber (H : MixedHodgeStructure V) (p q : ℤ) : ℕ :=
  Module.finrank ℂ (MixedHodgeGraded H p q)

/-- The pure (p,q)-piece inside the actual weight quotient.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Definitions 2.1.1, 2.1.9 and 2.3.1; induced filtrations 1.1.8–1.1.10.
[relation] explicit_rational_mixed_Hodge_construction
[status] definition; actual construction.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def pureHodgePiece (H : MixedHodgeStructure V) (p q : ℤ) :
    Submodule ℂ (ComplexWeightGraded V H.weight (p+q)) :=
  inducedWeightFiltration V H.weight H.hodge (p+q) p ⊓
    inducedWeightFiltration V H.weight
      (fun r => conjugateSubspace V (H.hodge r)) (p+q) q

/-- The canonical conjugation squares to the identity and is complex-antilinear.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Definitions 2.1.1, 2.1.9 and 2.3.1; induced filtrations 1.1.8–1.1.10.
[relation] explicit_rational_mixed_Hodge_construction
[status] statement; target proposition, no proof supplied.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def complexConjugationLawsStatement : Prop :=
  (∀ x : Complexification V, complexConjugation V (complexConjugation V x) = x) ∧
  (∀ (a : ℂ) (x : Complexification V),
    complexConjugation V (a • x) = star a • complexConjugation V x)

/-- Complexification of a rational subspace is invariant under the actual conjugation.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Definitions 2.1.1, 2.1.9 and 2.3.1; induced filtrations 1.1.8–1.1.10.
[relation] explicit_rational_mixed_Hodge_construction
[status] statement; target proposition, no proof supplied.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def rationalWeightConjugationStatement (U : Submodule ℚ V) : Prop :=
  conjugateSubspace V (complexifiedSubspace V U) = complexifiedSubspace V U

/-- Scalar extension commutes with the actual associated graded quotient.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II 1.1.8–1.1.10; flat scalar extension from Q to C.
[relation] explicit_rational_mixed_Hodge_construction
[status] statement; target proposition, no proof supplied.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def weightScalarExtensionStatement (W : ℤ → Submodule ℚ V)
    (_hW : IsFiniteIncreasing W) (m : ℤ) : Prop :=
  Nonempty ((ℂ ⊗[ℚ] WeightGraded W m) ≃ₗ[ℂ] ComplexWeightGraded V W m)

/-- The quotients defining the Hodge numbers are finite-dimensional.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Definitions 2.1.1, 2.1.9 and 2.3.1; induced filtrations 1.1.8–1.1.10.
[relation] explicit_rational_mixed_Hodge_construction
[status] statement; target proposition, no proof supplied.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def mixedHodgeGradedFiniteStatement (H : MixedHodgeStructure V) (p q : ℤ) : Prop :=
  FiniteDimensional ℂ (MixedHodgeGraded H p q)

/-- The quotient definition agrees with the pure-piece dimension.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Definitions 2.1.1, 2.1.9 and 2.3.1; induced filtrations 1.1.8–1.1.10.
[relation] explicit_rational_mixed_Hodge_construction
[status] statement; target proposition, no proof supplied.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def pureHodgePieceDimensionStatement (H : MixedHodgeStructure V) (p q : ℤ) : Prop :=
  mixedHodgeNumber H p q = Module.finrank ℂ (pureHodgePiece H p q)

/-- Conjugate pure pieces have equal dimensions.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Definitions 2.1.1, 2.1.9 and 2.3.1; induced filtrations 1.1.8–1.1.10.
[relation] explicit_rational_mixed_Hodge_construction
[status] statement; target proposition, no proof supplied.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def mixedHodgeSymmetryStatement (H : MixedHodgeStructure V) (p q : ℤ) : Prop :=
  mixedHodgeNumber H p q = mixedHodgeNumber H q p

/-- Only finitely many double-graded pieces have nonzero dimension.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Definitions 2.1.1, 2.1.9 and 2.3.1; induced filtrations 1.1.8–1.1.10.
[relation] explicit_rational_mixed_Hodge_construction
[status] statement; target proposition, no proof supplied.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def mixedHodgeFiniteSupportStatement (H : MixedHodgeStructure V) : Prop :=
  (Function.support (fun pq : ℤ × ℤ => mixedHodgeNumber H pq.1 pq.2)).Finite

/-- All actual double-graded dimensions sum to the rational dimension.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Definitions 2.1.1, 2.1.9 and 2.3.1; induced filtrations 1.1.8–1.1.10.
[relation] explicit_rational_mixed_Hodge_construction
[status] statement; target proposition, no proof supplied.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def mixedHodgeTotalDimensionStatement (H : MixedHodgeStructure V) : Prop :=
  (∑ᶠ pq : ℤ × ℤ, mixedHodgeNumber H pq.1 pq.2) = Module.finrank ℚ V

variable {V' : Type v} [AddCommGroup V'] [Module ℚ V']

/-- A morphism is an actual rational-linear map compatible with both filtrations.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II Definition 2.3.3.
[relation] explicit_rational_mixed_Hodge_construction
[status] definition; actual construction.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
structure MixedHodgeMorphism (H : MixedHodgeStructure V) (H' : MixedHodgeStructure V') where
  toLinearMap : V →ₗ[ℚ] V'
  weightCompatible : ∀ m, (H.weight m).map toLinearMap ≤ H'.weight m
  hodgeCompatible : ∀ p, (H.hodge p).map (toLinearMap.baseChange ℂ) ≤ H'.hodge p

/-- Strict compatibility of an actual mixed Hodge morphism with both filtrations.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II Theorem 2.3.5(iii); strictness of mixed Hodge morphisms.
[relation] explicit_rational_mixed_Hodge_construction
[status] statement; target proposition, no proof supplied.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def mixedHodgeMorphismStrictStatement {H : MixedHodgeStructure V}
    {H' : MixedHodgeStructure V'} (f : MixedHodgeMorphism H H') : Prop :=
  (∀ m, (H.weight m).map f.toLinearMap = LinearMap.range f.toLinearMap ⊓ H'.weight m) ∧
  (∀ p, (H.hodge p).map (f.toLinearMap.baseChange ℂ) =
    LinearMap.range (f.toLinearMap.baseChange ℂ) ⊓ H'.hodge p)

/-- Equality of Hodge numbers under a rational isomorphism preserving the two filtrations.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II, Definitions 2.1.1, 2.1.9 and 2.3.1; induced filtrations 1.1.8–1.1.10.
[relation] explicit_rational_mixed_Hodge_construction
[status] statement; target proposition, no proof supplied.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def mixedHodgeIsoInvarianceStatement (H : MixedHodgeStructure V)
    (H' : MixedHodgeStructure V') (e : V ≃ₗ[ℚ] V')
    (_hW : ∀ m, (H.weight m).map e.toLinearMap = H'.weight m)
    (_hF : ∀ p, (H.hodge p).map (e.toLinearMap.baseChange ℂ) = H'.hodge p)
    (p q : ℤ) : Prop := mixedHodgeNumber H p q = mixedHodgeNumber H' p q

/-- The weight filtration of the Tate twist by r.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II Section 2.1, Tate structure Z(1); Q(r) has weight -2r.
[relation] explicit_rational_mixed_Hodge_construction
[status] definition; actual construction.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def tateWeightFiltration (H : MixedHodgeStructure V) (r : ℤ) : ℤ → Submodule ℚ V :=
  fun m => H.weight (m+2*r)

/-- The Hodge filtration of the Tate twist by r.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II Section 2.1, Tate structure Z(1); Q(r) has type (-r,-r).
[relation] explicit_rational_mixed_Hodge_construction
[status] definition; actual construction.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def tateHodgeFiltration (H : MixedHodgeStructure V) (r : ℤ) :
    ℤ → Submodule ℂ (Complexification V) := fun p => H.hodge (p+r)

/-- The explicitly shifted filtrations satisfy the mixed Hodge axioms.

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II Section 2.1–2.3, tensor product with Q(r).
[relation] explicit_rational_mixed_Hodge_construction
[status] statement; target proposition, no proof supplied.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def tateTwistWellDefinedStatement (H : MixedHodgeStructure V) (r : ℤ) : Prop :=
  ∃ H' : MixedHodgeStructure V, H'.weight = tateWeightFiltration H r ∧
    H'.hodge = tateHodgeFiltration H r

/-- Tate twisting shifts the actual Hodge numbers by (r,r).

[source] Deligne1971; Przyjalkowski2018v2; Mathlib401d
[locator] Deligne II Section 2.1–2.3, tensor product with Q(r).
[relation] explicit_rational_mixed_Hodge_construction
[status] statement; target proposition, no proof supplied.
[scope] Rational mixed Hodge linear algebra; no canonical geometric realization is assumed.
-/
def tateTwistNumberStatement (H H' : MixedHodgeStructure V) (r p q : ℤ)
    (_hW : H'.weight = tateWeightFiltration H r)
    (_hF : H'.hodge = tateHodgeFiltration H r) : Prop :=
  mixedHodgeNumber H' p q = mixedHodgeNumber H (p+r) (q+r)

end Toric.PrzyjalkowskiMixedHodgeStatements
