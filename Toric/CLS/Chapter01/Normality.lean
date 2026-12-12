module
public import Toric.CLS.Chapter01.Background
public import Toric.CLS.Chapter01.Cones
public import Toric.NormalityStatements
public import Toric.LatticeTorusStatements
public import Toric.Action
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# CLS Chapter 1, Section 1.3: exact statement targets

These declarations define the mathematical propositions; they do not prove
those propositions. The semantics use actual polynomial zero loci, semigroup
algebras, unital point maps, lattice inclusions, tangent spaces and localizations.
The geometric toric and smooth predicates are defined independently in Affine
and Background. The normality targets reuse the intrinsic saturation from the
existing project, hence never replace the character lattice ZS by an oversized
ambient lattice. Every declaration is traceable to the checked source.

Source PDF SHA256 b636f63835f372e9cadbc9f667f47882c43f0c87ed92c12e1f968620b0ad53de.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open Toric.ConeFaceStatements Toric.NormalityStatements Toric.LatticeTorusStatements

namespace Toric.CLS.Chapter01.Normality

variable {n m r s t : ℕ}

/-- [source] CLS2011
[locator] Proposition 1.3.1, p.35.
[relation] closed-point/maximal-ideal correspondence
[status] statement; target proposition, unproved
[scope] Unital semigroup points; maximal ideals, not all prime ideals.
-/
def semigroupMaximalIdealCorrespondenceStatement (S : AffineSemigroup n) : Prop :=
  ∀ I : Ideal (S.Algebra ℂ), I.IsMaximal ↔
    ∃! p : SemigroupPoint ℂ S, RingHom.ker (pointEquiv p).toRingHom = I

/-- [source] CLS2011
[locator] Proposition 1.3.1 proof, p.35.
[relation] actual coordinate construction
[status] definition
[scope] The chosen finite family determines the ambient coordinates.
-/
def semigroupPointCoordinates (A : Fin s → Lattice n)
    (p : SemigroupPoint ℂ (generatedSemigroup A)) : Fin s → ℂ :=
  fun j => p (Multiplicative.ofAdd (⟨A j, generator_mem A j⟩ : generatedSemigroup A))

/-- [source] CLS2011
[locator] Proposition 1.3.1, p.35; Exercise 1.3.1(a), p.47.
[relation] explicit bijective correspondence and construction obligation
[status] statement; target proposition, unproved
[scope] Includes existence of the point and uniqueness of the unital semigroup homomorphism.
-/
def semigroupPointVarietyCorrespondenceStatement (A : Fin s → Lattice n) : Prop :=
  (∀ p : SemigroupPoint ℂ (generatedSemigroup A),
    semigroupPointCoordinates A p ∈ monomialVariety A) ∧
  (∀ x : monomialVariety A, ∃! p : SemigroupPoint ℂ (generatedSemigroup A),
    semigroupPointCoordinates A p = x.val)

/-- [source] CLS2011
[locator] Section 1.3, pointedness paragraph before Proposition 1.3.2, p.36.
[relation] definition implementation
[status] definition
[scope] Pointedness concerns invertible additive elements; it is not torsion-freeness.
-/
def PointedSemigroup (S : AddSubmonoid (Lattice n)) : Prop :=
  ∀ a ∈ S, -a ∈ S → a = 0

/-- [source] CLS2011
[locator] Proposition 1.3.2, p.36.
[relation] actual fixed-point predicate
[status] definition
[scope] Uses the existing character-multiplication action on unital semigroup points.
-/
def IsFixedSemigroupPoint (S : AddSubmonoid (Lattice n))
    (p : SemigroupPoint ℂ S) : Prop :=
  ∀ z : Torus ℂ n, torusAction S z p = p

/-- [source] CLS2011
[locator] Proposition 1.3.2(a), p.36, equation (1.3.1).
[relation] literal existence, uniqueness and value formula
[status] statement; target proposition, unproved
[scope] The ambient torus acts through the intrinsic torus; its surjection suffices for fixed points.
-/
def fixedPointCriterionStatement (S : AffineSemigroup n) : Prop :=
  ((∃ p : SemigroupPoint ℂ S, IsFixedSemigroupPoint S.toAddSubmonoid p) ↔
    PointedSemigroup S.toAddSubmonoid) ∧
  (∀ p : SemigroupPoint ℂ S, IsFixedSemigroupPoint S.toAddSubmonoid p →
    ∀ a : S, p (Multiplicative.ofAdd a) = if a = 0 then 1 else 0) ∧
  (∀ p q : SemigroupPoint ℂ S,
    IsFixedSemigroupPoint S.toAddSubmonoid p →
    IsFixedSemigroupPoint S.toAddSubmonoid q → p = q)

/-- [source] CLS2011
[locator] Proposition 1.3.2(b), p.36.
[relation] coordinate origin criterion
[status] statement; target proposition, unproved
[scope] The nonzero generator hypothesis is explicit and essential.
-/
def fixedPointOriginCriterionStatement (A : Fin s → Lattice n) : Prop :=
  (∀ i, A i ≠ 0) →
    ((∃ p : SemigroupPoint ℂ (generatedSemigroup A),
      IsFixedSemigroupPoint (generatedSemigroup A) p) ↔
      (0 : Fin s → ℂ) ∈ monomialVariety A)

/-- [source] CLS2011
[locator] Corollary 1.3.3, p.36.
[relation] full-dimensional cone/fixed-point equivalence
[status] statement; target proposition, unproved
[scope] Strong convexity of sigma is assumed; it does not by itself imply existence of a fixed point.
-/
def coneFixedPointCriterionStatement (C : Cone n) : Prop :=
  RationalPolyhedral C → StronglyConvex C →
    ((∃ p : SemigroupPoint ℂ (latticePoints (dualCone C)),
      IsFixedSemigroupPoint (latticePoints (dualCone C)) p) ↔
      coneDimension C = n)

/-- [source] CLS2011
[locator] Corollary 1.3.3, p.36, displayed maximal ideal.
[relation] actual monomial ideal
[status] definition
[scope] Zero exponent is excluded from the set of generators.
-/
def nonzeroMonomialIdeal (S : AddSubmonoid (Lattice n)) :
    Ideal (AddMonoidAlgebra ℂ S) :=
  Ideal.span {q | ∃ a : S, a ≠ 0 ∧ q = chi a}

/-- [source] CLS2011
[locator] Corollary 1.3.3, p.36.
[relation] unique closed point with the displayed maximal ideal
[status] statement; target proposition, unproved
[scope] Existence, fixedness and the maximal-ideal equality are stated jointly.
-/
def coneFixedPointMaximalIdealStatement (C : Cone n) : Prop :=
  RationalPolyhedral C → StronglyConvex C → coneDimension C = n →
    ∃! p : SemigroupPoint ℂ (latticePoints (dualCone C)),
      IsFixedSemigroupPoint (latticePoints (dualCone C)) p ∧
      RingHom.ker (pointEquiv p).toRingHom =
        nonzeroMonomialIdeal (latticePoints (dualCone C))

/-- [source] CLS2011
[locator] Definition 1.3.4 and Theorem 1.3.5, p.37.
[relation] specialization of the existing intrinsic algebraic criterion
[status] statement; target proposition, unproved
[scope] No extra saturation assumption is smuggled into the normality conclusion.
-/
def intrinsicNormalityStatement (S : AffineSemigroup n) : Prop :=
  intrinsicNormalityCriterionStatement ℂ S

/-- [source] CLS2011
[locator] Theorem 1.3.5, p.37.
[relation] complete geometric classification via actual coordinate-algebra isomorphisms
[status] statement; target proposition, unproved
[scope] V has the independent open-torus/action structure; the equivalence is not used as its definition.
-/
def geometricNormalityClassificationStatement (V : Set (Fin s → ℂ))
    (_T : AffineToricStructure V n) : Prop :=
  (IsNormalAffineVariety V ↔
    ∃ S : AffineSemigroup n, GeneratesLattice S.toAddSubmonoid ∧
      IsSaturated S.toAddSubmonoid ∧
      Nonempty (CoordinateRing V ≃ₐ[ℂ] S.Algebra ℂ)) ∧
  (IsNormalAffineVariety V ↔
    ∃ C : Cone n, RationalPolyhedral C ∧ StronglyConvex C ∧
      Nonempty (CoordinateRing V ≃ₐ[ℂ]
        AddMonoidAlgebra ℂ (latticePoints (dualCone C))))

/-- [source] CLS2011
[locator] Proposition 1.3.8, p.39.
[relation] reuse of actual normalization inclusion and fraction-field criterion
[status] statement; target proposition, unproved
[scope] Intrinsic saturation in ZS is used; normality alone would not characterize normalization.
-/
def normalizationCompleteStatement (S : AffineSemigroup n) : Prop :=
  intrinsicSaturationFiniteGenerationStatement S ∧
  intrinsicSaturationAlgebraNormalStatement ℂ S ∧
  normalizationFiniteModuleStatement ℂ S ∧
  normalizationInsideFractionRingStatement ℂ S ∧
  normalizationFractionRingsAgreeStatement ℂ S

/-- [source] CLS2011
[locator] Lemma 1.3.10, pp.39--40.
[relation] Hilbert-basis coordinate formulation of the actual Zariski tangent dimension
[status] statement; target proposition, unproved
[scope] The family lists each Hilbert generator exactly once. The origin is required to exist.
-/
def hilbertTangentDimensionStatement (C : Cone n) (A : Fin r → Lattice n) : Prop :=
  RationalPolyhedral C → StronglyConvex C → coneDimension C = n →
    Function.Injective A →
    Set.range A = Cones.hilbertBasis (latticePoints (dualCone C)) →
    (∃ p : monomialVariety A, p.val = 0 ∧ tangentDimension (monomialVariety A) p = r) ∧
    (∀ p : monomialVariety A, p.val = 0 → tangentDimension (monomialVariety A) p = r)

/-- [source] CLS2011
[locator] Paragraph following Lemma 1.3.10, p.40.
[relation] minimal affine embedding dimension consequence
[status] statement; target proposition, unproved
[scope] An arbitrary closed affine realization W with an affine isomorphism must have at least r coordinates.
-/
def hilbertMinimalEmbeddingStatement (C : Cone n) (A : Fin r → Lattice n) : Prop :=
  RationalPolyhedral C → StronglyConvex C → coneDimension C = n →
    Function.Injective A →
    Set.range A = Cones.hilbertBasis (latticePoints (dualCone C)) →
    ∀ (t : ℕ) (W : Set (Fin t → ℂ)), IsAffineVariety W →
      Nonempty (AffineIso (monomialVariety A) W) → r ≤ t

/-- [source] CLS2011
[locator] Theorem 1.3.12, pp.40--41.
[relation] smoothness criterion for any finite semigroup presentation
[status] statement; target proposition, unproved
[scope] Geometric smoothness is tangent/local-dimension smoothness from Background; the cone need not be full-dimensional.
-/
def smoothConeVarietyCriterionStatement (C : Cone n) (A : Fin s → Lattice n) : Prop :=
  RationalPolyhedral C → StronglyConvex C →
    generatedSemigroup A = latticePoints (dualCone C) →
    (IsSmoothVariety (monomialVariety A) ↔ SmoothLatticeCone C)

/-- [source] CLS2011
[locator] Theorem 1.3.12, pp.40--41, final assertion.
[relation] classification of all smooth affine toric varieties
[status] statement; target proposition, unproved
[scope] The right side supplies an actual affine isomorphism with a smooth-cone model.
-/
def allSmoothAffineToricVarietiesStatement (V : Set (Fin s → ℂ)) : Prop :=
  (IsAffineToricVariety V ∧ IsSmoothVariety V) ↔
    ∃ (n r : ℕ) (C : Cone n) (A : Fin r → Lattice n),
      RationalPolyhedral C ∧ StronglyConvex C ∧ SmoothLatticeCone C ∧
      generatedSemigroup A = latticePoints (dualCone C) ∧
      Nonempty (AffineIso V (monomialVariety A))

/-- [source] CLS2011
[locator] Definition 1.3.13, p.41.
[relation] literal contravariant semigroup-algebra criterion
[status] definition
[scope] This is an actual predicate on a specified algebra homomorphism.
-/
def IsToricAlgebraMap (S₁ : AffineSemigroup n) (S₂ : AffineSemigroup m)
    (φ : S₂.Algebra ℂ →ₐ[ℂ] S₁.Algebra ℂ) : Prop :=
  ∃ f : S₂ →+ S₁, φ = algebraMapOf f

/-- [source] CLS2011
[locator] Proposition 1.3.14, pp.41--42.
[relation] actual pullback of closed points along a coordinate-algebra map
[status] definition
[scope] pointEquiv is the proved monoid-algebra universal equivalence in Toric.Points.
-/
def algebraMapOnPoints {S₁ : AddSubmonoid (Lattice n)}
    {S₂ : AddSubmonoid (Lattice m)}
    (φ : AddMonoidAlgebra ℂ S₂ →ₐ[ℂ] AddMonoidAlgebra ℂ S₁)
    (p : SemigroupPoint ℂ S₁) : SemigroupPoint ℂ S₂ :=
  pointEquiv.symm ((pointEquiv p).comp φ)

/-- [source] CLS2011
[locator] Proposition 1.3.14(a), pp.41--42.
[relation] toric iff restriction to torus is an algebraic group homomorphism
[status] statement; target proposition, unproved
[scope] GeneratesLattice identifies the ambient coordinate torus with the intrinsic distinguished torus.
-/
def toricRestrictionCriterionStatement (S₁ : AffineSemigroup n)
    (S₂ : AffineSemigroup m) (φ : S₂.Algebra ℂ →ₐ[ℂ] S₁.Algebra ℂ) : Prop :=
  GeneratesLattice S₁.toAddSubmonoid → GeneratesLattice S₂.toAddSubmonoid →
    (IsToricAlgebraMap S₁ S₂ φ ↔
      ∃ g : Torus ℂ n →* Torus ℂ m, HasLaurentCoordinates g ∧
        ∀ z : Torus ℂ n,
          algebraMapOnPoints φ (restrictTorus S₁.toAddSubmonoid z) =
            restrictTorus S₂.toAddSubmonoid (g z))

/-- [source] CLS2011
[locator] Proposition 1.3.14(b), p.42.
[relation] equivariance with a specified restriction map
[status] statement; target proposition, unproved
[scope] The regularity and restriction compatibility of g are actual hypotheses, not an arbitrary equivariance label.
-/
def toricEquivarianceStatement (S₁ : AffineSemigroup n)
    (S₂ : AffineSemigroup m) (φ : S₂.Algebra ℂ →ₐ[ℂ] S₁.Algebra ℂ)
    (g : Torus ℂ n →* Torus ℂ m) : Prop :=
  GeneratesLattice S₁.toAddSubmonoid → GeneratesLattice S₂.toAddSubmonoid →
    IsToricAlgebraMap S₁ S₂ φ → HasLaurentCoordinates g →
    (∀ z, algebraMapOnPoints φ (restrictTorus S₁.toAddSubmonoid z) =
      restrictTorus S₂.toAddSubmonoid (g z)) →
    ∀ z p, algebraMapOnPoints φ (torusAction S₁.toAddSubmonoid z p) =
      torusAction S₂.toAddSubmonoid (g z) (algebraMapOnPoints φ p)

/-- [source] CLS2011
[locator] Paragraph preceding Proposition 1.3.15, p.42.
[relation] real scalar extension in fixed lattice coordinates
[status] definition
[scope] Defined by the images of the standard integer basis; no inverse is chosen.
-/
def realifiedLatticeMap (f : Lattice n →+ Lattice m) (x : RealSpace n) : RealSpace m :=
  fun j => ∑ i : Fin n, x i * (f (coordinateVector i) j : ℝ)

/-- [source] CLS2011
[locator] Paragraph preceding Proposition 1.3.15, p.42.
[relation] well-definedness identities for realification
[status] statement; target proposition, unproved
[scope] States linearity and compatibility with the original lattice embedding.
-/
def realifiedLatticeMapCompatibilityStatement (f : Lattice n →+ Lattice m) : Prop :=
  (∀ u : Lattice n, realifiedLatticeMap f (realize u) = realize (f u)) ∧
  (∀ x y, realifiedLatticeMap f (x + y) = realifiedLatticeMap f x + realifiedLatticeMap f y) ∧
  (∀ (c : ℝ) x, realifiedLatticeMap f (c • x) = c • realifiedLatticeMap f x)

/-- [source] CLS2011
[locator] Proposition 1.3.15, p.42; Exercise 1.3.9, p.47.
[relation] extension criterion with actual coordinate maps and their Laurent restriction
[status] statement; target proposition, unproved
[scope] The same cocharacter lattice map f supplies the contravariant transpose on character algebras.
-/
def coneMorphismExtensionStatement (C₁ : Cone n) (C₂ : Cone m)
    (f : Lattice n →+ Lattice m) : Prop :=
  RationalPolyhedral C₁ → StronglyConvex C₁ →
    RationalPolyhedral C₂ → StronglyConvex C₂ →
    ((∃ φ : AddMonoidAlgebra ℂ (latticePoints (dualCone C₂)) →ₐ[ℂ]
        AddMonoidAlgebra ℂ (latticePoints (dualCone C₁)),
      (algebraMapOf (latticePoints (dualCone C₁)).subtype).comp φ =
        (algebraMapOf (latticeTranspose f)).comp
          (algebraMapOf (latticePoints (dualCone C₂)).subtype)) ↔
      Set.MapsTo (realifiedLatticeMap f) (C₁ : Set (RealSpace n)) (C₂ : Set (RealSpace m)))

/-- [source] CLS2011
[locator] Proposition 1.3.15, p.42, extension uniqueness implicit in dense torus.
[relation] well-definedness/uniqueness obligation
[status] statement; target proposition, unproved
[scope] A specified Laurent restriction determines at most one extension.
-/
def coneMorphismExtensionUniqueStatement (C₁ : Cone n) (C₂ : Cone m)
    (f : Lattice n →+ Lattice m) : Prop :=
  ∀ φ ψ : AddMonoidAlgebra ℂ (latticePoints (dualCone C₂)) →ₐ[ℂ]
      AddMonoidAlgebra ℂ (latticePoints (dualCone C₁)),
    (algebraMapOf (latticePoints (dualCone C₁)).subtype).comp φ =
      (algebraMapOf (latticeTranspose f)).comp
        (algebraMapOf (latticePoints (dualCone C₂)).subtype) →
    (algebraMapOf (latticePoints (dualCone C₁)).subtype).comp ψ =
      (algebraMapOf (latticeTranspose f)).comp
        (algebraMapOf (latticePoints (dualCone C₂)).subtype) → φ = ψ

/-- [source] CLS2011
[locator] Proposition 1.3.16 proof, p.43.
[relation] semigroup denominator description
[status] statement; target proposition, unproved
[scope] The source writes S_sigma+Z(-m); since m∈S_sigma this equals allowing nonnegative multiples of -m.
-/
def faceSemigroupDenominatorStatement (C F : Cone n) (a : Lattice n) : Prop :=
  RationalPolyhedral C → StronglyConvex C → a ∈ latticePoints (dualCone C) →
    F = exposedFace C (realPairing (realize a)) →
      ∀ b : Lattice n, b ∈ latticePoints (dualCone F) ↔
        ∃ k : ℕ, b + k • a ∈ latticePoints (dualCone C)

/-- [source] CLS2011
[locator] Proposition 1.3.16, p.43.
[relation] localization at the specified monomial
[status] statement; target proposition, unproved
[scope] Both the ring map and localization generator are prescribed. No arbitrary algebra structure is supplied.
-/
def faceAlgebraLocalizationStatement (C F : Cone n)
    (a : latticePoints (dualCone C)) : Prop :=
  RationalPolyhedral C → StronglyConvex C →
    F = exposedFace C (realPairing (realize (a : Lattice n))) →
    ∃ j : latticePoints (dualCone C) →+ latticePoints (dualCone F),
      (∀ b, (j b : Lattice n) = (b : Lattice n)) ∧
      letI : Algebra (AddMonoidAlgebra ℂ (latticePoints (dualCone C)))
          (AddMonoidAlgebra ℂ (latticePoints (dualCone F))) :=
        (algebraMapOf (k := ℂ) j).toRingHom.toAlgebra
      IsLocalization.Away (chi (k := ℂ) a)
        (AddMonoidAlgebra ℂ (latticePoints (dualCone F)))

/-- [source] CLS2011
[locator] Equation (1.3.4), p.43.
[relation] closed-point version of the principal-open embedding
[status] statement; target proposition, unproved
[scope] Each point where chi^a does not vanish has a unique lift; no unspecified isomorphism replaces the inclusion.
-/
def faceOpenPointEmbeddingStatement (C F : Cone n)
    (a : latticePoints (dualCone C)) : Prop :=
  RationalPolyhedral C → StronglyConvex C →
    F = exposedFace C (realPairing (realize (a : Lattice n))) →
    ∃ j : latticePoints (dualCone C) →+ latticePoints (dualCone F),
      (∀ b, (j b : Lattice n) = (b : Lattice n)) ∧
      (∀ p : SemigroupPoint ℂ (latticePoints (dualCone C)),
        p (Multiplicative.ofAdd a) ≠ 0 ↔
          ∃! q : SemigroupPoint ℂ (latticePoints (dualCone F)), mapPoint j q = p)

/-- [source] CLS2011
[locator] Proposition 1.3.18(a), pp.44--45.
[relation] actual annihilator subgroup of the ambient torus
[status] definition
[scope] H is the smaller character lattice inside M-prime. The torus annihilator is the kernel group.
-/
def annihilatorTorus (H : AddSubgroup (Lattice n)) : Subgroup (Torus ℂ n) where
  carrier := {z | ∀ a ∈ H, character a z = 1}
  one_mem' := by intro a ha; exact (character a).map_one
  mul_mem' := by
    intro z w hz hw a ha
    rw [map_mul, hz a ha, hw a ha, one_mul]
  inv_mem' := by
    intro z hz a ha
    rw [map_inv, hz a ha, inv_one]

/-- [source] CLS2011
[locator] Proposition 1.3.18(a), pp.44--45.
[relation] finite character-quotient duality
[status] statement; target proposition, unproved
[scope] The isomorphism identifies the actual annihilator torus with characters of M-prime/H.
-/
def annihilatorCharacterQuotientStatement (H : AddSubgroup (Lattice n)) : Prop :=
  Finite ((Lattice n) ⧸ H) →
    Finite (annihilatorTorus H) ∧
    ∃ e : annihilatorTorus H ≃*
        (Multiplicative ((Lattice n) ⧸ H) →* ℂˣ),
      ∀ z a, e z (Multiplicative.ofAdd (QuotientAddGroup.mk a)) = character a z.val

/-- [source] CLS2011
[locator] Proposition 1.3.18(a), pp.44--45.
[relation] same-rank lattice inclusion formulation
[status] statement; target proposition, unproved
[scope] The quotient cocharacter lattice is identified with the actual kernel torus. The following pairing target specifies the natural identification.
-/
def finiteLatticeKernelStatement (f : Lattice n →+ Lattice n) : Prop :=
  Function.Injective f → Finite ((Lattice n) ⧸ f.range) →
    Nonempty (Multiplicative ((Lattice n) ⧸ f.range) ≃*
      (torusMap (k := ℂ) (latticeTranspose f)).ker)

/-- [source] CLS2011
[locator] Proposition 1.3.18 proof and Exercise 1.3.10, pp.45,47.
[relation] natural exponential-pairing specification
[status] statement; target proposition, unproved
[scope] The vector v is the unique real preimage of a representative u under f; the formula is independent of all representatives.
-/
def finiteLatticeNaturalPairingStatement (f : Lattice n →+ Lattice n) : Prop :=
  Function.Injective f → Finite ((Lattice n) ⧸ f.range) →
    ∃ e : Multiplicative ((Lattice n) ⧸ f.range) ≃*
        (Multiplicative ((Lattice n) ⧸ (latticeTranspose f).range) →* ℂˣ),
      ∀ (u a : Lattice n) (v : RealSpace n),
        realifiedLatticeMap f v = realize u →
        (e (Multiplicative.ofAdd (QuotientAddGroup.mk u))
          (Multiplicative.ofAdd (QuotientAddGroup.mk a)) : ℂ) =
          Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
            ((∑ i : Fin n, (a i : ℝ) * v i : ℝ) : ℂ))

/-- [source] CLS2011
[locator] Proposition 1.3.18(b), p.45.
[relation] actual inclusion of the smaller-lattice semigroup
[status] definition
[scope] The intersection is represented inside the larger lattice; no lattice basis is chosen.
-/
def characterSublatticeInclusion (S : AddSubmonoid (Lattice n))
    (H : AddSubgroup (Lattice n)) :
    ↥(S ⊓ H.toAddSubmonoid : AddSubmonoid (Lattice n)) →+ S where
  toFun a := ⟨a.val, a.property.1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- [source] CLS2011
[locator] Proposition 1.3.18(b), p.45, inverse action on monomials.
[relation] explicit coefficientwise invariant predicate
[status] definition
[scope] Inverse weight is used because the action on functions is inverse pullback.
-/
def IsSublatticeInvariant (S : AddSubmonoid (Lattice n))
    (H : AddSubgroup (Lattice n)) (p : AddMonoidAlgebra ℂ S) : Prop :=
  ∀ (z : annihilatorTorus H) (a : S),
    ((character (a : Lattice n) z.val : ℂˣ) : ℂ)⁻¹ * p.coeff a = p.coeff a

/-- [source] CLS2011
[locator] Proposition 1.3.18(b), p.45.
[relation] invariant-ring equality as equality with the image of a prescribed algebra map
[status] statement; target proposition, unproved
[scope] This is an actual elementwise ring equality; finite index identifies the group as finite.
-/
def finiteLatticeInvariantRingStatement (S : AddSubmonoid (Lattice n))
    (H : AddSubgroup (Lattice n)) : Prop :=
  Finite ((Lattice n) ⧸ H) →
    ∀ p : AddMonoidAlgebra ℂ S, IsSublatticeInvariant S H p ↔
      ∃ q : AddMonoidAlgebra ℂ ↥(S ⊓ H.toAddSubmonoid : AddSubmonoid (Lattice n)),
        algebraMapOf (characterSublatticeInclusion S H) q = p

/-- [source] CLS2011
[locator] Proposition 1.3.18(c), pp.45--46.
[relation] surjective closed-point quotient with fibers equal to finite group orbits
[status] statement; target proposition, unproved
[scope] An affine semigroup is required; this records the canonical quotient map, not an unrelated bijection.
-/
def finiteLatticeOrbitQuotientStatement (S : AffineSemigroup n)
    (H : AddSubgroup (Lattice n)) : Prop :=
  Finite ((Lattice n) ⧸ H) →
    Function.Surjective
      (mapPoint (k := ℂ) (characterSublatticeInclusion S.toAddSubmonoid H)) ∧
    (∀ p q : SemigroupPoint ℂ S,
      mapPoint (k := ℂ) (characterSublatticeInclusion S.toAddSubmonoid H) p =
        mapPoint (k := ℂ) (characterSublatticeInclusion S.toAddSubmonoid H) q ↔
        ∃ z : annihilatorTorus H, torusAction (k := ℂ) S.toAddSubmonoid z.val p = q)

/-- [source] CLS2011
[locator] Proposition 1.A.1, p.48.
[relation] literal theorem statement
[status] statement; target proposition, unproved
[scope] The false intermediate field equality in the printed proof is not introduced as a hypothesis or axiom.
-/
def tensorCoordinateRingsStatement (R S : Type*)
    [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S] : Prop :=
  Algebra.FiniteType ℂ R → Algebra.FiniteType ℂ S →
    IsReduced R → IsReduced S →
      Algebra.FiniteType ℂ (R ⊗[ℂ] S) ∧ IsReduced (R ⊗[ℂ] S)

/-- [source] CLS2011
[locator] Proposition 1.3.8, p.39, sigma = Cone(S)^vee.
[relation] the actual normalization cone, with explicit intrinsic-lattice convention.
[status] statement; target proposition, unproved.
[scope] GeneratesLattice identifies the chosen ambient lattice with ZS. The
intrinsic normalization target above remains available without that hypothesis.
-/
def normalizationConeSpecificationStatement (S : AffineSemigroup n) : Prop :=
  GeneratesLattice S.toAddSubmonoid →
    RationalPolyhedral (dualCone (semigroupCone S)) ∧
    StronglyConvex (dualCone (semigroupCone S)) ∧
    intrinsicSaturation S = latticePoints (semigroupCone S) ∧
    normalizationCompleteStatement S

/-- [source] CLS2011
[locator] Proposition 1.3.18(a) and its proof, pp.44--45; Exercise 1.3.10, p.47.
[relation] existence and uniqueness needed by the natural exponential pairing.
[status] statement; target proposition, unproved.
[scope] A finite-index injective endomorphism of coordinate lattices becomes
an invertible real map. The pairing formula is therefore not conditional on a
possibly nonexistent real preimage.
-/
def finiteIndexRealificationPreimageStatement (f : Lattice n →+ Lattice n) : Prop :=
  Function.Injective f → Finite ((Lattice n) ⧸ f.range) →
    ∀ u : Lattice n, ∃! v : RealSpace n, realifiedLatticeMap f v = realize u

/-- [source] CLS2011
[locator] Proof of Theorem 1.3.12, p.41, saturated span sublattice.
[relation] actual inverse image of the real span under lattice realization
[status] definition
[scope] This is N intersect Span_R(C), without choosing generators or a basis.
-/
def saturatedSpanLattice (C : Cone n) : AddSubgroup (Lattice n) :=
  (coneSpan C).toAddSubgroup.comap realize

/-- [source] CLS2011
[locator] Proof of Theorem 1.3.12, p.41, and Exercise 1.3.5(a), p.47.
[relation] saturation, rank, direct-sum complement, and generator-independence
[status] statement; target proposition, unproved
[scope] The complement has the stated rank. For every finite integral generating
configuration, the same subgroup is exactly the saturation of its generated lattice.
-/
def saturatedSpanLatticeStatement (C : Cone n) : Prop :=
  RationalPolyhedral C →
    (∀ (a : Lattice n) (k : ℕ), 0 < k →
      k • a ∈ saturatedSpanLattice C → a ∈ saturatedSpanLattice C) ∧
    Module.finrank ℤ (saturatedSpanLattice C) = coneDimension C ∧
    (∃ K : AddSubgroup (Lattice n),
      saturatedSpanLattice C ⊔ K = ⊤ ∧ saturatedSpanLattice C ⊓ K = ⊥ ∧
      Module.finrank ℤ K = n - coneDimension C) ∧
    ∀ (s : ℕ) (A : Fin s → Lattice n), coneOf A = C →
      ∀ a : Lattice n, a ∈ saturatedSpanLattice C ↔
        ∃ k : ℕ, 0 < k ∧ k • a ∈ AddSubgroup.closure (Set.range A)

/-- [source] CLS2011
[locator] Proof of Theorem 1.3.12, p.41, N=N1 direct-sum N2.
[relation] first inclusion determined by an actual lattice direct-sum equivalence
[status] definition
[scope] No arbitrary map replaces the specified first factor inclusion.
-/
def splitFirstLatticeMap (e : (Lattice r × Lattice m) ≃+ Lattice n) :
    Lattice r →+ Lattice n where
  toFun a := e (a, 0)
  map_zero' := by simpa using e.map_zero
  map_add' a b := by simpa using e.map_add (a, 0) (b, 0)

/-- [source] CLS2011
[locator] Proof of Theorem 1.3.12, p.41, N=N1 direct-sum N2.
[relation] second inclusion determined by the same lattice direct-sum equivalence
[status] definition
[scope] The two inclusions share one equivalence, fixing the dual restriction maps.
-/
def splitSecondLatticeMap (e : (Lattice r × Lattice m) ≃+ Lattice n) :
    Lattice m →+ Lattice n where
  toFun b := e (0, b)
  map_zero' := by simpa using e.map_zero
  map_add' a b := by simpa using e.map_add (0, a) (0, b)

/-- [source] CLS2011
[locator] Equation (1.3.2) and its semigroup/algebra constructions, p.41.
[relation] specified saturated-span reduction and compatible semigroup/tensor decomposition
[status] statement; target proposition, unproved
[scope] The smaller cone is the actual real preimage under the first lattice
inclusion. Its semigroup equivalence is pinned to both dual restriction maps,
and the algebra equivalence sends each monomial to the prescribed pure tensor.
This is the coordinate-algebra form of U(C,N)=U(C,N1) times T(N2); it includes
zero-dimensional and full-dimensional cones without a hidden r>0 assumption.
-/
def coneTorusFactorDecompositionStatement (C : Cone n) : Prop :=
  RationalPolyhedral C → StronglyConvex C →
    let r := coneDimension C
    ∃ (e : (Lattice r × Lattice (n - r)) ≃+ Lattice n) (D : Cone r),
      Set.range (splitFirstLatticeMap e) = (saturatedSpanLattice C : Set (Lattice n)) ∧
      RationalPolyhedral D ∧ StronglyConvex D ∧ coneDimension D = r ∧
      (∀ x : RealSpace r, x ∈ D ↔ realifiedLatticeMap (splitFirstLatticeMap e) x ∈ C) ∧
      ∃ q : latticePoints (dualCone C) ≃+
          (latticePoints (dualCone D) × Lattice (n - r)),
        (∀ a : latticePoints (dualCone C),
          ((q a).1 : Lattice r) = latticeTranspose (splitFirstLatticeMap e) a.val ∧
          (q a).2 = latticeTranspose (splitSecondLatticeMap e) a.val) ∧
        ∃ γ : AddMonoidAlgebra ℂ (latticePoints (dualCone C)) ≃ₐ[ℂ]
            (AddMonoidAlgebra ℂ (latticePoints (dualCone D)) ⊗[ℂ]
              AddMonoidAlgebra ℂ (Lattice (n - r))),
          ∀ a : latticePoints (dualCone C),
            γ (chi a) = chi (q a).1 ⊗ₜ[ℂ] chi (q a).2

/-- [source] CLS2011
[locator] Paragraph preceding Proposition 1.3.16, p.43; rational facet normals, p.30.
[relation] integral supporting functional for every face of a rational cone
[status] statement; target proposition, unproved
[scope] Includes the whole cone with the zero functional and does not silently
assume strong convexity or full dimension. This supplies the lattice normal
needed by the later localization construction instead of assuming one exists.
-/
def rationalFaceLatticeFunctionalStatement (C F : Cone n) : Prop :=
  RationalPolyhedral C → Cones.IsFace F C →
    ∃ a : Lattice n, a ∈ latticePoints (dualCone C) ∧
      F = exposedFace C (realPairing (realize a))

/-- [source] CLS2011
[locator] Primitive facet-normal paragraph following Definition 1.2.16, p.30.
[relation] existence and uniqueness of the primitive inward lattice normal
[status] statement; target proposition, unproved
[scope] Full ambient dimension is essential for uniqueness; no nonzero
functional is incorrectly required for an improper face.
-/
def primitiveFacetNormalStatement (C F : Cone n) : Prop :=
  RationalPolyhedral C → coneDimension C = n → Cones.IsFacet F C →
    ∃! a : Lattice n, PrimitiveLatticeVector a ∧
      a ∈ latticePoints (dualCone C) ∧ F = exposedFace C (realPairing (realize a))

end Toric.CLS.Chapter01.Normality
