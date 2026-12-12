module
public import Toric.CLS.Chapter01.Normality
public import Toric.CLS.Chapter01.ToriSemigroupsExercises
public import Mathlib.RingTheory.Ideal.Cotangent

/-!
# CLS Section 1.3: examples and all fourteen exercise units

The numbered declarations below are proposition definitions, not proofs.
The examples retain the concrete exponent lists, specified parametrizations,
normalization projection and finite quotient groups. No result is replaced by
an unspecified proposition parameter. Exercise 1.3.7 specifies the actual map
on cotangent quotients, and the product exercise specifies the image of every
monomial under the tensor-product algebra isomorphism.
-/

@[expose] public noncomputable section
open scoped TensorProduct
open Toric.ConeFaceStatements Toric.NormalityStatements Toric.LatticeTorusStatements
open Toric.CLS.Chapter01.Normality

namespace Toric.CLS.Chapter01.Section13

variable {n m r s : ℕ}

/-- [source] CLS2011
[locator] Example 1.3.6, p.38.
[relation] normality of the displayed quadric model
[status] statement; target proposition, unproved
[scope] The existing section 1.1 zero-locus presentation identifies this model with xy=zw.
-/
def example1_3_6Statement : Prop :=
  IsNormalAffineVariety (monomialVariety Section11.quadricConfiguration)

/-- [source] CLS2011
[locator] Example 1.3.7, pp.38--39.
[relation] normality and the correct intrinsic character lattice
[status] statement; target proposition, unproved
[scope] For d>1 the ambient Z² saturation fails while intrinsic saturation still holds.
-/
def example1_3_7Statement (d : ℕ) : Prop :=
  0 < d →
    IsNormalAffineVariety (Section11.rationalNormalCone d) ∧
    intrinsicSaturation (affineSemigroupOf (Section11.degreeConfiguration d)) =
      generatedSemigroup (Section11.degreeConfiguration d) ∧
    (1 < d → ¬ IsSaturated (generatedSemigroup (Section11.degreeConfiguration d)))

/-- [source] CLS2011
[locator] Example 1.3.9, p.39.
[relation] actual omitted-middle-monomial configuration
[status] definition
[scope] This is the same configuration as Exercise 1.1.7.
-/
def omittedQuarticConfiguration : Fin 4 → Lattice 2 :=
  ![![4,0], ![3,1], ![1,3], ![0,4]]

/-- [source] CLS2011
[locator] Example 1.3.9, p.39.
[relation] specified normalization projection
[status] definition
[scope] Deletes only the middle coordinate corresponding to s²t².
-/
def omitMiddleCoordinate (x : Fin 5 → ℂ) : Fin 4 → ℂ :=
  ![x 0, x 1, x 3, x 4]

/-- [source] CLS2011
[locator] Example 1.3.9, p.39.
[relation] nonnormality, actual normalization algebra and projection compatibility
[status] statement; target proposition, unproved
[scope] The canonical integral-closure inclusion is matched to the specified geometric map.
-/
def example1_3_9Statement : Prop :=
  let V := monomialVariety omittedQuarticConfiguration
  let W := Section11.rationalNormalCone 4
  ¬ IsNormalAffineVariety V ∧
    ∃ f : W → V,
      (∀ p, (f p).val = omitMiddleCoordinate p.val) ∧
      PolynomialMapOn W V f ∧ IsNormalAffineVariety W ∧
      ∃ e : CoordinateRing W ≃ₐ[ℂ] normalizationCoordinateAlgebra V,
        ∀ p : W, ∀ g : CoordinateRing V,
          coordinateEvaluation W p (e.symm
            (algebraMap (CoordinateRing V) (normalizationCoordinateAlgebra V) g)) =
            coordinateEvaluation V (f p) g

/-- [source] CLS2011
[locator] Example 1.3.11, p.40.
[relation] tangent dimension and minimal affine embedding
[status] statement; target proposition, unproved
[scope] d>0; the actual origin exists, rather than a vacuous universally quantified point.
-/
def example1_3_11Statement (d : ℕ) : Prop :=
  0 < d →
    (∃ p : Section11.rationalNormalCone d,
      p.val = 0 ∧ tangentDimension (Section11.rationalNormalCone d) p = d + 1) ∧
    (∀ (r : ℕ) (W : Set (Fin r → ℂ)), IsAffineVariety W →
      Nonempty (AffineIso (Section11.rationalNormalCone d) W) → d + 1 ≤ r)

/-- [source] CLS2011
[locator] Examples 1.3.17 and 1.3.19, pp.43--46.
[relation] the literal even-total-degree character sublattice
[status] definition
[scope] Represented as an additive subgroup of the original Z².
-/
def evenDegreeLattice : AddSubgroup (Lattice 2) where
  carrier := {a | (2 : ℤ) ∣ a 0 + a 1}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change (2 : ℤ) ∣ (a 0 + b 0) + (a 1 + b 1)
    convert dvd_add ha hb using 1 <;> ring
  neg_mem' := by
    intro a ha
    change (2 : ℤ) ∣ -a 0 + -a 1
    simpa only [← neg_add] using dvd_neg.mpr ha

/-- [source] CLS2011
[locator] Example 1.3.17, pp.43--44.
[relation] the first-quadrant semigroup in the larger character lattice
[status] definition
[scope] The distinction between cone and lattice is retained.
-/
def quadrantSemigroup : AddSubmonoid (Lattice 2) :=
  latticePoints (coneOf (fun i : Fin 2 => coordinateVector i))

/-- [source] CLS2011
[locator] Example 1.3.17, pp.43--44.
[relation] dual half-integral lattice with the printed parity constraint
[status] definition
[scope] A concrete subset of R²; its equality with the dual lattice is a separate target.
-/
def halfIntegralParityLattice : Set (RealSpace 2) :=
  {u | ∃ a b : ℤ, (2 : ℤ) ∣ a + b ∧
    u = ![(a : ℝ) / 2, (b : ℝ) / 2]}

/-- [source] CLS2011
[locator] Example 1.3.17, pp.43--44.
[relation] dual-lattice and semigroup identities for the displayed example
[status] statement; target proposition, unproved
[scope] The smaller character semigroup corresponds to the rational normal cone of degree2.
-/
def example1_3_17Statement : Prop :=
  Finite ((Lattice 2) ⧸ evenDegreeLattice) ∧
    (∀ u : RealSpace 2, u ∈ halfIntegralParityLattice ↔
      ∀ a : Lattice 2, a ∈ evenDegreeLattice →
        ∃ k : ℤ, (a 0 : ℝ) * u 0 + (a 1 : ℝ) * u 1 = k) ∧
    generatedSemigroup (Section11.degreeConfiguration 2) =
      quadrantSemigroup ⊓ evenDegreeLattice.toAddSubmonoid

/-- [source] CLS2011
[locator] Example 1.3.19, p.46.
[relation] the explicit degree2 quotient map and orbit separation
[status] statement; target proposition, unproved
[scope] The sign group is written as the two alternatives for the vector; characteristic zero is fixed.
-/
def example1_3_19OrbitStatement : Prop :=
  Set.range (Section11.degreeParametrization 2) = Section11.rationalNormalCone 2 ∧
    (∀ x y : Fin 2 → ℂ,
      Section11.degreeParametrization 2 x = Section11.degreeParametrization 2 y ↔
        y = x ∨ y = -x)

/-- [source] CLS2011
[locator] Example 1.3.19, p.46.
[relation] the actual invariant generators s²,st,t²
[status] statement; target proposition, unproved
[scope] Polynomial invariance under sign change is identified with the image of the displayed substitution.
-/
def example1_3_19InvariantStatement : Prop :=
  let F : Fin 3 → MvPolynomial (Fin 2) ℂ :=
    ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2]
  ∀ p : MvPolynomial (Fin 2) ℂ,
    (∀ z : Fin 2 → ℂ, MvPolynomial.aeval (-z) p = MvPolynomial.aeval z p) ↔
      ∃ q : MvPolynomial (Fin 3) ℂ, MvPolynomial.aeval F q = p

/-- [source] CLS2011
[locator] Example 1.3.20, p.46.
[relation] finite abelian quotient with the actual ray-generated lattice quotient
[status] statement; target proposition, unproved
[scope] A chosen list of independent primitive rays is required; this is the full-dimensional example.
-/
def example1_3_20Statement (C : Cone n) (A : Fin n → Lattice n)
    (B : Fin s → Lattice n) : Prop :=
  C = coneOf A → (∀ i, PrimitiveLatticeVector (A i)) →
    LinearIndependent ℝ (fun i => realize (A i)) →
    generatedSemigroup B = latticePoints (dualCone C) →
    let G := Multiplicative ((Lattice n) ⧸ AddSubgroup.closure (Set.range A))
    Finite G ∧
      ∃ μ : G →* Torus ℂ n, Function.Injective μ ∧
      ∃ q : ↥(Set.univ : Set (Fin n → ℂ)) → ↥(monomialVariety B),
        PolynomialMapOn Set.univ (monomialVariety B) q ∧
        Function.Surjective q ∧
        ∀ x y : ↥(Set.univ : Set (Fin n → ℂ)), q x = q y ↔
          ∃ g : G, ∀ i, y.val i = (μ g i : ℂ) * x.val i

/-- [source] CLS2011
[locator] Exercise 1.3.1(a), p.47.
[relation] evaluation identity before passage to the coordinate-ring quotient
[status] statement; target proposition, unproved
[scope] The presentation is the existing map sending each variable to the specified monomial.
-/
def exercise1_3_1aEvaluationStatement (A : Fin s → Lattice n)
    (p : SemigroupPoint ℂ (generatedSemigroup A)) : Prop :=
  ∀ f : MvPolynomial (Fin s) ℂ,
    MvPolynomial.aeval (semigroupPointCoordinates A p) f =
      pointEquiv p (presentation A f)

/-- [source] CLS2011
[locator] Exercise 1.3.1(a), p.47.
[relation] the maximal-ideal identification under the actual presentation equivalence
[status] statement; target proposition, unproved
[scope] The supplied x is the point constructed from p and e is the existing canonical algebra isomorphism.
-/
def exercise1_3_1aKernelStatement (A : Fin s → Lattice n)
    (p : SemigroupPoint ℂ (generatedSemigroup A)) : Prop :=
  ∀ x : monomialVariety A, x.val = semigroupPointCoordinates A p →
    RingHom.ker (coordinateEvaluation (monomialVariety A) x).toRingHom =
      Ideal.comap (coordinateRingEquivSemigroup A).toRingHom
        (RingHom.ker (pointEquiv p).toRingHom)

/-- [source] CLS2011
[locator] Exercise 1.3.1(b), p.47.
[relation] compatibility of intrinsic and embedding torus actions
[status] statement; target proposition, unproved
[scope] No independent action is supplied as a parameter.
-/
def exercise1_3_1bStatement (A : Fin s → Lattice n) : Prop :=
  ∀ (z : Torus ℂ n) (p : SemigroupPoint ℂ (generatedSemigroup A)) (j : Fin s),
    semigroupPointCoordinates A (torusAction (generatedSemigroup A) z p) j =
      (character (A j) z : ℂ) * semigroupPointCoordinates A p j

/-- [source] CLS2011
[locator] Exercise 1.3.2, p.47.
[relation] the actual coordinate coaction and its evaluation at all closed points
[status] statement; target proposition, unproved
[scope] The underlying constructions are already proved in Toric.Action; this keeps the exercise traceable.
-/
def exercise1_3_2Statement (S : AffineSemigroup n) : Prop :=
  (∀ a : S, weightCoaction (k := ℂ) S.toAddSubmonoid.subtype (chi a) =
    chi (a : Lattice n) ⊗ₜ[ℂ] chi a) ∧
  (∀ (z : Torus ℂ n) (p : SemigroupPoint ℂ S),
    (Algebra.TensorProduct.lift (evaluateLaurent z) (pointEquiv p)
      (fun _ _ => Commute.all _ _)).comp
        (weightCoaction S.toAddSubmonoid.subtype) =
      pointEquiv (torusAction S.toAddSubmonoid z p))

/-- [source] CLS2011
[locator] Exercise 1.3.3, p.47.
[relation] exact reuse of the corollary targets
[status] statement; target proposition, unproved
[scope] Includes fixed point existence/uniqueness and the specified maximal ideal.
-/
def exercise1_3_3Statement (C : Cone n) : Prop :=
  coneFixedPointCriterionStatement C ∧ coneFixedPointMaximalIdealStatement C

/-- [source] CLS2011
[locator] Exercise 1.3.4(a), p.47.
[relation] ambient saturation versus all lattice points of the generated cone
[status] statement; target proposition, unproved
[scope] Here the ambient lattice M is intentionally fixed as in the exercise, unlike the intrinsic normality criterion.
-/
def exercise1_3_4aStatement (A : Fin s → Lattice n) : Prop :=
  IsSaturated (generatedSemigroup A) ↔
    generatedSemigroup A = latticePoints (coneOf A)

/-- [source] CLS2011
[locator] Exercise 1.3.4(b), p.47.
[relation] saturated semigroup gives the specified strongly convex dual cone
[status] statement; target proposition, unproved
[scope] The generation hypothesis makes M the intrinsic character lattice required by Theorem1.3.5.
-/
def exercise1_3_4bStatement (S : AffineSemigroup n) : Prop :=
  GeneratesLattice S.toAddSubmonoid → IsSaturated S.toAddSubmonoid →
    RationalPolyhedral (dualCone (semigroupCone S)) ∧
    StronglyConvex (dualCone (semigroupCone S)) ∧
    S.toAddSubmonoid = latticePoints (dualCone (dualCone (semigroupCone S)))

/-- [source] CLS2011
[locator] Exercise 1.3.5(a), p.47.
[relation] actual internal direct-sum complement for a saturated sublattice
[status] statement; target proposition, unproved
[scope] Torsion-freeness is spelled out on the actual quotient group.
-/
def exercise1_3_5aStatement (H : AddSubgroup (Lattice n)) : Prop :=
  (∀ (a : (Lattice n) ⧸ H) (d : ℕ), 0 < d → d • a = 0 → a = 0) →
    ∃ K : AddSubgroup (Lattice n), H ⊔ K = ⊤ ∧ H ⊓ K = ⊥

/-- [source] CLS2011
[locator] Exercise 1.3.5(b), p.47.
[relation] extension of a primitive vector to an integral basis
[status] statement; target proposition, unproved
[scope] The index is existential; it may be renamed to the first basis vector when n>0.
-/
def exercise1_3_5bStatement (u : Lattice n) : Prop :=
  PrimitiveLatticeVector u →
    ∃ b : Module.Basis (Fin n) ℤ (Lattice n), ∃ i : Fin n, b i = u

/-- [source] CLS2011
[locator] Exercise 1.3.6, p.47.
[relation] reuse of the precise normalization construction
[status] statement; target proposition, unproved
[scope] The ring-normalization statement is intrinsic; the cone specification explicitly assumes M=ZS.
-/
def exercise1_3_6Statement (S : AffineSemigroup n) : Prop :=
  normalizationCompleteStatement S ∧ normalizationConeSpecificationStatement S

/-- [source] CLS2011
[locator] Exercise 1.3.7, p.47.
[relation] bijectivity of the actual map on cotangent quotients induced by localization
[status] statement; target proposition, unproved
[scope] The membership compatibility is supplied as an existential proof and the map itself is fixed by Ideal.mapCotangent.
-/
def exercise1_3_7Statement (V : Set (Fin s → ℂ)) (p : V) : Prop :=
  IsIrreducibleAffineVariety V →
    ∃ h : evaluationIdeal V p ≤
        Ideal.comap (algebraMap (CoordinateRing V) (localRingAt V p))
          (localMaximalIdeal V p),
      Function.Bijective
        (Ideal.mapCotangent (evaluationIdeal V p) (localMaximalIdeal V p)
          (IsScalarTower.toAlgHom ℂ (CoordinateRing V) (localRingAt V p)) h)

/-- [source] CLS2011
[locator] Exercise 1.3.8 and equation (1.3.3), pp.41,47.
[relation] smoothness descends from a product with affine space
[status] statement; target proposition, unproved
[scope] The first coordinate projection is the actual polynomial projection from Background.
-/
def exercise1_3_8Statement (V : Set (Fin s → ℂ)) (r : ℕ) : Prop :=
  IsAffineVariety V →
    ∀ p : affineProduct V (Set.univ : Set (Fin r → ℂ)),
      IsSmoothAt (affineProduct V Set.univ) p →
        IsSmoothAt V (affineProductFst V Set.univ p)

/-- [source] CLS2011
[locator] Exercise 1.3.9, p.47.
[relation] exact extension criterion plus uniqueness
[status] statement; target proposition, unproved
[scope] The prescribed lattice map controls the restriction; no arbitrary torus map is substituted.
-/
def exercise1_3_9Statement (C₁ : Cone n) (C₂ : Cone m)
    (f : Lattice n →+ Lattice m) : Prop :=
  coneMorphismExtensionStatement C₁ C₂ f ∧
    coneMorphismExtensionUniqueStatement C₁ C₂ f

/-- [source] CLS2011
[locator] Exercise 1.3.10, p.47.
[relation] the natural perfect quotient pairing and actual kernel identification
[status] statement; target proposition, unproved
[scope] Includes unique real preimages, so the exponential-pairing specification is nonvacuous.
-/
def exercise1_3_10Statement (f : Lattice n →+ Lattice n) : Prop :=
  finiteIndexRealificationPreimageStatement f ∧
    finiteLatticeNaturalPairingStatement f ∧ finiteLatticeKernelStatement f

/-- [source] CLS2011
[locator] Exercise 1.3.11, p.47.
[relation] the exact roots-of-unity quotient fibers
[status] statement; target proposition, unproved
[scope] d>0; the prescribed polynomial map includes points on coordinate axes.
-/
def exercise1_3_11OrbitStatement (d : ℕ) : Prop :=
  0 < d →
    Set.range (Section11.degreeParametrization d) = Section11.rationalNormalCone d ∧
    ∀ x y : Fin 2 → ℂ,
      Section11.degreeParametrization d x = Section11.degreeParametrization d y ↔
        ∃ z : ℂˣ, z ^ d = 1 ∧ ∀ i, y i = (z : ℂ) * x i

/-- [source] CLS2011
[locator] Exercise 1.3.11, p.47, adaptation of Example1.3.19.
[relation] explicit invariant-ring generators for the scalar roots-of-unity action
[status] statement; target proposition, unproved
[scope] Invariance is equality of the actual polynomial functions under inverse scalar substitution.
-/
def exercise1_3_11InvariantStatement (d : ℕ) : Prop :=
  0 < d →
    ∀ p : MvPolynomial (Fin 2) ℂ,
      ((∀ z : ℂˣ, z ^ d = 1 → ∀ x : Fin 2 → ℂ,
        MvPolynomial.aeval (fun i => ((z⁻¹ : ℂˣ) : ℂ) * x i) p =
          MvPolynomial.aeval x p) ↔
        ∃ q : MvPolynomial (Fin (d + 1)) ℂ,
          MvPolynomial.aeval
            (fun i : Fin (d + 1) =>
              (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ (d - i.val) *
                MvPolynomial.X 1 ^ i.val) q = p)

/-- [source] CLS2011
[locator] Exercise 1.3.12, p.47.
[relation] normalization map is induced by the specified semigroup inclusion
[status] statement; target proposition, unproved
[scope] This is the defining toric-morphism condition on the actual canonical algebra map.
-/
def exercise1_3_12Statement (S : AffineSemigroup n) : Prop :=
  ∃ f : S →+ intrinsicSaturation S,
    (∀ a, (f a : Lattice n) = (a : Lattice n)) ∧
    normalizationAlgebraMap ℂ S = algebraMapOf f

/-- [source] CLS2011
[locator] Exercise 1.3.13, p.47.
[relation] actual product additive semigroup in split coordinates
[status] definition
[scope] Both membership conditions are enforced; no choice of basis beyond the fixed coordinate blocks.
-/
def productSemigroup (S : AddSubmonoid (Lattice n))
    (T : AddSubmonoid (Lattice m)) : AddSubmonoid (Lattice (n + m)) where
  carrier := {a | (fun i : Fin n => a (Fin.castAdd m i)) ∈ S ∧
    (fun j : Fin m => a (Fin.natAdd n j)) ∈ T}
  zero_mem' := ⟨S.zero_mem, T.zero_mem⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨S.add_mem ha.1 hb.1, T.add_mem ha.2 hb.2⟩

/-- [source] CLS2011
[locator] Exercise 1.3.13, p.47.
[relation] first actual semigroup projection
[status] definition
[scope] The domain has its product membership conditions.
-/
def productSemigroupFst (S : AddSubmonoid (Lattice n))
    (T : AddSubmonoid (Lattice m)) : productSemigroup S T →+ S where
  toFun a := ⟨fun i => a.val (Fin.castAdd m i), a.property.1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- [source] CLS2011
[locator] Exercise 1.3.13, p.47.
[relation] second actual semigroup projection
[status] definition
[scope] The domain has its product membership conditions.
-/
def productSemigroupSnd (S : AddSubmonoid (Lattice n))
    (T : AddSubmonoid (Lattice m)) : productSemigroup S T →+ T where
  toFun a := ⟨fun j => a.val (Fin.natAdd n j), a.property.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- [source] CLS2011
[locator] Exercise 1.3.13, p.47.
[relation] actual product cone via nonnegative hull of the coordinate product
[status] definition
[scope] The following membership target identifies this hull with the already-convex product set.
-/
def productCone (C : Cone n) (D : Cone m) : Cone (n + m) :=
  PointedCone.hull ℝ {x : RealSpace (n + m) |
    (fun i : Fin n => x (Fin.castAdd m i)) ∈ C ∧
      (fun j : Fin m => x (Fin.natAdd n j)) ∈ D}

/-- [source] CLS2011
[locator] Exercise 1.3.13, p.47.
[relation] well-defined product-cone and dual-semigroup identities
[status] statement; target proposition, unproved
[scope] These identities make the product formula independent of the chosen finite generators.
-/
def productConeSpecificationStatement (C : Cone n) (D : Cone m) : Prop :=
  (∀ x : RealSpace (n + m), x ∈ productCone C D ↔
    (fun i : Fin n => x (Fin.castAdd m i)) ∈ C ∧
      (fun j : Fin m => x (Fin.natAdd n j)) ∈ D) ∧
  dualCone (productCone C D) = productCone (dualCone C) (dualCone D) ∧
  latticePoints (dualCone (productCone C D)) =
    productSemigroup (latticePoints (dualCone C)) (latticePoints (dualCone D))

/-- [source] CLS2011
[locator] Exercise 1.3.13 and equation (1.3.2), pp.41,47.
[relation] specified semigroup-algebra tensor-product isomorphism
[status] statement; target proposition, unproved
[scope] Every character monomial is sent to the tensor of its two actual coordinate projections.
-/
def exercise1_3_13AlgebraStatement (C : Cone n) (D : Cone m) : Prop :=
  RationalPolyhedral C → StronglyConvex C →
    RationalPolyhedral D → StronglyConvex D →
    let S := latticePoints (dualCone C)
    let T := latticePoints (dualCone D)
    ∃ e : AddMonoidAlgebra ℂ (productSemigroup S T) ≃ₐ[ℂ]
        (AddMonoidAlgebra ℂ S ⊗[ℂ] AddMonoidAlgebra ℂ T),
      ∀ a : productSemigroup S T,
        e (chi a) = chi (productSemigroupFst S T a) ⊗ₜ[ℂ]
          chi (productSemigroupSnd S T a)

/-- [source] CLS2011
[locator] Exercise 1.3.13, p.47.
[relation] actual affine variety product from compatible finite presentations
[status] statement; target proposition, unproved
[scope] The cone product is linked to the specific polynomial affine product, not merely to a set-theoretic product.
-/
def exercise1_3_13GeometryStatement (C : Cone n) (D : Cone m)
    (A : Fin r → Lattice n) (B : Fin s → Lattice m)
    {t : ℕ} (E : Fin t → Lattice (n + m)) : Prop :=
  RationalPolyhedral C → StronglyConvex C →
    RationalPolyhedral D → StronglyConvex D →
    generatedSemigroup A = latticePoints (dualCone C) →
    generatedSemigroup B = latticePoints (dualCone D) →
    generatedSemigroup E = latticePoints (dualCone (productCone C D)) →
      Nonempty (AffineIso (monomialVariety E)
        (affineProduct (monomialVariety A) (monomialVariety B)))

/-- [source] CLS2011
[locator] Exercise 1.3.14, p.48.
[relation] nonvanishing criterion for membership in the intrinsic torus
[status] statement; target proposition, unproved
[scope] The ambient torus image equals the intrinsic torus; no uniqueness is claimed without lattice generation.
-/
def exercise1_3_14Statement (S : AffineSemigroup n) : Prop :=
  ∀ p : SemigroupPoint ℂ S,
    (∀ a : S, p (Multiplicative.ofAdd a) ≠ 0) ↔
      ∃ z : Torus ℂ n, restrictTorus S.toAddSubmonoid z = p

/-- [source] CLS2011
[locator] Exercise 1.3.14, p.48; Proposition1.1.14, p.17.
[relation] uniqueness when the coordinate lattice is exactly ZS
[status] statement; target proposition, unproved
[scope] The added GeneratesLattice hypothesis is explicit.
-/
def nonvanishingUniqueTorusPointStatement (S : AffineSemigroup n) : Prop :=
  GeneratesLattice S.toAddSubmonoid →
    ∀ p : SemigroupPoint ℂ S,
      (∀ a : S, p (Multiplicative.ofAdd a) ≠ 0) ↔
        ∃! z : Torus ℂ n, restrictTorus S.toAddSubmonoid z = p

end Toric.CLS.Chapter01.Section13
