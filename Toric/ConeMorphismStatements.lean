module
public import Toric.LatticeTorusStatements
public import Toric.ConeFaceStatements

/-!
# Cone morphisms and affine toric charts

The actual semigroup and scheme maps are constructed before their geometric
properties are stated. Inclusions of arbitrary cones already give the reverse
maps on dual semigroups. The additional face hypothesis is needed for the
open-immersion and character-localization statements.

Primary source: Cox--Little--Schenck, *Toric Varieties*, GSM 124, AMS, 2011,
Propositions 1.3.15--1.3.16 and equation (1.3.4), printed pages 42--43.
The original 2011 indexed text was read; this module does not rely on the
differently numbered prepublication draft.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Toric.ConeMorphismStatements

open LatticeTorusStatements

variable {n m r : ℕ}

/-- The integral points of the full dual cone.

[source] CLS2011
[locator] Section 1.3, Proposition 1.3.16, p.43; notation S_sigma=sigma-dual intersect M.
[relation] definition_implementation
[status] definition; actual additive submonoid.
[scope] Defined for every existing real cone, before rationality or strong convexity is assumed.
-/
abbrev dualSemigroup (C : Cone n) : AddSubmonoid (Lattice n) :=
  latticePoints (dualCone C)

/-- The same integer exponent, viewed in the larger dual semigroup.

[source] CLS2011
[locator] Proposition 1.3.16, proof, p.43: cone inclusion reverses dual-semigroup inclusion.
[relation] definition_implementation
[source] ToricBaseline20261106
[locator] Toric/Cone.lean, declarations Toric.dualCone_antitone and Toric.latticePoints.
[relation] existing_definition_reuse
[status] definition; actual additive map, including its additive laws.
[scope] Requires only F <= C. No openness conclusion is assumed in the input.
-/
def faceInclusion {F C : Cone n} (hFC : F ≤ C) :
    dualSemigroup C →+ dualSemigroup F where
  toFun u := ⟨u, dualCone_antitone hFC u.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The induced map on the actual coordinate algebras of the two cones.

[source] CLS2011
[locator] Proposition 1.3.16 and the paragraph preceding equation (1.3.4), p.43.
[relation] definition_implementation
[source] ToricBaseline20261106
[locator] Toric/Semigroup.lean, declaration Toric.algebraMapOf.
[relation] existing_definition_reuse
[status] definition; actual algebra homomorphism.
[scope] Works over any commutative ring and is covariant in the dual-semigroup inclusion.
-/
def faceAlgebraMap (k : Type*) [CommRing k] {F C : Cone n} (hFC : F ≤ C) :
    AddMonoidAlgebra k (dualSemigroup C) →ₐ[k]
      AddMonoidAlgebra k (dualSemigroup F) :=
  algebraMapOf (faceInclusion hFC)

/-- The actual affine scheme map induced by inclusion of cones.

[source] CLS2011
[locator] Proposition 1.3.15, p.42; equation (1.3.4), p.43.
[relation] definition_implementation
[source] ToricBaseline20261106
[locator] Toric/Scheme.lean, declarations Toric.coneScheme and Toric.toricSchemeMap.
[relation] existing_definition_reuse
[status] definition; actual morphism of Mathlib schemes.
[scope] Rationality supplies the existing affine semigroup presentations. The map is defined for any inclusion; being a face is not asserted here.
-/
def faceSchemeMap (k : Type*) [CommRing k] {F C : Cone n}
    (hF : RationalPolyhedral F) (hC : RationalPolyhedral C) (hFC : F ≤ C) :
    coneScheme k hF ⟶ coneScheme k hC :=
  toricSchemeMap k (faceInclusion hFC)

/-- Identity inclusions induce the identity affine-chart map.

[source] CLS2011
[locator] Equation (1.3.4), p.43; derived functoriality of the prescribed affine-chart inclusions.
[relation] auxiliary_identity
[source] ToricBaseline20261106
[locator] Toric/Scheme.lean, declaration Toric.toricSchemeMap_id.
[relation] existing_theorem_specialization
[status] proved; supporting construction law.
[scope] Establishes the actual identity required to package the chart diagram as a functor.
-/
theorem faceSchemeMap_id (k : Type*) [CommRing k] {C : Cone n}
    (hC : RationalPolyhedral C) :
    faceSchemeMap k hC hC le_rfl = 𝟙 (coneScheme k hC) := by
  change toricSchemeMap k (AddMonoidHom.id hC.dualAffineSemigroup) = _
  exact toricSchemeMap_id k hC.dualAffineSemigroup

/-- Nested cone inclusions induce the prescribed composite of chart maps.

[source] CLS2011
[locator] Equation (1.3.4), p.43; Section 3.1, gluing compatibility equations (3.1.1)-(3.1.3), pp.106-107.
[relation] auxiliary_composition
[source] ToricBaseline20261106
[locator] Toric/Scheme.lean, declaration Toric.toricSchemeMap_comp.
[relation] existing_theorem_specialization
[status] proved; supporting construction law.
[scope] Establishes the actual composition equality needed for a chart functor; no open immersion is assumed.
-/
theorem faceSchemeMap_comp (k : Type*) [CommRing k] {G F C : Cone n}
    (hG : RationalPolyhedral G) (hF : RationalPolyhedral F) (hC : RationalPolyhedral C)
    (hGF : G ≤ F) (hFC : F ≤ C) :
    faceSchemeMap k hG hC (hGF.trans hFC) =
      faceSchemeMap k hG hF hGF ≫ faceSchemeMap k hF hC hFC := by
  change toricSchemeMap k (S := hC.dualAffineSemigroup)
    (T := hG.dualAffineSemigroup)
    ((faceInclusion hGF).comp (faceInclusion hFC)) = _
  exact toricSchemeMap_comp k (S := hC.dualAffineSemigroup)
    (T := hF.dualAffineSemigroup) (U := hG.dualAffineSemigroup)
    (faceInclusion hFC) (faceInclusion hGF)

/-- Real scalar extension of the lattice map in the fixed coordinate bases.

[source] CLS2011
[locator] Paragraph immediately before Proposition 1.3.15, p.42: tensoring the lattice map with the real numbers.
[relation] coordinate_definition_implementation
[status] definition; actual real-linear map, with its linearity laws.
[scope] Uses all original integer matrix coefficients; no cone-preservation condition is part of the definition.
-/
def realExtension (f : Lattice n →+ Lattice m) : RealSpace n →ₗ[ℝ] RealSpace m where
  toFun x j := ∑ i, (f (coordinateVector i) j : ℝ) * x i
  map_add' x y := by funext j; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by funext j; simp [Finset.mul_sum, mul_left_comm]

/-- Cone compatibility for the actual real extension of the prescribed lattice map.

[source] CLS2011
[locator] Proposition 1.3.15, p.42, cone-image criterion.
[relation] definition_implementation
[status] definition; explicit geometric hypothesis.
[scope] Expresses the image containment on every real point of the original cone, not only a supplied list of rays.
-/
def PreservesCone (f : Lattice n →+ Lattice m) (C : Cone n) (D : Cone m) : Prop :=
  ∀ x ∈ C, realExtension f x ∈ D

/-- The real extension and the specified dual lattice map are adjoint.

[source] CLS2011
[locator] Equation (1.1.3), p.12; paragraph before Proposition 1.3.15, p.42.
[relation] auxiliary_coordinate_identity
[status] proved; supporting well-definedness identity.
[scope] Finite sums prove the identity used below to map actual dual semigroup elements; this is not an additional compatibility assumption.
-/
theorem realExtension_pairing (f : Lattice n →+ Lattice m)
    (x : RealSpace n) (u : Lattice m) :
    realPairing (realExtension f x) (realize u) =
      realPairing x (realize (latticeTranspose f u)) := by
  change (∑ j, (∑ i, (f (coordinateVector i) j : ℝ) * x i) * (u j : ℝ)) =
    ∑ i, x i * ((∑ j, f (coordinateVector i) j * u j : ℤ) : ℝ)
  simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The dual lattice homomorphism restricts to the original dual semigroups.

[source] CLS2011
[locator] Proposition 1.3.15, p.42, and the semigroup criterion in Proposition 1.3.14(a), pp.41-42.
[relation] definition_implementation
[status] definition; actual additive semigroup map.
[scope] The membership proof is derived from real cone preservation and realExtension_pairing. No semigroup-map existence witness is assumed.
-/
def coneDualMap (f : Lattice n →+ Lattice m) {C : Cone n} {D : Cone m}
    (h : PreservesCone f C D) : dualSemigroup D →+ dualSemigroup C where
  toFun u := ⟨latticeTranspose f u, by
    change realize (latticeTranspose f u) ∈ dualCone C
    intro x hx
    have hu := (mem_dualCone D (realize (u : Lattice m))).mp u.property
      (realExtension f x) (h x hx)
    change 0 ≤ realPairing x (realize (latticeTranspose f u))
    rw [← realExtension_pairing]
    exact hu⟩
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_add' u v := by apply Subtype.ext; exact map_add _ _ _

/-- The coordinate-algebra homomorphism determined by the cone-compatible map.

[source] CLS2011
[locator] Proposition 1.3.14(a), pp.41-42; Proposition 1.3.15, p.42.
[relation] definition_implementation
[source] ToricBaseline20261106
[locator] Toric/Semigroup.lean, declaration Toric.algebraMapOf.
[relation] existing_definition_reuse
[status] definition; actual algebra homomorphism.
[scope] Constructed over any commutative ring; direction reverses the primal lattice map.
-/
def coneAlgebraMap (k : Type*) [CommRing k] (f : Lattice n →+ Lattice m)
    {C : Cone n} {D : Cone m} (h : PreservesCone f C D) :
    AddMonoidAlgebra k (dualSemigroup D) →ₐ[k]
      AddMonoidAlgebra k (dualSemigroup C) :=
  algebraMapOf (coneDualMap f h)

/-- The actual map of affine cone schemes induced by the lattice map.

[source] CLS2011
[locator] Proposition 1.3.15, p.42, constructive implication.
[relation] definition_implementation
[source] ToricBaseline20261106
[locator] Toric/Scheme.lean, declarations Toric.coneScheme and Toric.toricSchemeMap.
[relation] existing_definition_reuse
[status] definition; actual scheme morphism.
[scope] Rationality of both cones supplies their existing finitely generated semigroup models. No extension morphism is supplied as input.
-/
def coneSchemeMorphism (k : Type*) [CommRing k] (f : Lattice n →+ Lattice m)
    {C : Cone n} {D : Cone m} (hC : RationalPolyhedral C)
    (hD : RationalPolyhedral D) (h : PreservesCone f C D) :
    coneScheme k hC ⟶ coneScheme k hD :=
  toricSchemeMap k (coneDualMap f h)

/-- The coordinate formula really extends the given map on integral vectors.

[source] CLS2011
[locator] Paragraph immediately before Proposition 1.3.15, p.42, real scalar extension of a lattice homomorphism.
[relation] auxiliary_coordinate_identity
[status] proved; supporting identification of the constructed real-linear map.
[scope] Proves agreement on every lattice vector by its standard basis expansion; no unproved transpose target is used.
-/
theorem realExtension_realize (f : Lattice n →+ Lattice m) (u : Lattice n) :
    realExtension f (realize u) = realize (f u) := by
  have hu : (∑ i : Fin n, (u i) • coordinateVector i) = u := by
    ext j
    simp [coordinateVector, Finset.sum_apply, Pi.single_apply]
  have hf := congrArg f hu
  simp only [map_sum, map_zsmul] at hf
  ext j
  change (∑ i, (f (coordinateVector i) j : ℝ) * (u i : ℝ)) = (f u j : ℝ)
  have hj := congrFun hf j
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.intCast_apply, Int.cast_id,
    zsmul_eq_mul] at hj
  exact_mod_cast (by simpa only [mul_comm] using hj)

/-- The face defined by an actual integral nonnegative supporting character.

[source] CLS2011
[locator] Paragraph before Proposition 1.3.16 and Proposition 1.3.16, p.43, tau = H_m intersect sigma.
[relation] definition_implementation
[source] ToricBaseline20261106
[locator] Toric/Cone.lean, declarations Toric.exposedFace and Toric.realPairing.
[relation] existing_definition_reuse
[status] definition; actual cone obtained by intersection with a specified kernel.
[scope] The exponent belongs to the dual semigroup. The zero exponent is allowed and gives the whole cone.
-/
def supportingFace (C : Cone n) (u : dualSemigroup C) : Cone n :=
  exposedFace C (realPairing (realize (u : Lattice n)))

/-- The constructed kernel intersection satisfies Mathlib's face condition.

[source] CLS2011
[locator] Definition 1.2.5, p.25; supporting-face paragraph before Proposition 1.3.16, p.43.
[relation] auxiliary_face_verification
[source] ToricBaseline20261106
[locator] Toric/Cone.lean, declaration Toric.exposedFace_isFace.
[relation] existing_theorem_specialization
[status] proved; construction law for the actual supporting face.
[scope] Nonnegativity comes from the supplied dual-semigroup membership. Rationality and strong convexity are unnecessary here.
-/
theorem supportingFace_isFace (C : Cone n) (u : dualSemigroup C) :
    (supportingFace C u).IsFaceOf C := by
  apply exposedFace_isFace
  intro x hx
  have hu := (mem_dualCone C (realize (u : Lattice n))).mp u.property x hx
  change 0 ≤ ∑ i, realize (u : Lattice n) i * x i
  simpa only [mul_comm] using hu

/-- Cone containment can be tested on every integral point of the target dual cone.

[source] CLS2011
[locator] Proposition 1.3.15, p.42; Proposition 1.2.4, p.24; rationality equation (1.2.2), p.29.
[relation] derived_dual_semigroup_criterion
[status] statement; target proposition defined, no proof supplied.
[scope] The converse uses rational polyhedral duality and rational supporting normals. This is a criterion for the specified lattice map, not an existential map certificate.
-/
def conePreservationCriterionStatement (f : Lattice n →+ Lattice m)
    (C : Cone n) (D : Cone m) : Prop :=
  RationalPolyhedral C → RationalPolyhedral D →
    (PreservesCone f C D ↔
      ∀ u : dualSemigroup D, latticeTranspose f u ∈ dualSemigroup C)

/-- Exact exponent membership after adjoining the negative supporting normal.

[source] CLS2011
[locator] Proposition 1.3.16, proof, p.43, displayed semigroup equality S_sigma + Z(-m) = S_tau.
[relation] coordinate_reformulation
[status] statement; target proposition defined, no proof supplied.
[scope] Records both containments as a membership equivalence for every ambient lattice vector. The nonnegative denominator form is equivalent because u already belongs to S_sigma.
-/
def faceSemigroupLocalizationStatement (C : Cone n) (u : dualSemigroup C) : Prop :=
  RationalPolyhedral C →
    ∀ v : Lattice n, v ∈ dualSemigroup (supportingFace C u) ↔
      ∃ d : ℕ, v + d • (u : Lattice n) ∈ dualSemigroup C

/-- The actual face coordinate ring is localization along its actual inclusion map.

[source] CLS2011
[locator] Proposition 1.3.16, p.43.
[relation] coefficient_ring_generalization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Localization/Away/Basic.lean, definition IsLocalization.Away.
[relation] existing_predicate_reuse
[status] statement; target proposition defined, no proof supplied.
[scope] The source is over the complex numbers. This target generalizes its monoid-algebra argument to any commutative coefficient ring and fixes the algebra structure to faceAlgebraMap.
-/
def faceAlgebraLocalizationStatement (k : Type*) [CommRing k]
    (C : Cone n) (u : dualSemigroup C) : Prop :=
  RationalPolyhedral C →
    letI : Algebra (AddMonoidAlgebra k (dualSemigroup C))
        (AddMonoidAlgebra k (dualSemigroup (supportingFace C u))) :=
      (faceAlgebraMap k (show supportingFace C u ≤ C from inf_le_left)).toRingHom.toAlgebra
    IsLocalization.Away (chi (k := k) u)
      (AddMonoidAlgebra k (dualSemigroup (supportingFace C u)))

/-- Extension of algebra maps through a face chart is exactly invertibility of the supporting character.

[source] CLS2011
[locator] Proposition 1.3.16, p.43, localization conclusion.
[relation] derived_universal_property
[source] Mathlib401d
[locator] Mathlib/RingTheory/Localization/Defs.lean, IsLocalization.lift and IsLocalization.ringHom_ext.
[relation] universal_property_formulation
[status] statement; target proposition defined, no proof supplied.
[scope] Gives existence and uniqueness of an algebra-map extension to the actual face algebra, over an arbitrary commutative coefficient ring. The conclusion is not supplied as an input.
-/
def faceAlgebraUniversalPropertyStatement (k A : Type*) [CommRing k] [CommRing A]
    [Algebra k A] (C : Cone n) (u : dualSemigroup C)
    (φ : AddMonoidAlgebra k (dualSemigroup C) →ₐ[k] A) : Prop :=
  RationalPolyhedral C →
    (IsUnit (φ (chi u)) ↔
      ∃! ψ : AddMonoidAlgebra k (dualSemigroup (supportingFace C u)) →ₐ[k] A,
        ψ.comp (faceAlgebraMap k (show supportingFace C u ≤ C from inf_le_left)) = φ)

/-- Face inclusions give actual open immersions of affine schemes.

[source] CLS2011
[locator] Equation (1.3.4) and its following paragraph, p.43.
[relation] coefficient_ring_generalization_with_face_bridge
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/OpenImmersion.lean, AlgebraicGeometry.IsOpenImmersion.of_isLocalization.
[relation] existing_geometric_predicate_reuse
[status] statement; target proposition defined, no proof supplied.
[scope] Generalizes the complex-variety statement to arbitrary commutative coefficients. The bridge from Mathlib faces to integral exposed faces is a separate earlier target; the map here is already constructed.
-/
def faceOpenImmersionStatement (k : Type*) [CommRing k] {F C : Cone n}
    (hF : RationalPolyhedral F) (hC : RationalPolyhedral C)
    (hFC : F.IsFaceOf C) : Prop :=
  IsOpenImmersion (faceSchemeMap k hF hC hFC.le)

/-- The face map has exactly the prescribed principal open as its topological image.

[source] CLS2011
[locator] Equation (1.3.4), p.43.
[relation] coefficient_ring_generalization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Spectrum/Prime/Topology.lean, PrimeSpectrum.localization_away_comap_range and PrimeSpectrum.basicOpen.
[relation] existing_open_subset_reuse
[status] statement; target proposition defined, no proof supplied.
[scope] Fixes the actual Spec map and the character defining its image; it does not merely assert the existence of some open subset.
-/
def facePrincipalOpenImageStatement (k : Type*) [CommRing k]
    (C : Cone n) (u : dualSemigroup C) : Prop :=
  RationalPolyhedral C →
    Set.range (PrimeSpectrum.comap
      (faceAlgebraMap k (show supportingFace C u ≤ C from inf_le_left)).toRingHom) =
      (PrimeSpectrum.basicOpen (chi (k := k) u) :
        Set (PrimeSpectrum (AddMonoidAlgebra k (dualSemigroup C))))

/-- The torus scheme map obtained from the same original map on cocharacter lattices.

[source] CLS2011
[locator] Paragraph before Proposition 1.3.15, p.42; character/cocharacter duality following equation (1.1.3), p.12.
[relation] coordinate_definition_implementation
[source] ToricBaseline20261106
[locator] Toric/Semigroup.lean, declaration Toric.algebraMapOf.
[relation] existing_definition_reuse
[status] definition; actual map of affine Mathlib schemes.
[scope] Applies Spec to the full Laurent algebra map. It is defined before any cone compatibility condition is imposed.
-/
def torusSchemeMorphism (k : Type*) [CommRing k] (f : Lattice n →+ Lattice m) :
    Spec (CommRingCat.of (AddMonoidAlgebra k (Lattice n))) ⟶
      Spec (CommRingCat.of (AddMonoidAlgebra k (Lattice m))) :=
  Spec.map (CommRingCat.ofHom (algebraMapOf (k := k) (latticeTranspose f)).toRingHom)

/-- A precise extension condition on the original scheme morphism and torus maps.

[source] CLS2011
[locator] Proposition 1.3.15, p.42, extension of the prescribed torus map; proof of Proposition 1.3.14(a), p.42, coordinate-ring square.
[relation] categorical_definition_implementation
[source] ToricBaseline20261106
[locator] Toric/Localization.lean, declaration Toric.torusInclusion.
[relation] existing_definition_reuse
[status] definition; explicit commutative-square predicate.
[scope] The torus inclusion and torus morphism are already constructed. Strong convexity is supplied in the criterion below, where these maps are interpreted as the dense open tori.
-/
def ExtendsTorusMorphism (k : Type*) [CommRing k] (f : Lattice n →+ Lattice m)
    {C : Cone n} {D : Cone m} (hC : RationalPolyhedral C) (hD : RationalPolyhedral D)
    (φ : coneScheme k hC ⟶ coneScheme k hD) : Prop :=
  torusInclusion (k := k) hC.dualAffineSemigroup ≫ φ =
    torusSchemeMorphism k f ≫ torusInclusion (k := k) hD.dualAffineSemigroup

/-- The cone criterion characterizes a unique extension of the prescribed torus map.

[source] CLS2011
[locator] Proposition 1.3.15, p.42; proof of Proposition 1.3.14(a), p.42, inclusion into Laurent coordinate rings.
[relation] primary_criterion_with_derived_uniqueness
[status] statement; target proposition defined, no proof supplied.
[scope] Restricted to complex coefficients and strongly convex rational polyhedral cones as in the source. Uniqueness is a derived affine-coordinate consequence of the injective embedding into the Laurent ring, not a separately numbered assertion in the book.
-/
def coneMorphismUniqueExtensionStatement (f : Lattice n →+ Lattice m)
    {C : Cone n} {D : Cone m} (hC : RationalPolyhedral C) (hD : RationalPolyhedral D) : Prop :=
  StronglyConvex C → StronglyConvex D →
    (PreservesCone f C D ↔
      ∃! φ : coneScheme ℂ hC ⟶ coneScheme ℂ hD,
        ExtendsTorusMorphism ℂ f hC hD φ)

/-- Equivariance is expressed on the full coordinate coactions, including all regular functions.

[source] CLS2011
[locator] Proposition 1.3.14(b) and its equivariance square, p.42.
[relation] coordinate_ring_reformulation_and_coefficient_generalization
[source] ToricBaseline20261106
[locator] Toric/Action.lean, declaration Toric.weightCoaction.
[relation] existing_definition_reuse
[status] statement; target proposition defined, no proof supplied.
[scope] The actual tensor-product maps encode equivariance as equality of algebra homomorphisms. This generalizes the source complex-variety formula to any commutative coefficient ring and does not rely only on rational points.
-/
def coneCoactionNaturalityStatement (k : Type*) [CommRing k] (f : Lattice n →+ Lattice m)
    {C : Cone n} {D : Cone m} (h : PreservesCone f C D) : Prop :=
  (weightCoaction (k := k) (dualSemigroup C).subtype).comp (coneAlgebraMap k f h) =
    (Algebra.TensorProduct.map (algebraMapOf (k := k) (latticeTranspose f))
      (coneAlgebraMap k f h)).comp (weightCoaction (dualSemigroup D).subtype)

/-- Membership in the supporting face, with the pairing ordered for pullback calculations.

[source] CLS2011
[locator] Paragraph before Proposition 1.3.16, p.43, tau = H_m intersect sigma; equation (1.1.3), p.12.
[relation] auxiliary_coordinate_identity
[status] proved; unfolding the constructed intersection and symmetry of the coordinate pairing.
[scope] This is a construction lemma, not the general exposed-face existence theorem.
-/
theorem mem_supportingFace (C : Cone n) (u : dualSemigroup C) (x : RealSpace n) :
    x ∈ supportingFace C u ↔ x ∈ C ∧ realPairing x (realize (u : Lattice n)) = 0 := by
  change (x ∈ C ∧ (∑ i, (u.val i : ℝ) * x i) = 0) ↔
    x ∈ C ∧ (∑ i, x i * (u.val i : ℝ)) = 0
  simp only [mul_comm]

/-- The prescribed lattice map restricts to the faces cut out by a character and its pullback.

[source] CLS2011
[locator] Proposition 1.3.15, p.42; supporting-face equation before Proposition 1.3.16, p.43.
[relation] derived_auxiliary_face_compatibility
[status] proved; supporting construction law.
[scope] The source supporting character is the actual value coneDualMap f h u. Its vanishing is transported by realExtension_pairing, rather than assumed separately.
-/
theorem supportingFace_preservation (f : Lattice n →+ Lattice m)
    {C : Cone n} {D : Cone m} (h : PreservesCone f C D) (u : dualSemigroup D) :
    PreservesCone f (supportingFace C (coneDualMap f h u)) (supportingFace D u) := by
  intro x hx
  rw [mem_supportingFace] at hx ⊢
  refine ⟨h x hx.1, ?_⟩
  rw [realExtension_pairing]
  exact hx.2

/-- The actual restricted map between the two character-defined face charts.

[source] CLS2011
[locator] Proposition 1.3.15, p.42; equation (1.3.4), p.43.
[relation] derived_definition_implementation
[status] definition; actual scheme morphism using the proved supporting-face compatibility.
[scope] Rational-polyhedrality proofs provide the existing affine-chart models. Neither the inverse-image equality nor the pullback property is assumed as input.
-/
def supportingFaceSchemeMorphism (k : Type*) [CommRing k] (f : Lattice n →+ Lattice m)
    {C : Cone n} {D : Cone m} (h : PreservesCone f C D) (u : dualSemigroup D)
    (hCF : RationalPolyhedral (supportingFace C (coneDualMap f h u)))
    (hDF : RationalPolyhedral (supportingFace D u)) :
    coneScheme k hCF ⟶ coneScheme k hDF :=
  coneSchemeMorphism k f hCF hDF (supportingFace_preservation f h u)

/-- Pulling back a target face chart gives the source chart cut out by the pulled-back character.

[source] CLS2011
[locator] Proposition 1.3.15, p.42; Proposition 1.3.16 and equation (1.3.4), p.43.
[relation] derived_principal_open_base_change
[source] Mathlib401d
[locator] Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean, CategoryTheory.IsPullback.
[relation] existing_universal_property_predicate_reuse
[status] statement; target proposition defined, no proof supplied.
[scope] This derived consequence uses inverse images of principal opens and the same character pullback. It is stated for the actual four scheme maps, over arbitrary commutative coefficients, rather than just as a set-theoretic equality.
-/
def supportingFacePullbackStatement (k : Type*) [CommRing k] (f : Lattice n →+ Lattice m)
    {C : Cone n} {D : Cone m} (hC : RationalPolyhedral C) (hD : RationalPolyhedral D)
    (h : PreservesCone f C D) (u : dualSemigroup D)
    (hCF : RationalPolyhedral (supportingFace C (coneDualMap f h u)))
    (hDF : RationalPolyhedral (supportingFace D u)) : Prop :=
  IsPullback
    (supportingFaceSchemeMorphism k f h u hCF hDF)
    (faceSchemeMap k hCF hC (show supportingFace C (coneDualMap f h u) ≤ C from inf_le_left))
    (faceSchemeMap k hDF hD (show supportingFace D u ≤ D from inf_le_left))
    (coneSchemeMorphism k f hC hD h)

/-- The inverse character is constructed as an exponent of the actual face semigroup.

[source] CLS2011
[locator] Proposition 1.3.16, proof, p.43, the membership of both m and -m in the dual face cone.
[relation] definition_implementation
[status] definition; actual dual-semigroup element, with its nonnegativity proof.
[scope] The negative normal need not belong to the original dual cone. Its membership is proved only for the constructed supporting face.
-/
def supportingInverseExponent (C : Cone n) (u : dualSemigroup C) :
    dualSemigroup (supportingFace C u) :=
  ⟨-(u : Lattice n), by
    intro x hx
    have hx0 := ((mem_supportingFace C u x).mp hx).2
    change 0 ≤ realPairing x (realize (-(u : Lattice n)))
    simp only [map_neg, hx0, neg_zero, le_refl]⟩

/-- A unit on the face chart with the actual negative supporting character as inverse.

[source] CLS2011
[locator] Proposition 1.3.16, proof, p.43, both signs of the supporting exponent on the face chart.
[relation] definition_implementation_and_coefficient_generalization
[source] ToricBaseline20261106
[locator] Toric/Semigroup.lean, declarations Toric.chi_add and Toric.chi_zero.
[relation] existing_theorem_reuse
[status] definition; actual unit, with both inverse identities proved.
[scope] Works over any commutative coefficient ring. The inverse exponent is constructed from face membership rather than requested as a certificate.
-/
def supportingCharacterUnit (k : Type*) [CommRing k] (C : Cone n) (u : dualSemigroup C) :
    (AddMonoidAlgebra k (dualSemigroup (supportingFace C u)))ˣ where
  val := chi (faceInclusion (show supportingFace C u ≤ C from inf_le_left) u)
  inv := chi (supportingInverseExponent C u)
  val_inv := by
    rw [← chi_add]
    have hzero : faceInclusion (show supportingFace C u ≤ C from inf_le_left) u +
        supportingInverseExponent C u = 0 := by
      apply Subtype.ext
      exact add_neg_cancel (u : Lattice n)
    rw [hzero, chi_zero]
  inv_val := by
    rw [← chi_add]
    have hzero : supportingInverseExponent C u +
        faceInclusion (show supportingFace C u ≤ C from inf_le_left) u = 0 := by
      apply Subtype.ext
      exact neg_add_cancel (u : Lattice n)
    rw [hzero, chi_zero]

/-- The canonical comparison from the standard localization to the constructed face algebra.

[source] CLS2011
[locator] Proposition 1.3.16, p.43.
[relation] derived_definition_implementation
[source] Mathlib401d
[locator] Mathlib/RingTheory/Localization/Away/Basic.lean, IsLocalization.Away.liftAlgHom.
[relation] existing_universal_property_construction
[status] definition; actual algebra homomorphism, before proving that it is an isomorphism.
[scope] Constructed from supportingCharacterUnit. No localization theorem, bijectivity witness or extension map is assumed as input; the separate faceAlgebraLocalizationStatement is the remaining substantive assertion.
-/
def faceLocalizationComparison (k : Type*) [CommRing k]
    (C : Cone n) (u : dualSemigroup C) :
    Localization.Away (chi (k := k) u) →ₐ[k]
      AddMonoidAlgebra k (dualSemigroup (supportingFace C u)) :=
  IsLocalization.Away.liftAlgHom
    (f := faceAlgebraMap k (show supportingFace C u ≤ C from inf_le_left)) (chi u) (by
      change IsUnit (algebraMapOf
        (faceInclusion (show supportingFace C u ≤ C from inf_le_left)) (chi u))
      rw [algebraMapOf_chi]
      exact ⟨supportingCharacterUnit k C u, rfl⟩)

/-- Restriction to a smaller cone keeps the same exponent on every monomial.

[source] CLS2011
[locator] Proposition 1.3.16, proof, p.43, the coordinate inclusion on characters.
[relation] auxiliary_map_evaluation
[source] ToricBaseline20261106
[locator] Toric/Semigroup.lean, declaration Toric.algebraMapOf_chi.
[relation] existing_theorem_specialization
[status] proved; supporting map law.
[scope] This lemma makes the actual algebra map usable in character transition calculations; it is not counted as a new geometric target.
-/
@[simp] theorem faceAlgebraMap_chi (k : Type*) [CommRing k] {F C : Cone n}
    (hFC : F ≤ C) (u : dualSemigroup C) :
    faceAlgebraMap k hFC (chi u) = chi (faceInclusion hFC u) :=
  algebraMapOf_chi _ _

/-- Identity restriction gives the identity homomorphism of coordinate algebras.

[source] CLS2011
[locator] Equation (1.3.4), p.43, coordinate algebra form of the identity chart inclusion.
[relation] auxiliary_identity
[source] ToricBaseline20261106
[locator] Toric/Semigroup.lean, declaration Toric.algebraMapOf_id.
[relation] existing_theorem_specialization
[status] proved; supporting construction law.
[scope] Provides the algebra-level identity needed when gluing local equations and transition functions.
-/
theorem faceAlgebraMap_id (k : Type*) [CommRing k] (C : Cone n) :
    faceAlgebraMap k (show C ≤ C from le_rfl) = AlgHom.id k (AddMonoidAlgebra k (dualSemigroup C)) := by
  change algebraMapOf (AddMonoidHom.id (dualSemigroup C)) = _
  exact algebraMapOf_id

/-- Nested face restrictions compose as the actual coordinate-algebra maps.

[source] CLS2011
[locator] Equation (1.3.4), p.43; Section 3.1, equations (3.1.1)-(3.1.3), pp.106-107.
[relation] auxiliary_composition
[source] ToricBaseline20261106
[locator] Toric/Semigroup.lean, declaration Toric.algebraMapOf_comp.
[relation] existing_theorem_specialization
[status] proved; supporting construction law.
[scope] Records equality of algebra homomorphisms, not only equality on torus points, for restrictions of local equations across nested charts.
-/
theorem faceAlgebraMap_comp (k : Type*) [CommRing k] {G F C : Cone n}
    (hGF : G ≤ F) (hFC : F ≤ C) :
    faceAlgebraMap k (hGF.trans hFC) = (faceAlgebraMap k hGF).comp (faceAlgebraMap k hFC) := by
  change algebraMapOf ((faceInclusion hGF).comp (faceInclusion hFC)) = _
  exact algebraMapOf_comp (faceInclusion hFC) (faceInclusion hGF)

/-- The constructed affine cone morphism restricts to the prescribed torus scheme morphism.

[source] CLS2011
[locator] Proof of Proposition 1.3.14(a), p.42, commutative coordinate-ring square; Proposition 1.3.15, p.42.
[relation] auxiliary_extension_verification_and_coefficient_generalization
[source] ToricBaseline20261106
[locator] Toric/Semigroup.lean, declaration Toric.algebraMapOf_comp; Toric/Localization.lean, declaration Toric.torusInclusion.
[relation] existing_theorem_reuse
[status] proved; supporting compatibility of the constructed morphisms.
[scope] This verifies the constructive extension square over every commutative coefficient ring. It does not prove the converse cone criterion or the unique-extension target.
-/
theorem coneSchemeMorphism_extendsTorus (k : Type*) [CommRing k]
    (f : Lattice n →+ Lattice m) {C : Cone n} {D : Cone m}
    (hC : RationalPolyhedral C) (hD : RationalPolyhedral D)
    (h : PreservesCone f C D) :
    ExtendsTorusMorphism k f hC hD (coneSchemeMorphism k f hC hD h) := by
  change
    Spec.map (CommRingCat.ofHom (algebraMapOf (k := k) (dualSemigroup C).subtype).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMapOf (k := k) (coneDualMap f h)).toRingHom) =
    Spec.map (CommRingCat.ofHom (algebraMapOf (k := k) (latticeTranspose f)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMapOf (k := k) (dualSemigroup D).subtype).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  change CommRingCat.ofHom (((algebraMapOf (k := k) (dualSemigroup C).subtype).comp
    (algebraMapOf (k := k) (coneDualMap f h))).toRingHom) =
      CommRingCat.ofHom (((algebraMapOf (k := k) (latticeTranspose f)).comp
        (algebraMapOf (k := k) (dualSemigroup D).subtype)).toRingHom)
  rw [← algebraMapOf_comp, ← algebraMapOf_comp]
  rfl

end Toric.ConeMorphismStatements
