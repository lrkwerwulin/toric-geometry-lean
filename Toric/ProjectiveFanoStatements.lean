module
public import Toric.CartierPicardStatements
public import Toric.ToricAmplenessBridgeStatements
public import Toric.ProjectiveLineCoordinateStatements
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Projective embeddings and the smooth complex Fano condition

Projective space is the actual Proj of the standard graded polynomial ring
over C. Its structure morphism uses Proj.toSpecZero and the actual coefficient
map into degree zero. Projectivity means an actual closed immersion into one
of these schemes, with its composition to Spec C equal to the given map.

This implements the H-projective definition of Stacks 01W7. Over Spec C it
agrees with projectivity. The proper/ample comparison retains actual IsProper,
including finite type, separatedness and universal closedness. It is not a
statement over an arbitrary base scheme.

The anticanonical condition uses an actual invertible sheaf L and an actual
isomorphism L tensor Omega^n ~= O. The Fano predicate adds projectivity and
actual positive-tensor-power ampleness. All comparison and existence targets
are proposition definitions without proofs. Dimension zero is allowed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.ProjectiveFanoStatements

open CartierDivisorStatements CartierSheafStatements CartierAmplenessStatements
open CartierTensorStatements GlobalDifferentialStatements FanoPairStatements
open FanoMirrorStatements PolytopeSupportStatements FanSchemeStatements

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The standard grading on the polynomial ring in n+1 variables over C.

[source] Stacks01ND
[locator] Definition 27.13.2 and the following relative-Proj comparison.
[relation] complex_base_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/MvPolynomial/Homogeneous.lean, homogeneousSubmodule and gradedAlgebra.
[relation] existing_definition_reuse
[status] definition
[scope] The variable index is Fin (n+1), so n=0 still gives one homogeneous variable. The grading agrees with the existing projectiveLineGrading at n=1.
-/
abbrev projectiveSpaceGrading (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ

/-- Actual complex projective n-space as a Proj scheme.

[source] Stacks01ND
[locator] Definition 27.13.2 and the following relative-Proj comparison.
[relation] complex_base_specialization
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Scheme.lean, AlgebraicGeometry.Proj.
[relation] existing_definition_reuse
[status] definition
[scope] Uses the existing Proj topology and structure sheaf. No analytic projectivization or assumed scheme structure is introduced.
-/
def projectiveSpace (n : ℕ) : Scheme.{0} :=
  Proj (projectiveSpaceGrading n)

/-- The actual coefficient homomorphism into the degree-zero subring.

[source] Stacks01ND
[locator] Definition 27.13.2, projective space over an affine coefficient base.
[relation] coefficient_map_implementation
[source] Mathlib401d
[locator] Mathlib/RingTheory/MvPolynomial/Homogeneous.lean, isHomogeneous_C; MvPolynomial.C.
[relation] existing_definition_reuse
[status] definition
[scope] Subtype membership and all ring-homomorphism laws are supplied. This extends ProjectiveLineCoordinateStatements.homogeneousConstant to n+1 homogeneous coordinates.
-/
def projectiveHomogeneousConstant (n : ℕ) : ℂ →+* projectiveSpaceGrading n 0 where
  toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin (n + 1)) c⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (MvPolynomial.C : ℂ →+* MvPolynomial (Fin (n + 1)) ℂ)
  map_mul' a b := by
    apply Subtype.ext
    exact map_mul (MvPolynomial.C : ℂ →+* MvPolynomial (Fin (n + 1)) ℂ) a b
  map_zero' := by
    apply Subtype.ext
    exact map_zero (MvPolynomial.C : ℂ →+* MvPolynomial (Fin (n + 1)) ℂ)
  map_add' a b := by
    apply Subtype.ext
    exact map_add (MvPolynomial.C : ℂ →+* MvPolynomial (Fin (n + 1)) ℂ) a b

/-- The specified coefficient map identifies C with the degree-zero ring.

[source] Mathlib401d
[locator] Mathlib/RingTheory/MvPolynomial/Homogeneous.lean, IsHomogeneous, homogeneousSubmodule and MvPolynomial.C.
[relation] derived_degree_zero_coefficient_identification_target
[status] statement
[scope] Bijectivity concerns the fixed map above. It is not an input to the structure-map constructor, which only needs the forward coefficient homomorphism.
-/
def projectiveHomogeneousConstantBijectiveStatement (n : ℕ) : Prop :=
  Function.Bijective (projectiveHomogeneousConstant n)

/-- The actual structure morphism of projective space over C.

[source] Stacks01ND
[locator] Definition 27.13.2, the structure morphism over the coefficient base.
[relation] complex_base_structure_map
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean, Proj.toSpecZero; Scheme.Spec.map and CommRingCat.ofHom.
[relation] actual_morphism_composition
[status] definition
[scope] The first map lands in the spectrum of degree zero. Contravariant Spec.map of the explicit coefficient map then lands in Spec C. No chosen inverse is hidden.
-/
def projectiveSpaceStructureMap (n : ℕ) :
    projectiveSpace n ⟶ Spec (CommRingCat.of ℂ) :=
  Proj.toSpecZero (projectiveSpaceGrading n) ≫
    Spec.map (CommRingCat.ofHom (projectiveHomogeneousConstant n))

/-- A standard homogeneous-coordinate open of the actual projective scheme.

[source] Stacks01NG
[locator] Lemma 27.13.3, the standard opens of projective space.
[relation] complex_base_specialization
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean, Proj.basicOpen.
[relation] existing_definition_reuse
[status] definition
[scope] This is D_+(X_i) inside the actual Proj scheme.
-/
def projectiveStandardChart (n : ℕ) (i : Fin (n + 1)) : (projectiveSpace n).Opens :=
  Proj.basicOpen (projectiveSpaceGrading n) (MvPolynomial.X i)

/-- The actual standard chart is isomorphic to the spectrum of its homogeneous localization.

[source] Stacks01NG
[locator] Lemma 27.13.3, standard chart construction.
[relation] homogeneous_localization_chart_implementation
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean, Proj.basicOpenIsoSpec; MvPolynomial.isHomogeneous_X.
[relation] existing_theorem_reuse
[status] definition
[scope] Supplies a genuine scheme isomorphism. Identification of this localization with an n-variable polynomial ring is not assumed.
-/
def projectiveStandardChartIsoSpec (n : ℕ) (i : Fin (n + 1)) :
    (projectiveStandardChart n i).toScheme ≅ Spec (CommRingCat.of
      (HomogeneousLocalization.Away (projectiveSpaceGrading n) (MvPolynomial.X i))) :=
  Proj.basicOpenIsoSpec (projectiveSpaceGrading n) (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X ℂ i) (by decide)

/-- The specified standard opens cover the constructed projective space.

[source] Stacks01NG
[locator] Lemma 27.13.3.
[relation] complex_base_specialization_target
[status] statement
[scope] Includes n=0. The target concerns the constructed opens and does not accept an externally supplied cover.
-/
def projectiveStandardCoverStatement (n : ℕ) : Prop :=
  ∀ x : projectiveSpace n, ∃ i : Fin (n + 1), x ∈ projectiveStandardChart n i

/-- The specified projective-space structure morphism is proper.

[source] Stacks01W7
[locator] Lemma 29.44.5, including the projective-space case in its proof.
[relation] complex_projective_space_specialization
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Morphisms/Proper.lean, IsProper.
[relation] existing_definition_reuse
[status] statement
[scope] Uses actual IsProper, including finite type, separatedness and universal closedness. This declaration does not install a properness instance.
-/
def projectiveSpaceProperStatement (n : ℕ) : Prop :=
  IsProper (projectiveSpaceStructureMap n)

section Complex

variable (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of ℂ))

/-- Projectivity over C expressed by an actual closed projective-space embedding.

[source] Stacks01W7
[locator] Definition 29.44.1(2), H-projective morphisms.
[relation] definition_implementation_over_complex_numbers
[source] Stacks0B45
[locator] Lemma 37.50.1(1)-(2).
[relation] projective_H_projective_equivalence_over_an_ample_base
[status] definition
[scope] The finite-dimensional target, actual morphism, closed-immersion property and exact equality over Spec C are explicit. No convention equivalence over arbitrary bases is asserted.
-/
def ProjectiveOverComplex : Prop :=
  ∃ (m : ℕ) (i : X ⟶ projectiveSpace m),
    IsClosedImmersion i ∧ i ≫ projectiveSpaceStructureMap m = f

/-- An actual closed projective embedding makes the specified structure morphism proper.

[source] Stacks01W7
[locator] Lemmas 29.44.3 and 29.44.5.
[relation] complex_base_specialization_target
[status] statement
[scope] Properness is a conclusion and is not already built into ProjectiveOverComplex.
-/
def projectiveImpliesProperStatement : Prop :=
  ProjectiveOverComplex X f → IsProper f

/-- The projective structure morphism is of finite type.

[source] Stacks01W7
[locator] Lemma 29.44.5 and its finite-type argument.
[relation] finite_type_consequence_target
[source] Mathlib401d
[locator] AlgebraicGeometry.LocallyOfFiniteType and AlgebraicGeometry.QuasiCompact.
[relation] existing_definition_reuse
[status] statement
[scope] Finite type is expressed by locally of finite type and quasicompactness, as in FanSchemeStatements.fanFiniteTypeStatement. Compactness alone is not a substitute.
-/
def projectiveImpliesFiniteTypeStatement : Prop :=
  ProjectiveOverComplex X f → LocallyOfFiniteType f ∧ QuasiCompact f

/-- A projective complex scheme has an actual ample invertible sheaf.

[source] Stacks0B45
[locator] Lemma 37.50.1(2) implies (5).
[relation] affine_complex_base_specialization_target
[source] Stacks01PS
[locator] Definition 28.27.1.
[relation] actual_tensor_ample_formulation
[status] statement
[scope] The witness is an actual object of X.Modules. TensorAmple uses actual positive tensor powers and affine nonvanishing neighborhoods.
-/
def projectiveHasAmpleSheafStatement : Prop :=
  ProjectiveOverComplex X f → ∃ L : X.Modules, TensorAmple X L

/-- Properness and an actual ample invertible sheaf supply a closed projective embedding over C.

[source] Stacks0B45
[locator] Lemma 37.50.1(5) implies (2).
[relation] affine_complex_base_specialization_target
[source] Stacks01PS
[locator] Definition 28.27.1.
[relation] actual_tensor_ample_formulation
[status] statement
[scope] Spec C has an ample structure sheaf. IsProper f already includes finite type. The conclusion retains the specified morphism f in the factorization.
-/
def properAmpleImpliesProjectiveStatement : Prop :=
  (IsProper f ∧ ∃ L : X.Modules, TensorAmple X L) → ProjectiveOverComplex X f

/-- The actual projective and proper-ample conditions agree over C.

[source] Stacks0B45
[locator] Lemma 37.50.1(2),(5).
[relation] affine_complex_base_specialization_target
[source] Stacks01PS
[locator] Definition 28.27.1.
[relation] actual_tensor_ample_formulation
[status] statement
[scope] Neither direction is assumed. Smoothness and integrality are unnecessary here; the equivalence is not generalized to an arbitrary base scheme.
-/
def projectiveProperAmpleComparisonStatement : Prop :=
  ProjectiveOverComplex X f ↔ IsProper f ∧ ∃ L : X.Modules, TensorAmple X L

variable (n : ℕ) [SmoothOfRelativeDimension n f]

/-- The actual relative top-form sheaf of the smooth morphism is invertible.

[source] Stacks02G1
[locator] Lemma 29.35.12, finite local freeness of smooth differentials.
[relation] smooth_differential_input
[source] Stacks0B37
[locator] Section 17.26, determinant of a finite locally free sheaf.
[relation] smooth_top_exterior_consequence_target
[source] Stacks0B8M
[locator] Lemma 17.25.4, locally rank-one characterization on a scheme.
[relation] over_site_invertibility_formulation
[status] statement
[scope] The canonical sheaf is already constructed as an exterior sheaf. This supplies local rank one for the actual over-site predicate, without assuming it in the constructor.
-/
def smoothCanonicalInvertibleStatement : Prop :=
  IsInvertibleSheaf X (smoothRelativeCanonicalSheaf f n)

/-- An actual invertible sheaf is anticanonical when it is a tensor inverse of the actual canonical sheaf.

[source] CLS2011
[locator] Definition 8.3.1 and the smooth-case discussion, p.379; Theorem 8.2.3, pp.366-367.
[relation] smooth_anticanonical_invertible_sheaf_formulation
[source] Stacks01CT
[locator] Lemma 17.25.5, tensor inverses of invertible sheaves.
[relation] actual_tensor_inverse_formulation
[status] definition
[scope] Uses the actual sheafification-based tensor product and actual structure-module sheaf. No abstract inverse operation or chosen Cartier representative is built into the predicate.
-/
def IsAnticanonicalSheaf (L : X.Modules) : Prop :=
  IsInvertibleSheaf X L ∧
    Nonempty (tensorSheaf X L (smoothRelativeCanonicalSheaf f n) ≅
      SheafOfModules.unit X.ringCatSheaf)

/-- A smooth canonical invertible sheaf has an actual anticanonical tensor inverse.

[source] Stacks01CT
[locator] Lemma 17.25.5, existence of an inverse invertible sheaf.
[relation] derived_smooth_canonical_inverse_target
[source] Stacks0B37
[locator] Section 17.26, determinant invertibility.
[relation] smooth_canonical_input
[status] statement
[scope] The inverse is an actual X.Modules object. Projectivity, properness, integrality and ampleness are unnecessary for this existence target.
-/
def anticanonicalSheafExistenceStatement : Prop :=
  ∃ L : X.Modules, IsAnticanonicalSheaf X f n L

/-- Any two actual anticanonical tensor inverses are isomorphic as sheaves.

[source] Stacks01CT
[locator] Lemma 17.25.5, inverse invertible sheaves.
[relation] derived_uniqueness_of_tensor_inverse_isomorphism_class
[status] statement
[scope] Only the existence of an isomorphism is asserted. The isomorphism itself is not claimed unique, since scalar automorphisms need not be trivial.
-/
def anticanonicalSheafUniquenessStatement (L M : X.Modules) : Prop :=
  IsAnticanonicalSheaf X f n L → IsAnticanonicalSheaf X f n M → Nonempty (L ≅ M)

/-- The ordinary smooth integral projective Fano condition with actual tensor ampleness.

[source] CLS2011
[locator] Definition 8.3.1 and the smooth-case and projectivity discussion, p.379.
[relation] smooth_integral_projective_Fano_definition
[source] Stacks01W7
[locator] Definition 29.44.1(2).
[relation] actual_projective_embedding_formulation
[source] Stacks01PS
[locator] Definition 28.27.1.
[relation] actual_tensor_ample_formulation
[status] definition
[scope] Integrality and SmoothOfRelativeDimension n f are explicit Mathlib hypotheses. The canonical inverse and its ampleness are concrete predicates. Effectivity is not included or inferred.
-/
def IsProjectiveFano [IsIntegral X] : Prop :=
  ProjectiveOverComplex X f ∧
    ∃ L : X.Modules, IsAnticanonicalSheaf X f n L ∧ TensorAmple X L

variable [IsIntegral X]

/-- The Cartier sign convention agrees with the actual tensor-inverse anticanonical condition.

[source] CLS2011
[locator] Proposition 6.0.22, p.256; Definition 8.3.1, p.379.
[relation] derived_smooth_integral_Cartier_tensor_comparison
[source] Stacks01CT
[locator] Lemma 17.25.5, tensor inverses.
[relation] invertible_sheaf_inverse_input
[source] ToricContinuation20261128
[locator] Toric/CartierTensorStatements.lean, cartierTensorIsomorphismStatement.
[relation] named_construction_dependency
[source] ToricBaseline20261125
[locator] Toric/FanoPairStatements.lean, IsAnticanonicalDivisor.
[relation] existing_definition_reuse
[status] statement
[scope] The left side uses O(-D) isomorphic to the canonical sheaf; the right side uses O(D) tensor the canonical sheaf isomorphic to O. These comparisons are conclusions, not extra proof inputs.
-/
def anticanonicalDivisorSheafComparisonStatement (D : CartierDivisor X) : Prop :=
  IsAnticanonicalDivisor X f n D ↔ IsAnticanonicalSheaf X f n (cartierSheaf X D)

/-- Every actual anticanonical sheaf on the integral scheme admits an anticanonical Cartier representative.

[source] CLS2011
[locator] Theorem 6.0.20(a), pp.254-255; Proposition 6.0.22, p.256.
[relation] integral_scheme_Cartier_representation_generalization
[source] Stacks02OZ
[locator] Lemma 31.26.4(1), regular meromorphic sections on an integral scheme.
[relation] general_integral_scheme_representation_input
[source] ToricContinuation20261128
[locator] Toric/CartierPicardStatements.lean, cartierSheafRepresentationStatement.
[relation] actual_invertible_sheaf_representation_dependency
[status] statement
[scope] Uses actual CartierDivisor and cartierSheaf objects. No normality, Noetherianity or properness is imposed beyond the smooth integral hypotheses already present.
-/
def anticanonicalSheafCartierRepresentationStatement (L : X.Modules) : Prop :=
  IsAnticanonicalSheaf X f n L →
    ∃ D : CartierDivisor X, IsAnticanonicalDivisor X f n D ∧ Nonempty (cartierSheaf X D ≅ L)

/-- The existing proper Cartier Fano condition agrees with the actual projective tensor-sheaf condition.

[source] CLS2011
[locator] Definition 8.3.1 and its projectivity discussion, p.379.
[relation] smooth_integral_Fano_comparison_target
[source] Stacks0B45
[locator] Lemma 37.50.1(2),(5).
[relation] proper_ample_projectivity_bridge
[source] Stacks01CT
[locator] Lemma 17.25.5, tensor inverses.
[relation] actual_anticanonical_sheaf_comparison
[source] ToricBaseline20261125
[locator] Toric/FanoPairStatements.lean, IsCartierFano.
[relation] existing_definition_reuse
[status] statement
[scope] The projective embedding, Cartier representation and ample comparison are conclusions. This is not a restatement obtained by inserting one Fano condition into the definition of the other.
-/
def cartierFanoProjectiveComparisonStatement : Prop :=
  IsCartierFano X f n ↔ IsProjectiveFano X f n

end Complex

/-- Strict anticanonical support is the usual projective Fano criterion for the actual complete smooth toric scheme.

[source] CLS2011
[locator] Theorem 3.4.1, p.139; Theorem 6.1.14, p.271; Theorem 8.2.3, pp.366-367; Definition 8.3.1, p.379.
[relation] derived_complete_smooth_projective_Fano_criterion
[source] Stacks0B45
[locator] Lemma 37.50.1(2),(5).
[relation] actual_projectivity_bridge
[source] ToricContinuation20261128
[locator] Toric/ToricAmplenessBridgeStatements.lean, toricFanoCriterionStatement.
[relation] named_geometric_dependency
[status] statement
[scope] Uses the actual colimit scheme and base map. Completeness, integrality and actual smooth relative dimension are explicit. No canonical or ample certificate is supplied. Rank zero is allowed.
-/
def toricProjectiveFanoCriterionStatement {n : ℕ} (fan : FiniteRationalFan n)
    (h : HasColimit (chartDiagram ℂ fan))
    [IsIntegral (gluedFanScheme ℂ fan h)]
    [SmoothOfRelativeDimension n (gluedStructureMap ℂ fan h)]
    (R : RayEnumeration fan) : Prop :=
  IsComplete fan →
    (IsProjectiveFano (gluedFanScheme ℂ fan h) (gluedStructureMap ℂ fan h) n ↔
      StrictAnticanonicalSupport fan R)

end Toric.ProjectiveFanoStatements
