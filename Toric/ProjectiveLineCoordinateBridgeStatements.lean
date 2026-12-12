module
public import Toric.ProjectiveLineCoordinateStatements
public import Toric.ProjectiveLineCoordinateDifferentialStatements

/-!
# Connecting the polynomial/Laurent differential model to the homogeneous overlap

The homogeneous overlap is the actual degree-zero localization at X_0 X_1.
The Laurent variable is x = X_0/X_1 and its inverse is y = X_1/X_0.
This file fixes the coefficient algebra explicitly without registering a
global instance, then constructs the relevant algebra and differential maps.

The coordinate inverse relation and Laurent bijectivity remain named proof
obligations. Statements are proposition definitions. The final homogeneous
inverse-differential formula has no inverse-relation proof as a parameter.

DRAFT VALIDATION STATUS: not yet compiled in the pinned Lean 4.36.0-rc2.
-/

@[expose] public noncomputable section
open scoped TensorProduct

namespace Toric.ProjectiveLineCoordinateBridgeStatements

open Toric.ProjectiveLineCoordinateStatements
open Toric.ProjectiveLineCoordinateDifferentialStatements
open Toric.ProjectiveLineLGAlgebraStatements

/-- The fixed complex coefficient algebra of the actual homogeneous overlap.

[source] Stacks01JE
[locator] Example 26.14.4, the coefficient ring of the common Laurent open.
[relation] specified_coefficient_realization
[source] Mathlib401d
[locator] RingHom.toAlgebra.
[relation] existing_algebra_constructor
[source] ToricContinuation20261128
[locator] Toric/ProjectiveLineCoordinateStatements.lean, overlapConstantMap and OverlapRing.
[relation] same_batch_definition_reuse
[status] definition
[scope] This definition is not a global instance. Every use below selects it explicitly with letI.
-/
def overlapAlgebra : Algebra ℂ OverlapRing :=
  overlapConstantMap.toAlgebra

/-- The actual universal differential module of the homogeneous overlap over C.

[source] Stacks00RT
[locator] Lemma 10.131.8(2), differentials under localization.
[relation] homogeneous_overlap_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.
[relation] existing_universal_module
[source] ToricContinuation20261128
[locator] Toric/ProjectiveLineCoordinateStatements.lean, OverlapRing and overlapConstantMap.
[relation] same_batch_definition_reuse
[status] definition
[scope] The algebra parameter is the fixed overlapAlgebra, not an unspecified coefficient action or an LG-potential action.
-/
abbrev HomogeneousDifferentialModule :=
  letI : Algebra ℂ OverlapRing := overlapAlgebra
  KaehlerDifferential ℂ OverlapRing

/-- The specified Laurent evaluation, regarded as a C-algebra homomorphism.

[source] Stacks01JE
[locator] Example 26.14.4, inverse-coordinate overlap identification.
[relation] specified_coefficient_preserving_map
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial.eval₂_C.
[relation] existing_coefficient_compatibility_law
[source] ToricContinuation20261128
[locator] Toric/ProjectiveLineCoordinateStatements.lean, overlapLaurentMap and overlapCoordinateUnit.
[relation] same_batch_definition_reuse
[status] definition
[scope] The explicit h parameter supplies the separately named inverse relation. Only the existing coefficient compatibility law is used to construct the AlgHom structure.
-/
def overlapLaurentAlgHom (h : overlapCoordinateInverseStatement) :
    letI : Algebra ℂ OverlapRing := overlapAlgebra
    LaurentCoordinateAlgebra ℂ →ₐ[ℂ] OverlapRing := by
  letI : Algebra ℂ OverlapRing := overlapAlgebra
  exact {
    overlapLaurentMap h with
    commutes' := fun c =>
      LaurentPolynomial.eval₂_C overlapConstantMap (overlapCoordinateUnit h) c
  }

/-- The differential model's positive chart map is the specified coordinate restriction.

[source] Stacks01JE
[locator] Example 26.14.4, the positive coordinate x on the overlap.
[relation] comparison_of_two_explicit_implementations
[source] ToricContinuation20261128
[locator] Toric/ProjectiveLineCoordinateStatements.lean, polynomialToLaurent; Toric/ProjectiveLineCoordinateDifferentialStatements.lean, xEmbedding.
[relation] same_batch_definition_comparison
[status] statement
[scope] This is an equality of actual ring homomorphisms over the fixed coefficient ring, with i=1 corresponding to x=X_0/X_1.
-/
def xEmbeddingAgreementStatement : Prop :=
  (xEmbedding ℂ).toRingHom = polynomialToLaurent 1

/-- The differential model's inverse chart map is the specified coordinate restriction.

[source] Stacks01JE
[locator] Example 26.14.4, the inverse coordinate y on the overlap.
[relation] comparison_of_two_explicit_implementations
[source] ToricContinuation20261128
[locator] Toric/ProjectiveLineCoordinateStatements.lean, polynomialToLaurent; Toric/ProjectiveLineCoordinateDifferentialStatements.lean, yEmbedding.
[relation] same_batch_definition_comparison
[status] statement
[scope] This is an equality of actual ring homomorphisms over the fixed coefficient ring, with i=0 corresponding to y=X_1/X_0.
-/
def yEmbeddingAgreementStatement : Prop :=
  (yEmbedding ℂ).toRingHom = polynomialToLaurent 0

/-- The specified Laurent algebra map sends x to the actual homogeneous x-coordinate.

[source] Stacks01JE
[locator] Example 26.14.4, identification of the positive overlap coordinate.
[relation] specified_generator_formula
[source] ToricBaseline20261125
[locator] Toric/ProjectiveLineLGAlgebraStatements.lean, coordinate.
[relation] existing_definition_reuse
[source] ToricContinuation20261128
[locator] Toric/ProjectiveLineCoordinateStatements.lean, overlapCoordinate and overlapLaurentMap.
[relation] same_batch_definition_comparison
[status] statement
[scope] The inverse-relation proof is explicit; the formula fixes the image of the actual Laurent generator T 1.
-/
def overlapLaurentAlgHomXStatement (h : overlapCoordinateInverseStatement) : Prop :=
  letI : Algebra ℂ OverlapRing := overlapAlgebra
  overlapLaurentAlgHom h (coordinate ℂ) = overlapCoordinate 1

/-- The specified Laurent algebra map sends y to the actual homogeneous y-coordinate.

[source] Stacks01JE
[locator] Example 26.14.4, identification of the inverse overlap coordinate.
[relation] specified_generator_formula
[source] ToricBaseline20261125
[locator] Toric/ProjectiveLineLGAlgebraStatements.lean, inverseCoordinate.
[relation] existing_definition_reuse
[source] ToricContinuation20261128
[locator] Toric/ProjectiveLineCoordinateStatements.lean, overlapCoordinate and overlapLaurentMap.
[relation] same_batch_definition_comparison
[status] statement
[scope] The inverse-relation proof is explicit; the formula fixes the image of the actual Laurent generator T (-1).
-/
def overlapLaurentAlgHomYStatement (h : overlapCoordinateInverseStatement) : Prop :=
  letI : Algebra ℂ OverlapRing := overlapAlgebra
  overlapLaurentAlgHom h (inverseCoordinate ℂ) = overlapCoordinate 0

/-- The actual differential of X_0/X_1 in the homogeneous overlap ring.

[source] Stacks00RT
[locator] Lemma 10.131.8(2), the universal differential on a localized ring.
[relation] specified_coordinate_differential
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D.
[relation] existing_universal_derivation
[source] ToricContinuation20261128
[locator] Toric/ProjectiveLineCoordinateStatements.lean, overlapCoordinate.
[relation] same_batch_definition_reuse
[status] definition
[scope] This is constructed directly in the homogeneous ring and has no inverse-law or Laurent-bijectivity proof as a parameter.
-/
def homogeneousDx : HomogeneousDifferentialModule := by
  letI : Algebra ℂ OverlapRing := overlapAlgebra
  exact KaehlerDifferential.D ℂ OverlapRing (overlapCoordinate 1)

/-- The actual differential of X_1/X_0 in the homogeneous overlap ring.

[source] Stacks00RT
[locator] Lemma 10.131.8(2), the universal differential on a localized ring.
[relation] specified_coordinate_differential
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D.
[relation] existing_universal_derivation
[source] ToricContinuation20261128
[locator] Toric/ProjectiveLineCoordinateStatements.lean, overlapCoordinate.
[relation] same_batch_definition_reuse
[status] definition
[scope] This is constructed directly in the homogeneous ring and has no inverse-law or Laurent-bijectivity proof as a parameter.
-/
def homogeneousDy : HomogeneousDifferentialModule := by
  letI : Algebra ℂ OverlapRing := overlapAlgebra
  exact KaehlerDifferential.D ℂ OverlapRing (overlapCoordinate 0)

/-- The actual C-linear differential map induced by the specified overlap algebra map.

[source] Stacks00RO
[locator] Lemma 10.131.3, the universal property of the module of differentials.
[relation] functorial_map_and_scalar_extension_from_universal_derivation
[source] Stacks00RT
[locator] Lemma 10.131.8(2), functorial comparison for localized differential modules.
[relation] specified_differential_comparison
[source] ToricBaseline20261125
[locator] Toric/DifferentialStatements.lean, differentialMap.
[relation] existing_map_reuse
[source] ToricContinuation20261128
[locator] Toric/ProjectiveLineCoordinateDifferentialStatements.lean, OverlapDifferentialModule.
[relation] same_batch_definition_reuse
[status] definition
[scope] The target coefficient algebra is explicitly overlapAlgebra. This map is C-linear; extension of scalars is a separate construction below.
-/
def homogeneousDifferentialMap (h : overlapCoordinateInverseStatement) :
    letI : Algebra ℂ OverlapRing := overlapAlgebra
    OverlapDifferentialModule ℂ →ₗ[ℂ] HomogeneousDifferentialModule := by
  letI : Algebra ℂ OverlapRing := overlapAlgebra
  exact Toric.DifferentialStatements.differentialMap (overlapLaurentAlgHom h)

/-- The actual differential comparison sends the model dx to the homogeneous dx.

[source] Stacks00RT
[locator] Lemma 10.131.8(2), compatibility of the canonical differential comparison with derivations.
[relation] specified_differential_generator_formula
[source] ToricContinuation20261128
[locator] Toric/ProjectiveLineCoordinateDifferentialStatements.lean, dx; Toric/ProjectiveLineCoordinateStatements.lean, overlapCoordinate.
[relation] same_batch_definition_comparison
[status] statement
[scope] This is equality in one actual universal differential module, not just equality of abstract ranks.
-/
def homogeneousDifferentialMapDxStatement
    (h : overlapCoordinateInverseStatement) : Prop :=
  letI : Algebra ℂ OverlapRing := overlapAlgebra
  homogeneousDifferentialMap h (dx ℂ) = homogeneousDx

/-- The actual differential comparison sends the model dy to the homogeneous dy.

[source] Stacks00RT
[locator] Lemma 10.131.8(2), compatibility of the canonical differential comparison with derivations.
[relation] specified_differential_generator_formula
[source] ToricContinuation20261128
[locator] Toric/ProjectiveLineCoordinateDifferentialStatements.lean, dy; Toric/ProjectiveLineCoordinateStatements.lean, overlapCoordinate.
[relation] same_batch_definition_comparison
[status] statement
[scope] This is equality in one actual universal differential module, fixing the inverse-coordinate convention.
-/
def homogeneousDifferentialMapDyStatement
    (h : overlapCoordinateInverseStatement) : Prop :=
  letI : Algebra ℂ OverlapRing := overlapAlgebra
  homogeneousDifferentialMap h (dy ℂ) = homogeneousDy

/-- The actual extension-of-scalars comparison from the Laurent differential module.

[source] Stacks00RO
[locator] Lemma 10.131.3, the universal property of the module of differentials.
[relation] functorial_map_and_scalar_extension_from_universal_derivation
[source] Stacks00RT
[locator] Lemma 10.131.8(2), scalar extension in the canonical differential comparison.
[relation] specified_base_change_map
[source] ToricBaseline20261125
[locator] Toric/DifferentialStatements.lean, differentialBaseChange.
[relation] existing_map_reuse
[source] ToricContinuation20261128
[locator] Toric/ProjectiveLineCoordinateDifferentialStatements.lean, OverlapDifferentialModule.
[relation] same_batch_definition_reuse
[status] definition
[scope] Both the C-algebra and the Laurent-algebra action on OverlapRing are selected explicitly. The map is constructed before any bijectivity assumption is supplied.
-/
def homogeneousDifferentialBaseChange (h : overlapCoordinateInverseStatement) :
    letI : Algebra ℂ OverlapRing := overlapAlgebra
    letI : Algebra (LaurentCoordinateAlgebra ℂ) OverlapRing :=
      (overlapLaurentAlgHom h).toRingHom.toAlgebra
    OverlapRing ⊗[LaurentCoordinateAlgebra ℂ] OverlapDifferentialModule ℂ
      →ₗ[OverlapRing] HomogeneousDifferentialModule := by
  letI : Algebra ℂ OverlapRing := overlapAlgebra
  letI : Algebra (LaurentCoordinateAlgebra ℂ) OverlapRing :=
    (overlapLaurentAlgHom h).toRingHom.toAlgebra
  exact Toric.DifferentialStatements.differentialBaseChange (overlapLaurentAlgHom h)

/-- The specified differential base-change map is bijective when the Laurent comparison is bijective.

[source] Stacks00RT
[locator] Lemma 10.131.8(2), specialized to the stated coordinate-ring identification.
[relation] isomorphism_specialization_of_differential_comparison
[source] ToricContinuation20261128
[locator] Toric/ProjectiveLineCoordinateStatements.lean, overlapLaurentBijectiveStatement.
[relation] same_batch_named_hypothesis_reuse
[status] statement
[scope] The inverse relation h and ring-map bijectivity hb are explicit hypotheses. This target does not silently assert either hypothesis and does not claim bijectivity for arbitrary algebra maps.
-/
def homogeneousDifferentialBaseChangeBijectiveStatement
    (h : overlapCoordinateInverseStatement)
    (_hb : overlapLaurentBijectiveStatement h) : Prop :=
  Function.Bijective (homogeneousDifferentialBaseChange h)

/-- The actual homogeneous chart coordinates satisfy the inverse differential formula.

[source] Stacks01JE
[locator] Example 26.14.4, the transition y=x inverse.
[relation] actual_homogeneous_coordinate_specialization
[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] derived_inverse_coordinate_differential
[source] ToricContinuation20261128
[locator] Toric/ProjectiveLineCoordinateStatements.lean, overlapCoordinate; Toric/ProjectiveLineCoordinateDifferentialStatements.lean, inverseDifferentialStatement.
[relation] same_batch_explicit_model_comparison
[status] statement
[scope] No inverse-law proof or Laurent-bijectivity proof is an input. The conclusion concerns directly defined homogeneousDx and homogeneousDy, and keeps the minus sign.
-/
def homogeneousInverseDifferentialStatement : Prop :=
  letI : Algebra ℂ OverlapRing := overlapAlgebra
  homogeneousDy = -(overlapCoordinate 0 ^ 2) • homogeneousDx

end Toric.ProjectiveLineCoordinateBridgeStatements

