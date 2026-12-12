module
public import Toric.DifferentialStatements
public import Toric.ProjectiveLineLGAlgebraStatements
public import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Specified differential transitions on the two affine charts of P¹

The existing project uses x = X₀/X₁ on D₊(X₁) and y = X₁/X₀ on
D₊(X₀). The Laurent variable is x and y = x⁻¹. This module reuses the
existing Laurent algebra and the existing differential maps.

All declarations ending in Statement are proposition definitions, not proofs.
The coefficient ring is arbitrary and may have positive characteristic.
The differential transition is -x⁻², including its minus sign.

This module is a continuation draft pending the pinned Lean 4.36.0-rc2
typecheck. It does not assert that a global canonical-sheaf comparison
has been constructed or proved.
-/

@[expose] public noncomputable section
open scoped Polynomial TensorProduct
open Toric.ProjectiveLineLGAlgebraStatements

namespace Toric.ProjectiveLineCoordinateDifferentialStatements

universe u v
variable (k : Type u) [CommRing k]

/-- The existing Kahler module of one polynomial coordinate.

[source] Stacks00RX
[locator] Lemma 10.131.14, statement and proof: the polynomial differential basis.
[relation] one_variable_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Polynomial.lean, KaehlerDifferential.polynomialEquiv and polynomialEquiv_symm.
[relation] existing_definition_reuse
[status] definition
[scope] This is the actual universal differential module over k, not a free module declared to represent it.
-/
abbrev PolynomialDifferentialModule := KaehlerDifferential k (Polynomial k)

/-- The existing Kahler module of the Laurent overlap algebra.

[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] coordinate_localization_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D.
[relation] existing_definition_reuse
[source] ToricBaseline20261125
[locator] Toric/DifferentialStatements.lean, differentialMap and differentialBaseChange; Toric/ProjectiveLineLGAlgebraStatements.lean, LaurentCoordinateAlgebra, coordinate and inverseCoordinate.
[relation] existing_local_formalization_reuse
[status] definition
[scope] The existing LaurentCoordinateAlgebra is reused with its standard k-algebra structure; no LG potential-relative structure is selected.
-/
abbrev OverlapDifferentialModule := KaehlerDifferential k (LaurentCoordinateAlgebra k)

/-- The polynomial differential frame supplied by the proved Mathlib equivalence.

[source] Stacks00RX
[locator] Lemma 10.131.14, statement and proof: the polynomial differential basis.
[relation] one_variable_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Polynomial.lean, KaehlerDifferential.polynomialEquiv and polynomialEquiv_symm.
[relation] existing_definition_reuse
[status] definition
[scope] The inverse of polynomialEquiv sends a polynomial a to a dX. This reuses an existing equivalence without adding a freeness assumption.
-/
def polynomialFrame : Polynomial k ≃ₗ[Polynomial k] PolynomialDifferentialModule k :=
  (KaehlerDifferential.polynomialEquiv k).symm

/-- The actual differential of x on the Laurent overlap.

[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] coordinate_localization_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D.
[relation] existing_definition_reuse
[source] ToricBaseline20261125
[locator] Toric/DifferentialStatements.lean, differentialMap and differentialBaseChange; Toric/ProjectiveLineLGAlgebraStatements.lean, LaurentCoordinateAlgebra, coordinate and inverseCoordinate.
[relation] existing_local_formalization_reuse
[status] definition
[scope] x is the existing coordinate T 1, corresponding to X0/X1 on the chart D+(X1).
-/
def dx : OverlapDifferentialModule k :=
  KaehlerDifferential.D k (LaurentCoordinateAlgebra k) (coordinate k)

/-- The actual differential of y on the Laurent overlap.

[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] coordinate_localization_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D.
[relation] existing_definition_reuse
[source] ToricBaseline20261125
[locator] Toric/DifferentialStatements.lean, differentialMap and differentialBaseChange; Toric/ProjectiveLineLGAlgebraStatements.lean, LaurentCoordinateAlgebra, coordinate and inverseCoordinate.
[relation] existing_local_formalization_reuse
[status] definition
[scope] y is the existing inverseCoordinate T (-1), corresponding to X1/X0 on D+(X0).
-/
def dy : OverlapDifferentialModule k :=
  KaehlerDifferential.D k (LaurentCoordinateAlgebra k) (inverseCoordinate k)

/-- The actual logarithmic differential x inverse times dx.

[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] coordinate_localization_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D.
[relation] existing_definition_reuse
[source] ToricBaseline20261125
[locator] Toric/DifferentialStatements.lean, differentialMap and differentialBaseChange; Toric/ProjectiveLineLGAlgebraStatements.lean, LaurentCoordinateAlgebra, coordinate and inverseCoordinate.
[relation] existing_local_formalization_reuse
[status] definition
[scope] Defined as an element of the actual Laurent Kahler module; its basis property is a separate target.
-/
def dlogX : OverlapDifferentialModule k := inverseCoordinate k • dx k

/-- The actual logarithmic differential y inverse times dy.

[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] coordinate_localization_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D.
[relation] existing_definition_reuse
[source] ToricBaseline20261125
[locator] Toric/DifferentialStatements.lean, differentialMap and differentialBaseChange; Toric/ProjectiveLineLGAlgebraStatements.lean, LaurentCoordinateAlgebra, coordinate and inverseCoordinate.
[relation] existing_local_formalization_reuse
[status] definition
[scope] The inverse of y is x. The sign comparison with dlogX is not built into this definition.
-/
def dlogY : OverlapDifferentialModule k := coordinate k • dy k

/-- The specified Laurent-linear map a maps to a dx.

[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] coordinate_localization_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D.
[relation] existing_definition_reuse
[source] ToricBaseline20261125
[locator] Toric/DifferentialStatements.lean, differentialMap and differentialBaseChange; Toric/ProjectiveLineLGAlgebraStatements.lean, LaurentCoordinateAlgebra, coordinate and inverseCoordinate.
[relation] existing_local_formalization_reuse
[status] definition
[scope] The map is constructed by LinearMap.toSpanSingleton. Bijectivity is a separate proposition, so no frame hypothesis is hidden.
-/
def xFrame : LaurentCoordinateAlgebra k →ₗ[LaurentCoordinateAlgebra k]
    OverlapDifferentialModule k :=
  LinearMap.toSpanSingleton _ _ (dx k)

/-- The specified Laurent-linear map a maps to a dy.

[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] coordinate_localization_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D.
[relation] existing_definition_reuse
[source] ToricBaseline20261125
[locator] Toric/DifferentialStatements.lean, differentialMap and differentialBaseChange; Toric/ProjectiveLineLGAlgebraStatements.lean, LaurentCoordinateAlgebra, coordinate and inverseCoordinate.
[relation] existing_local_formalization_reuse
[status] definition
[scope] The map is constructed by LinearMap.toSpanSingleton. Bijectivity is a separate proposition, so no frame hypothesis is hidden.
-/
def yFrame : LaurentCoordinateAlgebra k →ₗ[LaurentCoordinateAlgebra k]
    OverlapDifferentialModule k :=
  LinearMap.toSpanSingleton _ _ (dy k)

/-- The specified Laurent-linear map a maps to a dlog(x).

[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] coordinate_localization_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D.
[relation] existing_definition_reuse
[source] ToricBaseline20261125
[locator] Toric/DifferentialStatements.lean, differentialMap and differentialBaseChange; Toric/ProjectiveLineLGAlgebraStatements.lean, LaurentCoordinateAlgebra, coordinate and inverseCoordinate.
[relation] existing_local_formalization_reuse
[status] definition
[scope] The map is constructed by LinearMap.toSpanSingleton. Bijectivity is a separate proposition, so no frame hypothesis is hidden.
-/
def logFrame : LaurentCoordinateAlgebra k →ₗ[LaurentCoordinateAlgebra k]
    OverlapDifferentialModule k :=
  LinearMap.toSpanSingleton _ _ (dlogX k)

/-- The existing positive polynomial-to-Laurent embedding.

[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, Polynomial.toLaurentAlg, LaurentPolynomial.T and LaurentPolynomial.isLocalization.
[relation] existing_definition_reuse
[source] Stacks01JE
[locator] Example 26.14.4, the two affine charts and the transition y maps to 1/x.
[relation] affine_overlap_model
[status] definition
[scope] Reuses Polynomial.toLaurentAlg with X mapped to x and coefficients fixed.
-/
def xEmbedding : Polynomial k →ₐ[k] LaurentCoordinateAlgebra k :=
  Polynomial.toLaurentAlg

/-- The inverse-coordinate polynomial-to-Laurent map.

[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, Polynomial.toLaurentAlg, LaurentPolynomial.T and LaurentPolynomial.isLocalization.
[relation] existing_definition_reuse
[source] Stacks01JE
[locator] Example 26.14.4, the two affine charts and the transition y maps to 1/x.
[relation] affine_overlap_model
[status] definition
[scope] Polynomial X is mapped to y=x inverse. The map is an actual k-algebra homomorphism.
-/
def yEmbedding : Polynomial k →ₐ[k] LaurentCoordinateAlgebra k :=
  Polynomial.aeval (inverseCoordinate k)

/-- The existing differential map for a specified chart embedding.

[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] coordinate_localization_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D.
[relation] existing_definition_reuse
[source] ToricBaseline20261125
[locator] Toric/DifferentialStatements.lean, differentialMap and differentialBaseChange; Toric/ProjectiveLineLGAlgebraStatements.lean, LaurentCoordinateAlgebra, coordinate and inverseCoordinate.
[relation] existing_local_formalization_reuse
[status] definition
[scope] This map is k-linear. The accompanying differentialBaseChange target uses extension of scalars and is the relevant localization isomorphism.
-/
def xDifferentialRestriction : PolynomialDifferentialModule k →ₗ[k]
    OverlapDifferentialModule k :=
  Toric.DifferentialStatements.differentialMap (xEmbedding k)

/-- The existing differential map for a specified chart embedding.

[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] coordinate_localization_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D.
[relation] existing_definition_reuse
[source] ToricBaseline20261125
[locator] Toric/DifferentialStatements.lean, differentialMap and differentialBaseChange; Toric/ProjectiveLineLGAlgebraStatements.lean, LaurentCoordinateAlgebra, coordinate and inverseCoordinate.
[relation] existing_local_formalization_reuse
[status] definition
[scope] This map is k-linear. The accompanying differentialBaseChange target uses extension of scalars and is the relevant localization isomorphism.
-/
def yDifferentialRestriction : PolynomialDifferentialModule k →ₗ[k]
    OverlapDifferentialModule k :=
  Toric.DifferentialStatements.differentialMap (yEmbedding k)

/-- Differentials commute with localization for the specified chart map.

[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] coordinate_localization_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D.
[relation] existing_definition_reuse
[source] ToricBaseline20261125
[locator] Toric/DifferentialStatements.lean, differentialMap and differentialBaseChange; Toric/ProjectiveLineLGAlgebraStatements.lean, LaurentCoordinateAlgebra, coordinate and inverseCoordinate.
[relation] existing_local_formalization_reuse
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, Polynomial.toLaurentAlg, LaurentPolynomial.T and LaurentPolynomial.isLocalization.
[relation] existing_definition_reuse
[status] statement
[scope] The target is bijectivity of the existing concrete differentialBaseChange map. It does not assert bijectivity of the unextended k-linear restriction map.
-/
def xDifferentialLocalizationStatement : Prop :=
  Function.Bijective (Toric.DifferentialStatements.differentialBaseChange (xEmbedding k))

/-- Differentials commute with localization for the specified chart map.

[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] coordinate_localization_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D.
[relation] existing_definition_reuse
[source] ToricBaseline20261125
[locator] Toric/DifferentialStatements.lean, differentialMap and differentialBaseChange; Toric/ProjectiveLineLGAlgebraStatements.lean, LaurentCoordinateAlgebra, coordinate and inverseCoordinate.
[relation] existing_local_formalization_reuse
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, Polynomial.toLaurentAlg, LaurentPolynomial.T and LaurentPolynomial.isLocalization.
[relation] existing_definition_reuse
[status] statement
[scope] The target is bijectivity of the existing concrete differentialBaseChange map. It does not assert bijectivity of the unextended k-linear restriction map.
-/
def yDifferentialLocalizationStatement : Prop :=
  Function.Bijective (Toric.DifferentialStatements.differentialBaseChange (yEmbedding k))

/-- The specified differential restriction sends dX to the chosen coordinate differential.

[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] coordinate_localization_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D.
[relation] existing_definition_reuse
[source] ToricBaseline20261125
[locator] Toric/DifferentialStatements.lean, differentialMap and differentialBaseChange; Toric/ProjectiveLineLGAlgebraStatements.lean, LaurentCoordinateAlgebra, coordinate and inverseCoordinate.
[relation] existing_local_formalization_reuse
[status] statement
[scope] This formula identifies the actual universal-derivation maps, not just abstract isomorphic modules.
-/
def xRestrictionGeneratorStatement : Prop :=
  xDifferentialRestriction k (KaehlerDifferential.D k (Polynomial k) Polynomial.X) = dx k

/-- The specified differential restriction sends dX to the chosen coordinate differential.

[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] coordinate_localization_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D.
[relation] existing_definition_reuse
[source] ToricBaseline20261125
[locator] Toric/DifferentialStatements.lean, differentialMap and differentialBaseChange; Toric/ProjectiveLineLGAlgebraStatements.lean, LaurentCoordinateAlgebra, coordinate and inverseCoordinate.
[relation] existing_local_formalization_reuse
[status] statement
[scope] This formula identifies the actual universal-derivation maps, not just abstract isomorphic modules.
-/
def yRestrictionGeneratorStatement : Prop :=
  yDifferentialRestriction k (KaehlerDifferential.D k (Polynomial k) Polynomial.X) = dy k

/-- The coordinate transition dy equals minus x inverse squared times dx.

[source] Stacks01JE
[locator] Example 26.14.4, the two affine charts and the transition y maps to 1/x.
[relation] specified_coordinate_convention
[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] derived_coordinate_transition
[status] statement
[scope] For every commutative coefficient ring, including characteristic two. The minus sign is part of the formula.
-/
def inverseDifferentialStatement : Prop :=
  dy k = -(inverseCoordinate k ^ 2) • dx k

/-- The reverse coordinate transition dx equals minus y inverse squared times dy.

[source] Stacks01JE
[locator] Example 26.14.4, the two affine charts and the transition y maps to 1/x.
[relation] specified_coordinate_convention
[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] derived_coordinate_transition
[status] statement
[scope] Uses y inverse equal to x and states the reverse overlap formula independently.
-/
def reverseDifferentialStatement : Prop :=
  dx k = -(coordinate k ^ 2) • dy k

/-- Logarithmic differentials change sign under inversion.

[source] Stacks01JE
[locator] Example 26.14.4, the two affine charts and the transition y maps to 1/x.
[relation] specified_coordinate_convention
[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] derived_coordinate_transition
[status] statement
[scope] This is a statement about the two defined elements of one actual differential module.
-/
def dlogInversionStatement : Prop := dlogY k = -dlogX k

/-- The specified coordinate differential map is a rank-one frame.

[source] Stacks00RX
[locator] Lemma 10.131.14, statement and proof: the polynomial differential basis.
[relation] one_variable_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Polynomial.lean, KaehlerDifferential.polynomialEquiv and polynomialEquiv_symm.
[relation] existing_definition_reuse
[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] coordinate_localization_specialization
[status] statement
[scope] This states bijectivity of the fixed span map, with no freeness or frame assumption supplied as input. It is the one-coordinate localization of the polynomial differential basis.
-/
def xFrameBijectiveStatement : Prop := Function.Bijective (xFrame k)

/-- The specified coordinate differential map is a rank-one frame.

[source] Stacks00RX
[locator] Lemma 10.131.14, statement and proof: the polynomial differential basis.
[relation] one_variable_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Polynomial.lean, KaehlerDifferential.polynomialEquiv and polynomialEquiv_symm.
[relation] existing_definition_reuse
[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] coordinate_localization_specialization
[status] statement
[scope] This states bijectivity of the fixed span map, with no freeness or frame assumption supplied as input. It is the one-coordinate localization of the polynomial differential basis.
-/
def yFrameBijectiveStatement : Prop := Function.Bijective (yFrame k)

/-- The specified coordinate differential map is a rank-one frame.

[source] Stacks00RX
[locator] Lemma 10.131.14, statement and proof: the polynomial differential basis.
[relation] one_variable_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Polynomial.lean, KaehlerDifferential.polynomialEquiv and polynomialEquiv_symm.
[relation] existing_definition_reuse
[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] coordinate_localization_specialization
[status] statement
[scope] This states bijectivity of the fixed span map, with no freeness or frame assumption supplied as input. It is the one-coordinate localization of the polynomial differential basis.
-/
def logFrameBijectiveStatement : Prop := Function.Bijective (logFrame k)

/-- The differential transition coefficient from dy to dx.

[source] Stacks01JE
[locator] Example 26.14.4, the two affine charts and the transition y maps to 1/x.
[relation] specified_coordinate_convention
[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] derived_coordinate_transition
[status] definition
[scope] It is minus y squared, not the unsigned transition of a selected Serre-twist trivialization.
-/
def transitionCoefficient : LaurentCoordinateAlgebra k := -(inverseCoordinate k ^ 2)

/-- The reverse differential transition coefficient.

[source] Stacks01JE
[locator] Example 26.14.4, the two affine charts and the transition y maps to 1/x.
[relation] specified_coordinate_convention
[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] derived_coordinate_transition
[status] definition
[scope] It is minus x squared and is intended as the inverse of transitionCoefficient; that assertion is stated separately.
-/
def reverseTransitionCoefficient : LaurentCoordinateAlgebra k := -(coordinate k ^ 2)

/-- The differential transition coefficient is a unit.

[source] Stacks01JE
[locator] Example 26.14.4, the two affine charts and the transition y maps to 1/x.
[relation] specified_coordinate_convention
[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] derived_coordinate_transition
[status] statement
[scope] This is a named well-definedness obligation for using the coefficient as a gluing automorphism.
-/
def transitionUnitStatement : Prop := IsUnit (transitionCoefficient k)

/-- The two explicitly specified transition coefficients are mutually inverse.

[source] Stacks01JE
[locator] Example 26.14.4, the two affine charts and the transition y maps to 1/x.
[relation] specified_coordinate_convention
[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] derived_coordinate_transition
[status] statement
[scope] Both equations are recorded in the actual Laurent algebra and require no characteristic-zero hypothesis.
-/
def transitionInverseStatement : Prop :=
  transitionCoefficient k * reverseTransitionCoefficient k = 1 ∧
    reverseTransitionCoefficient k * transitionCoefficient k = 1

/-- The actual Laurent-linear multiplication map for a transition coefficient.

[source] Stacks01JE
[locator] Example 26.14.4, the two affine charts and the transition y maps to 1/x.
[relation] specified_coordinate_convention
[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] derived_coordinate_transition
[status] definition
[scope] No inverse or unit structure is assumed in constructing this linear map; invertibility is a separate target.
-/
def transitionMap : LaurentCoordinateAlgebra k →ₗ[LaurentCoordinateAlgebra k]
    LaurentCoordinateAlgebra k :=
  LinearMap.toSpanSingleton _ _ (transitionCoefficient k)

/-- The actual Laurent-linear multiplication map for a transition coefficient.

[source] Stacks01JE
[locator] Example 26.14.4, the two affine charts and the transition y maps to 1/x.
[relation] specified_coordinate_convention
[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] derived_coordinate_transition
[status] definition
[scope] No inverse or unit structure is assumed in constructing this linear map; invertibility is a separate target.
-/
def reverseTransitionMap : LaurentCoordinateAlgebra k →ₗ[LaurentCoordinateAlgebra k]
    LaurentCoordinateAlgebra k :=
  LinearMap.toSpanSingleton _ _ (reverseTransitionCoefficient k)

/-- The specified overlap linear maps are mutual inverses.

[source] Stacks01JE
[locator] Example 26.14.4, the two affine charts and the transition y maps to 1/x.
[relation] specified_coordinate_convention
[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] derived_coordinate_transition
[status] statement
[scope] This is the two-chart cocycle obligation at the free rank-one module level. It does not by itself construct a sheaf or identify a global canonical bundle.
-/
def transitionMapsInverseStatement : Prop :=
  Function.LeftInverse (reverseTransitionMap k) (transitionMap k) ∧
    Function.RightInverse (reverseTransitionMap k) (transitionMap k)

/-- The two coordinate frames commute with the specified overlap transition.

[source] Stacks01JE
[locator] Example 26.14.4, the two affine charts and the transition y maps to 1/x.
[relation] specified_coordinate_convention
[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] derived_coordinate_transition
[status] statement
[scope] An equality of actual linear maps, fixing the sign as well as the exponent.
-/
def frameTransitionStatement : Prop :=
  (xFrame k).comp (transitionMap k) = yFrame k

/-- The reverse coordinate frame square commutes.

[source] Stacks01JE
[locator] Example 26.14.4, the two affine charts and the transition y maps to 1/x.
[relation] specified_coordinate_convention
[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] derived_coordinate_transition
[status] statement
[scope] This is the reverse equality of actual linear maps on the Laurent overlap.
-/
def reverseFrameTransitionStatement : Prop :=
  (yFrame k).comp (reverseTransitionMap k) = xFrame k

/-- The polynomial chain rule for the specified chart coordinate.

[source] Stacks00RX
[locator] Lemma 10.131.14, statement and proof: the polynomial differential basis.
[relation] one_variable_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Polynomial.lean, KaehlerDifferential.polynomialEquiv and polynomialEquiv_symm.
[relation] existing_definition_reuse
[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] coordinate_localization_specialization
[status] statement
[scope] Uses the actual universal derivation of the Laurent ring and the ordinary formal polynomial derivative.
-/
def xPolynomialChainRuleStatement : Prop :=
  ∀ p : Polynomial k,
    KaehlerDifferential.D k (LaurentCoordinateAlgebra k) (xEmbedding k p) =
      xEmbedding k (Polynomial.derivative p) • dx k

/-- The polynomial chain rule for the specified chart coordinate.

[source] Stacks00RX
[locator] Lemma 10.131.14, statement and proof: the polynomial differential basis.
[relation] one_variable_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Polynomial.lean, KaehlerDifferential.polynomialEquiv and polynomialEquiv_symm.
[relation] existing_definition_reuse
[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] coordinate_localization_specialization
[status] statement
[scope] Uses the actual universal derivation of the Laurent ring and the ordinary formal polynomial derivative.
-/
def yPolynomialChainRuleStatement : Prop :=
  ∀ p : Polynomial k,
    KaehlerDifferential.D k (LaurentCoordinateAlgebra k) (yEmbedding k p) =
      yEmbedding k (Polynomial.derivative p) • dy k

/-- The inverse-coordinate differential formula after any k-algebra map.

[source] Stacks01JE
[locator] Example 26.14.4, the two affine charts and the transition y maps to 1/x.
[relation] specified_coordinate_convention
[source] Stacks00RT
[locator] Lemma 10.131.8(2), including the fraction-derivation formula in the proof.
[relation] derived_coordinate_transition
[status] statement
[scope] The target is universal in an actual k-algebra A and an actual Laurent-algebra homomorphism. This enables later homogeneous-overlap transport without a chosen fake identification.
-/
def unitCoordinateChainRuleStatement (A : Type v) [CommRing A] [Algebra k A]
    (φ : LaurentCoordinateAlgebra k →ₐ[k] A) : Prop :=
  KaehlerDifferential.D k A (φ (inverseCoordinate k)) =
    -(φ (inverseCoordinate k) ^ 2) • KaehlerDifferential.D k A (φ (coordinate k))

end Toric.ProjectiveLineCoordinateDifferentialStatements
