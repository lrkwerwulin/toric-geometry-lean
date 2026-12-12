module
public import Toric.ProjectiveLineSchemeCoverProofs
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-!
# Specified coordinate comparisons for the actual projective-line scheme

This is a statement-first continuation of the actual Proj construction.
The coordinate on D_+(X_1) is x = X_0/X_1, and the coordinate on D_+(X_0)
is y = X_1/X_0. The overlap Laurent variable t corresponds to x.
All rings, fractions, maps and open subschemes are actual Mathlib objects.

The polynomial maps are defined before their bijectivity targets.
The inverse relation on the overlap is a separately named proposition;
its explicit proof parameter is required to construct the corresponding
unit and Laurent evaluation map. No assertion is introduced as an axiom.

DRAFT VALIDATION STATUS: written against the pinned Mathlib source
401d9e68527fed51af2f621b4464319fb87137be. Not yet compiled in Lean 4.36.0-rc2.
-/ 

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open Toric.ProjectiveLineGeometryStatements

namespace Toric.ProjectiveLineCoordinateStatements

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The degree-zero homogeneous localization for the specified standard chart.

[source] Stacks01NG
[locator] Lemma 27.13.3, standard-open coordinate rings, n=1 over C.
[relation] specified_specialization
[source] Mathlib401d
[locator] Mathlib/RingTheory/GradedAlgebra/HomogeneousLocalization.lean, HomogeneousLocalization.Away.
[relation] existing_definition_reuse
[status] definition
[scope] This is the actual coordinate ring already occurring in standardSchemeChartIsoSpec.
-/
abbrev ChartRing (i : Fin 2) :=
  HomogeneousLocalization.Away projectiveLineGrading (MvPolynomial.X i)

/-- The degree-zero homogeneous localization at X_0 X_1.

[source] Stacks01JE
[locator] Example 26.14.4, the common open of the two affine charts.
[relation] homogeneous_coordinate_realization_of_overlap
[source] Mathlib401d
[locator] Mathlib/RingTheory/GradedAlgebra/HomogeneousLocalization.lean, HomogeneousLocalization.Away; Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean, Proj.basicOpen_mul.
[relation] existing_definition_and_intersection_reuse
[status] definition
[scope] This is the actual ring of the homogeneous basic open defining schemeTorusOpen.
-/
abbrev OverlapRing :=
  HomogeneousLocalization.Away projectiveLineGrading boundaryQuadratic

/-- The ordinary constant polynomials, viewed in the degree-zero graded piece.

[source] Stacks01NG
[locator] Lemma 27.13.3, constants in the standard affine-coordinate ring.
[relation] definition_implementation
[source] Mathlib401d
[locator] Mathlib/RingTheory/MvPolynomial/Homogeneous.lean, MvPolynomial.isHomogeneous_C.
[relation] existing_graded_membership_reuse
[status] definition
[scope] The subtype membership and ring laws are supplied explicitly; no geometric hypothesis is used.
-/
def homogeneousConstant : ℂ →+* projectiveLineGrading 0 where
  toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin 2) c⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)
  map_mul' a b := by
    apply Subtype.ext
    exact map_mul (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ) a b
  map_zero' := by
    apply Subtype.ext
    exact map_zero (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)
  map_add' a b := by
    apply Subtype.ext
    exact map_add (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ) a b

/-- The specified coefficient homomorphism C to the i-th chart ring.

[source] Stacks01NG
[locator] Lemma 27.13.3, the base coefficient map in each affine chart.
[relation] definition_implementation
[source] Mathlib401d
[locator] Mathlib/RingTheory/GradedAlgebra/HomogeneousLocalization.lean, HomogeneousLocalization.fromZeroRingHom.
[relation] existing_definition_reuse
[status] definition
[scope] Constants are sent to C(c)/1 by an actual ring homomorphism.
-/
def chartConstantMap (i : Fin 2) : ℂ →+* ChartRing i :=
  (HomogeneousLocalization.fromZeroRingHom projectiveLineGrading
    (Submonoid.powers (MvPolynomial.X i))).comp homogeneousConstant

/-- The canonical fraction X_(1-i)/X_i on the i-th chart.

[source] Stacks01NG
[locator] Lemma 27.13.3, coordinate ratios X_j/X_i, n=1.
[relation] definition_implementation
[source] Mathlib401d
[locator] Mathlib/RingTheory/GradedAlgebra/HomogeneousLocalization.lean, HomogeneousLocalization.Away.mk; Mathlib/RingTheory/MvPolynomial/Homogeneous.lean, MvPolynomial.isHomogeneous_X.
[relation] existing_fraction_construction
[status] definition
[scope] Fin 2 subtraction gives 1-i. At i=1 the fraction is x=X_0/X_1; at i=0 it is y=X_1/X_0.
-/
def chartCoordinate (i : Fin 2) : ChartRing i :=
  HomogeneousLocalization.Away.mk projectiveLineGrading
    (MvPolynomial.isHomogeneous_X ℂ i) 1 (MvPolynomial.X (1 - i))
    (by simpa using MvPolynomial.isHomogeneous_X ℂ (1 - i))

/-- The specified polynomial map sending the polynomial variable to X_(1-i)/X_i.

[source] Stacks01NG
[locator] Lemma 27.13.3, polynomial presentation of the standard chart.
[relation] definition_implementation
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Eval/Defs.lean, Polynomial.eval₂RingHom.
[relation] existing_universal_polynomial_map
[status] definition
[scope] This map is defined without assuming that it is injective or surjective.
-/
def chartPolynomialMap (i : Fin 2) : Polynomial ℂ →+* ChartRing i :=
  Polynomial.eval₂RingHom (chartConstantMap i) (chartCoordinate i)

/-- The specified coordinate polynomial map is bijective.

[source] Stacks01NG
[locator] Lemma 27.13.3, affine standard-chart description.
[relation] specified_coordinate_strengthening_of_existing_target
[status] statement
[scope] Bijectivity is a target about the actual map chartPolynomialMap, not an arbitrary ring isomorphism supplied as data.
-/
def chartPolynomialBijectiveStatement (i : Fin 2) : Prop :=
  Function.Bijective (chartPolynomialMap i)

/-- The specified chart ring equivalence, conditional on its named bijectivity target.

[source] Stacks01NG
[locator] Lemma 27.13.3, affine standard-chart description.
[relation] conditional_construction_from_named_target
[source] Mathlib401d
[locator] RingEquiv.ofBijective.
[relation] existing_equivalence_constructor
[status] definition
[scope] The explicit parameter h remains a proof obligation; the construction does not prove chartPolynomialBijectiveStatement.
-/
def chartRingEquiv (i : Fin 2) (h : chartPolynomialBijectiveStatement i) :
    Polynomial ℂ ≃+* ChartRing i :=
  RingEquiv.ofBijective (chartPolynomialMap i) h

/-- The specified actual chart isomorphism to the affine line, conditional on bijectivity.

[source] Stacks01NG
[locator] Lemma 27.13.3, standard affine charts of projective space.
[relation] conditional_construction_from_named_target
[source] Mathlib401d
[locator] AlgebraicGeometry.Proj.basicOpenIsoSpec; AlgebraicGeometry.Scheme.Spec.mapIso.
[relation] existing_scheme_construction_reuse
[status] definition
[scope] This composes the existing homogeneous-localization isomorphism with Spec of the specified ring equivalence. No analytic-space comparison is asserted.
-/
def chartSchemeIsoPolynomial (i : Fin 2) (h : chartPolynomialBijectiveStatement i) :
    (standardSchemeChart i).toScheme ≅ Spec (CommRingCat.of (Polynomial ℂ)) :=
  standardSchemeChartIsoSpec i ≪≫
    Scheme.Spec.mapIso ((chartRingEquiv i h).toCommRingCatIso).op

/-- The coefficient homomorphism C to the specified overlap ring.

[source] Stacks01JE
[locator] Example 26.14.4, coefficient maps into the Laurent-coordinate overlap.
[relation] definition_implementation
[source] Mathlib401d
[locator] HomogeneousLocalization.fromZeroRingHom.
[relation] existing_definition_reuse
[status] definition
[scope] This sends each constant c to its actual homogeneous fraction C(c)/1.
-/
def overlapConstantMap : ℂ →+* OverlapRing :=
  (HomogeneousLocalization.fromZeroRingHom projectiveLineGrading
    (Submonoid.powers boundaryQuadratic)).comp homogeneousConstant

/-- The actual homogeneous-localization restriction map from a chart to the overlap.

[source] Stacks01JE
[locator] Example 26.14.4, restrictions from the two affine charts to their common open.
[relation] homogeneous_localization_realization
[source] Mathlib401d
[locator] Mathlib/RingTheory/GradedAlgebra/HomogeneousLocalization.lean, HomogeneousLocalization.awayMap.
[relation] existing_localization_map_reuse
[status] definition
[scope] The equality X_0 X_1 = X_i X_(1-i) is verified for both indices. The map sends a/X_i^n to a X_(1-i)^n/(X_0 X_1)^n.
-/
def chartToOverlap (i : Fin 2) : ChartRing i →+* OverlapRing :=
  HomogeneousLocalization.awayMap projectiveLineGrading
    (f := MvPolynomial.X i) (g := MvPolynomial.X (1 - i))
    (MvPolynomial.isHomogeneous_X ℂ (1 - i))
    (x := boundaryQuadratic) (by fin_cases i <;> simp [boundaryQuadratic, mul_comm])

/-- The two specified chart coordinates after restriction to the overlap.

[source] Stacks01JE
[locator] Example 26.14.4, the two affine coordinates on the common Laurent open.
[relation] definition_implementation
[status] definition
[scope] overlapCoordinate 1 is x and overlapCoordinate 0 is y; both are constructed without an inverse-law assumption.
-/
def overlapCoordinate (i : Fin 2) : OverlapRing :=
  chartToOverlap i (chartCoordinate i)

/-- The two restricted chart coordinates are mutual inverses.

[source] Stacks01JE
[locator] Example 26.14.4, transition homomorphism y maps to 1/x.
[relation] specified_coordinate_transition
[status] statement
[scope] This is the named well-definedness obligation needed before evaluating a Laurent polynomial at x with inverse y.
-/
def overlapCoordinateInverseStatement : Prop :=
  overlapCoordinate 1 * overlapCoordinate 0 = 1

/-- The specified overlap unit x, conditional on the named inverse relation.

[source] Stacks01JE
[locator] Example 26.14.4, x and y are inverse overlap coordinates.
[relation] conditional_construction_from_named_target
[source] Mathlib401d
[locator] Units, val_inv and inv_val fields.
[relation] existing_unit_structure
[status] definition
[scope] The supplied proof h is explicitly the target overlapCoordinateInverseStatement; no hidden axiom supplies it.
-/
def overlapCoordinateUnit (h : overlapCoordinateInverseStatement) : OverlapRingˣ where
  val := overlapCoordinate 1
  inv := overlapCoordinate 0
  val_inv := h
  inv_val := by
    rw [mul_comm]
    exact h

/-- The specified Laurent evaluation map t maps to x and t inverse maps to y.

[source] Stacks01JE
[locator] Example 26.14.4, the Laurent-coordinate ring of the overlap.
[relation] definition_implementation
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial.eval₂.
[relation] existing_laurent_universal_map
[status] definition
[scope] The coefficient map is fixed. The explicit h parameter supplies the genuine unit needed by Laurent evaluation.
-/
def overlapLaurentMap (h : overlapCoordinateInverseStatement) :
    LaurentPolynomial ℂ →+* OverlapRing :=
  LaurentPolynomial.eval₂ overlapConstantMap (overlapCoordinateUnit h)

/-- The specified Laurent evaluation map is bijective.

[source] Stacks01JE
[locator] Example 26.14.4, the overlap is Spec C[x,x inverse].
[relation] specified_coordinate_strengthening_of_existing_target
[status] statement
[scope] The target retains the named inverse-relation parameter and concerns the actual overlapLaurentMap.
-/
def overlapLaurentBijectiveStatement (h : overlapCoordinateInverseStatement) : Prop :=
  Function.Bijective (overlapLaurentMap h)

/-- The specified Laurent-coordinate ring equivalence, conditional on its named obligations.

[source] Stacks01JE
[locator] Example 26.14.4, the common Laurent-coordinate ring.
[relation] conditional_construction_from_named_targets
[source] Mathlib401d
[locator] RingEquiv.ofBijective.
[relation] existing_equivalence_constructor
[status] definition
[scope] Both the inverse relation and bijectivity are visible proof parameters.
-/
def overlapRingEquiv (h : overlapCoordinateInverseStatement)
    (hb : overlapLaurentBijectiveStatement h) :
    LaurentPolynomial ℂ ≃+* OverlapRing :=
  RingEquiv.ofBijective (overlapLaurentMap h) hb

/-- The existing homogeneous basic-open construction applied to the specified overlap.

[source] ToricBaseline20261125
[locator] Toric/ProjectiveLineGeometryStatements.lean, schemeTorusOpen, boundaryQuadratic_homogeneous and schemeTorusOpen_eq.
[relation] existing_local_formalization_reuse
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean, Proj.basicOpenIsoSpec.
[relation] existing_scheme_isomorphism
[status] definition
[scope] This is an unconditional actual isomorphism to Spec of the degree-zero homogeneous localization. It is not yet the Laurent comparison.
-/
def overlapSchemeIsoSpec :
    schemeTorusOpen.toScheme ≅ Spec (CommRingCat.of OverlapRing) :=
  Proj.basicOpenIsoSpec projectiveLineGrading boundaryQuadratic
    boundaryQuadratic_homogeneous (by decide)

/-- The specified overlap isomorphism to the Laurent scheme, conditional on the named obligations.

[source] Stacks01JE
[locator] Example 26.14.4, the common Laurent affine scheme.
[relation] conditional_construction_from_named_targets
[source] Mathlib401d
[locator] AlgebraicGeometry.Scheme.Spec.mapIso.
[relation] existing_scheme_construction_reuse
[status] definition
[scope] The source is the actual open subscheme of Proj C[X_0,X_1]. The Laurent variable corresponds to x=X_0/X_1.
-/
def overlapSchemeIsoLaurent (h : overlapCoordinateInverseStatement)
    (hb : overlapLaurentBijectiveStatement h) :
    schemeTorusOpen.toScheme ≅ Spec (CommRingCat.of (LaurentPolynomial ℂ)) :=
  overlapSchemeIsoSpec ≪≫
    Scheme.Spec.mapIso ((overlapRingEquiv h hb).toCommRingCatIso).op

/-- The polynomial-to-Laurent coordinate map for either affine chart.

[source] Stacks01JE
[locator] Example 26.14.4, x maps to t and y maps to t inverse.
[relation] definition_implementation
[source] Mathlib401d
[locator] Polynomial.eval₂RingHom; LaurentPolynomial.C; LaurentPolynomial.T.
[relation] existing_ring_map_construction
[status] definition
[scope] At i=1 the variable maps to t; at i=0 it maps to t inverse. These are coordinate restriction maps, not the LG potential.
-/
def polynomialToLaurent (i : Fin 2) : Polynomial ℂ →+* LaurentPolynomial ℂ :=
  Polynomial.eval₂RingHom LaurentPolynomial.C
    (if i = 1 then LaurentPolynomial.T 1 else LaurentPolynomial.T (-1))

/-- The specified ring comparisons commute with both actual restriction maps.

[source] Stacks01JE
[locator] Example 26.14.4, gluing by the inverse-coordinate homomorphism.
[relation] specified_commutative_diagram
[status] statement
[scope] Equality is of actual ring homomorphisms, fixing the coefficient maps and both coordinate values.
-/
def algebraCoordinateCompatibilityStatement (h : overlapCoordinateInverseStatement) : Prop :=
  ∀ i : Fin 2, (overlapLaurentMap h).comp (polynomialToLaurent i) =
    (chartToOverlap i).comp (chartPolynomialMap i)

/-- The actual inclusion of the common open subscheme into either standard chart.

[source] Stacks01JE
[locator] Example 26.14.4, inclusions of the common open in the two affine charts.
[relation] existing_gluing_geometry_specialization
[source] Mathlib401d
[locator] AlgebraicGeometry.Scheme.homOfLE; AlgebraicGeometry.Proj.basicOpen_mul.
[relation] existing_open_subscheme_inclusion
[status] definition
[scope] The two inclusion maps are constructed from the already proved schemeTorusOpen_eq.
-/
def schemeOverlapInclusion (i : Fin 2) :
    schemeTorusOpen.toScheme ⟶ (standardSchemeChart i).toScheme :=
  projectiveLineScheme.homOfLE (show schemeTorusOpen ≤ standardSchemeChart i from by
    rw [schemeTorusOpen_eq]
    fin_cases i
    · exact inf_le_left
    · exact inf_le_right)

/-- The specified Laurent-to-affine scheme map for either chart.

[source] Stacks01JE
[locator] Example 26.14.4, the two open immersions used in the gluing.
[relation] definition_implementation
[source] Mathlib401d
[locator] AlgebraicGeometry.Spec.map; CommRingCat.ofHom.
[relation] existing_scheme_map_construction
[status] definition
[scope] This is Spec of polynomialToLaurent. Its open-immersion property is stated separately below.
-/
def laurentChartInclusion (i : Fin 2) :
    Spec (CommRingCat.of (LaurentPolynomial ℂ)) ⟶
      Spec (CommRingCat.of (Polynomial ℂ)) :=
  Spec.map (CommRingCat.ofHom (polynomialToLaurent i))

/-- Both specified Laurent-to-affine scheme maps are open immersions.

[source] Stacks01JE
[locator] Example 26.14.4, D(x) and D(y) as the gluing opens.
[relation] specified_localization_geometry
[status] statement
[scope] Open immersion is asserted for the two actual morphisms, without assuming any projective-line comparison isomorphism.
-/
def laurentChartOpenImmersionStatement : Prop :=
  ∀ i : Fin 2, IsOpenImmersion (laurentChartInclusion i)

/-- The specified chart and overlap scheme comparisons commute with inclusions.

[source] Stacks01NG
[locator] Lemma 27.13.3, specified standard affine chart maps.
[relation] specified_commutative_diagram
[source] Stacks01JE
[locator] Example 26.14.4, inverse-coordinate overlap identification.
[relation] specified_commutative_diagram
[status] statement
[scope] All four maps in each square were explicitly constructed. Existence of unrelated chart isomorphisms cannot discharge this target.
-/
def schemeCoordinateCompatibilityStatement
    (hc : ∀ i : Fin 2, chartPolynomialBijectiveStatement i)
    (h : overlapCoordinateInverseStatement)
    (hb : overlapLaurentBijectiveStatement h) : Prop :=
  ∀ i : Fin 2,
    (overlapSchemeIsoLaurent h hb).hom ≫ laurentChartInclusion i =
      schemeOverlapInclusion i ≫ (chartSchemeIsoPolynomial i (hc i)).hom

/-- The complete specified coordinate model exists with both ring and scheme restriction formulas.

[source] Stacks01NG
[locator] Lemma 27.13.3, projective-line standard affine charts.
[relation] specified_coordinate_refinement
[source] Stacks01JE
[locator] Example 26.14.4, projective-line gluing by inverse coordinates.
[relation] specified_coordinate_refinement
[status] statement
[scope] This target requests proofs of all construction obligations and both compatibility diagrams. Those conclusions are not hidden in arbitrary data fields. No analytic or anticanonical identification is included.
-/
def fixedCoordinateComparisonStatement : Prop :=
  ∃ hc : ∀ i : Fin 2, chartPolynomialBijectiveStatement i,
    ∃ h : overlapCoordinateInverseStatement,
      ∃ hb : overlapLaurentBijectiveStatement h,
        algebraCoordinateCompatibilityStatement h ∧
          schemeCoordinateCompatibilityStatement hc h hb

end Toric.ProjectiveLineCoordinateStatements

