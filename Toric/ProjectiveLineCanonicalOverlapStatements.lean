module
public import Toric.ProjectiveLineCoordinateBridgeStatements
public import Toric.CanonicalBoundaryStatements

/-!
# Actual projective-line differential frames and degree-minus-two descent

On U1=D+(X1) the coordinate is x=X0/X1; on U0 it is y=X1/X0.
The unnormalized frames satisfy dy=-y^2 dx. Normalizing the U0 frame to
-dy gives the transition y^2 of O(-2). The twist datum consists of an
actual module sheaf and actual coordinate trivializations, with existence
and unique framed comparison stated separately. It is not defined to be
the differential sheaf. No separate graded-module tilde construction is
claimed. Every theorem target below is a proposition definition, not a proof.
-/

@[expose] public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry

namespace Toric.ProjectiveLineCanonicalOverlapStatements
open ProjectiveLineGeometryStatements ProjectiveLineCoordinateStatements
open GlobalDifferentialStatements CanonicalBoundaryStatements

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "X" => projectiveLineScheme
local notation "W" => schemeTorusOpen

/-- The actual structure morphism to Spec C.

[source] Stacks01ND
[locator] Definition 27.13.2 and its affine-base Proj comparison.
[relation] specified_specialization
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean, Proj.toSpecZero; Scheme.Spec.map.
[relation] existing_definition_reuse
[source] ToricContinuation20261128
[locator] Toric/ProjectiveLineCoordinateStatements.lean, homogeneousConstant.
[relation] same_batch_definition_dependency
[status] definition
[scope] Uses the explicit coefficient map into the degree-zero subring; no inverse of that map is assumed.
-/
def projectiveLineStructureMap : X ⟶ Spec (CommRingCat.of ℂ) :=
  Proj.toSpecZero projectiveLineGrading ≫
    Spec.map (CommRingCat.ofHom homogeneousConstant)

/-- The actual sheaf of relative differentials for the specified structure map.

[source] Stacks08RT
[locator] Definition 17.28.10(2).
[relation] specified_specialization
[source] Stacks01UQ
[locator] Definition 29.33.1.
[relation] specified_specialization
[source] ToricBaseline20261125
[locator] Toric/GlobalDifferentialStatements.lean, relativeDifferentialSheaf.
[relation] existing_definition_reuse
[status] definition
[scope] This is the existing sheafification-based relative differential object for an actual scheme morphism.
-/
def projectiveLineDifferentialSheaf : X.Modules :=
  relativeDifferentialSheaf projectiveLineStructureMap

/-- The actual degree-one exterior-form sheaf.

[source] Stacks01CG
[locator] Lemma 17.21.1.
[relation] specified_specialization
[source] ToricBaseline20261125
[locator] Toric/GlobalDifferentialStatements.lean, relativeFormsSheaf and exteriorSheaf.
[relation] existing_definition_reuse
[status] definition
[scope] The exterior sheaf is a separate constructed object; it is not treated as definitionally equal to the differential sheaf.
-/
def projectiveLineTopFormsSheaf : X.Modules :=
  relativeFormsSheaf projectiveLineStructureMap 1

/-- The specified projective-line structure morphism is smooth of relative dimension one.

[source] Stacks0FMG
[locator] Section 50.11, opening setup for projective space.
[relation] specified_specialization
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Morphisms/Smooth.lean, SmoothOfRelativeDimension.
[relation] existing_definition_reuse
[status] statement
[scope] No instance is installed by this proposition definition.
-/
def projectiveLineSmoothDimensionStatement : Prop :=
  SmoothOfRelativeDimension 1 projectiveLineStructureMap

/-- The actual homogeneous chart ring isomorphism to structure-sheaf sections.

[source] Stacks01NG
[locator] Lemma 27.13.3, standard homogeneous-coordinate affine opens.
[relation] specified_specialization
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean, Proj.basicOpenIsoAway.
[relation] existing_definition_reuse
[status] definition
[scope] This uses the existing homogeneous-localization isomorphism, without polynomial-coordinate bijectivity as an input.
-/
def chartSectionIso (i : Fin 2) :
    CommRingCat.of (ChartRing i) ≅ Γ(X, standardSchemeChart i) :=
  Proj.basicOpenIsoAway projectiveLineGrading (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X ℂ i) (by decide)

/-- The actual overlap ring isomorphism to structure-sheaf sections.

[source] Stacks01NG
[locator] Lemma 27.13.3, standard homogeneous-coordinate affine opens.
[relation] specified_specialization
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean, Proj.basicOpenIsoAway.
[relation] existing_definition_reuse
[source] ToricBaseline20261125
[locator] Toric/ProjectiveLineGeometryStatements.lean, boundaryQuadratic_homogeneous.
[relation] existing_definition_reuse
[status] definition
[scope] The overlap is the actual D+(X0 X1), with the proved degree-two homogeneous polynomial.
-/
def overlapSectionIso : CommRingCat.of OverlapRing ≅ Γ(X, W) :=
  Proj.basicOpenIsoAway projectiveLineGrading boundaryQuadratic
    boundaryQuadratic_homogeneous (by decide)

/-- The specified coordinate as an actual regular section on its chart.

[source] Stacks01NG
[locator] Lemma 27.13.3, standard homogeneous-coordinate affine opens.
[relation] specified_specialization
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean, Proj.basicOpenIsoAway.
[relation] existing_definition_reuse
[source] ToricContinuation20261128
[locator] Toric/ProjectiveLineCoordinateStatements.lean, chartCoordinate.
[relation] same_batch_definition_dependency
[status] definition
[scope] At i=1 this is x; at i=0 this is y.
-/
def chartCoordinateSection (i : Fin 2) : Γ(X, standardSchemeChart i) :=
  (chartSectionIso i).hom (chartCoordinate i)

/-- The specified coordinate as an actual regular section on the overlap.

[source] Stacks01NG
[locator] Lemma 27.13.3, standard homogeneous-coordinate affine opens.
[relation] specified_specialization
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean, Proj.basicOpenIsoAway.
[relation] existing_definition_reuse
[source] ToricContinuation20261128
[locator] Toric/ProjectiveLineCoordinateStatements.lean, overlapCoordinate.
[relation] same_batch_definition_dependency
[status] definition
[scope] The values are fixed by the actual homogeneous-localization maps.
-/
def overlapCoordinateSection (i : Fin 2) : Γ(X, W) :=
  overlapSectionIso.hom (overlapCoordinate i)

/-- The proved inclusion of the overlap in either chart.

[source] ToricBaseline20261125
[locator] Toric/ProjectiveLineGeometryStatements.lean, schemeTorusOpen_eq.
[relation] existing_definition_reuse
[source] Mathlib401d
[locator] TopologicalSpace.Opens lattice order.
[relation] existing_definition_reuse
[status] definition
[scope] Uses the already proved identification of the overlap with the intersection.
-/
def overlapLeChart (i : Fin 2) : W ≤ standardSchemeChart i := by
  rw [schemeTorusOpen_eq]
  fin_cases i
  · exact inf_le_left
  · exact inf_le_right

/-- The prescribed chart coefficient map gives the restricted structure morphism.

[source] Stacks01NG
[locator] Lemma 27.13.3, standard homogeneous-coordinate affine opens.
[relation] specified_specialization
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean, Proj.basicOpenIsoAway.
[relation] existing_definition_reuse
[status] statement
[scope] An equality of actual scheme morphisms fixes the base map used in the differential comparison.
-/
def chartStructureCompatibilityStatement (i : Fin 2) : Prop :=
  (standardSchemeChart i).ι ≫ projectiveLineStructureMap =
    (standardSchemeChartIsoSpec i).hom ≫
      Spec.map (CommRingCat.ofHom (chartConstantMap i))

/-- The prescribed overlap coefficient map gives the restricted structure morphism.

[source] Stacks01NG
[locator] Lemma 27.13.3, standard homogeneous-coordinate affine opens.
[relation] specified_specialization
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean, Proj.basicOpenIsoAway.
[relation] existing_definition_reuse
[status] statement
[scope] The equality uses the specified constant map, not an arbitrary C-algebra structure.
-/
def overlapStructureCompatibilityStatement : Prop :=
  W.ι ≫ projectiveLineStructureMap = overlapSchemeIsoSpec.hom ≫
    Spec.map (CommRingCat.ofHom overlapConstantMap)

/-- Restriction of a chart coordinate is the fixed overlap coordinate.

[source] Stacks01NG
[locator] Lemma 27.13.3, standard homogeneous-coordinate affine opens.
[relation] specified_specialization
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean, Proj.basicOpenIsoAway.
[relation] existing_definition_reuse
[status] statement
[scope] This is the needed ring-section compatibility between the two actual presentations.
-/
def coordinateSectionRestrictionStatement (i : Fin 2) : Prop :=
  X.presheaf.map (homOfLE (overlapLeChart i)).op (chartCoordinateSection i) =
    overlapCoordinateSection i

/-- The actual relative differential of the chart coordinate.

[source] Stacks01UT
[locator] Lemma 29.33.5, affine differential comparison compatible with derivations.
[relation] specified_specialization
[source] Stacks00RX
[locator] Lemma 10.131.14, polynomial differentials and their coordinate basis.
[relation] specified_specialization
[source] ToricBaseline20261125
[locator] Toric/GlobalDifferentialStatements.lean, relativeSheafDerivation.
[relation] existing_definition_reuse
[status] definition
[scope] The derivation is the existing sheaf-valued universal relative derivation.
-/
def chartDifferentialSection (i : Fin 2) :
    projectiveLineDifferentialSheaf.val.obj (op (standardSchemeChart i)) :=
  (relativeSheafDerivation projectiveLineStructureMap).d
    (X := op (standardSchemeChart i)) (chartCoordinateSection i)

/-- The normalized coordinate differential, with minus sign on the y chart.

[source] Stacks01UT
[locator] Lemma 29.33.5, affine differential comparison compatible with derivations.
[relation] specified_specialization
[source] Stacks00RX
[locator] Lemma 10.131.14, polynomial differentials and their coordinate basis.
[relation] specified_specialization
[source] Stacks0FUK
[locator] Lemma 50.11.2, proof identifying top forms with O(-n-1).
[relation] coordinate_normalization
[status] definition
[scope] The convention is e0=-dy and e1=dx, so e0=y^2 e1 on the overlap.
-/
def normalizedChartDifferentialSection (i : Fin 2) :
    projectiveLineDifferentialSheaf.val.obj (op (standardSchemeChart i)) :=
  if i = 0 then -chartDifferentialSection i else chartDifferentialSection i

/-- The actual map from the local structure-module generator to the coordinate differential.

[source] Stacks01UT
[locator] Lemma 29.33.5, affine differential comparison compatible with derivations.
[relation] specified_specialization
[source] Stacks00RX
[locator] Lemma 10.131.14, polynomial differentials and their coordinate basis.
[relation] specified_specialization
[source] ToricBaseline20261125
[locator] Toric/CanonicalBoundaryStatements.lean, unitToSectionOver.
[relation] existing_definition_reuse
[status] definition
[scope] The morphism exists without any local-frame or IsIso hypothesis; its isomorphism property is a separate target.
-/
def chartDifferentialFrame (i : Fin 2) :
    (SheafOfModules.unit X.ringCatSheaf).over (standardSchemeChart i) ⟶
      projectiveLineDifferentialSheaf.over (standardSchemeChart i) :=
  unitToSectionOver projectiveLineDifferentialSheaf (standardSchemeChart i)
    (chartDifferentialSection i)

/-- The actual map from the local structure-module generator to the coordinate differential.

[source] Stacks01UT
[locator] Lemma 29.33.5, affine differential comparison compatible with derivations.
[relation] specified_specialization
[source] Stacks00RX
[locator] Lemma 10.131.14, polynomial differentials and their coordinate basis.
[relation] specified_specialization
[source] ToricBaseline20261125
[locator] Toric/CanonicalBoundaryStatements.lean, unitToSectionOver.
[relation] existing_definition_reuse
[status] definition
[scope] The morphism exists without any local-frame or IsIso hypothesis; its isomorphism property is a separate target.
-/
def normalizedChartDifferentialFrame (i : Fin 2) :
    (SheafOfModules.unit X.ringCatSheaf).over (standardSchemeChart i) ⟶
      projectiveLineDifferentialSheaf.over (standardSchemeChart i) :=
  unitToSectionOver projectiveLineDifferentialSheaf (standardSchemeChart i)
    (normalizedChartDifferentialSection i)

/-- The actual restriction of the specified differential-frame map to the overlap.

[source] Stacks01US
[locator] Lemma 29.33.3, restriction of differential sheaves.
[relation] specified_specialization
[source] ToricBaseline20261125
[locator] Toric/CanonicalBoundaryStatements.lean, restrictComparisonOver.
[relation] existing_definition_reuse
[status] definition
[scope] Both chart restrictions now have exactly the same source and target on the over-open site.
-/
def overlapDifferentialFrame (i : Fin 2) :
    (SheafOfModules.unit X.ringCatSheaf).over W ⟶
      projectiveLineDifferentialSheaf.over W :=
  restrictComparisonOver (overlapLeChart i) (chartDifferentialFrame i)

/-- The actual restriction of the specified differential-frame map to the overlap.

[source] Stacks01US
[locator] Lemma 29.33.3, restriction of differential sheaves.
[relation] specified_specialization
[source] ToricBaseline20261125
[locator] Toric/CanonicalBoundaryStatements.lean, restrictComparisonOver.
[relation] existing_definition_reuse
[status] definition
[scope] Both chart restrictions now have exactly the same source and target on the over-open site.
-/
def normalizedOverlapDifferentialFrame (i : Fin 2) :
    (SheafOfModules.unit X.ringCatSheaf).over W ⟶
      projectiveLineDifferentialSheaf.over W :=
  restrictComparisonOver (overlapLeChart i) (normalizedChartDifferentialFrame i)

/-- Multiplication by an actual overlap section on the local structure-module sheaf.

[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Sheaf.lean, SheafOfModules.unit and unitHomEquiv.
[relation] existing_definition_reuse
[source] ToricBaseline20261125
[locator] Toric/CanonicalBoundaryStatements.lean, unitToSectionOver.
[relation] existing_definition_reuse
[status] definition
[scope] The section need not be invertible to define the endomorphism.
-/
def overlapUnitMultiplier (a : Γ(X, W)) :
    (SheafOfModules.unit X.ringCatSheaf).over W ⟶
      (SheafOfModules.unit X.ringCatSheaf).over W :=
  unitToSectionOver (SheafOfModules.unit X.ringCatSheaf) W a

/-- The y-squared transition for the standard degree-minus-two local generators.

[source] Stacks01MS
[locator] Lemma 27.10.2, local generator f^n of O(nd), including negative n.
[relation] specified_specialization
[source] Stacks00AM
[locator] Lemma 6.33.3, gluing sheaves of modules with specified overlap identifications.
[relation] specified_specialization
[status] definition
[scope] The transition is a fixed actual sheaf endomorphism; inverse and frame-compatibility laws are separately stated.
-/
def negativeTwoTransition :
    (SheafOfModules.unit X.ringCatSheaf).over W ⟶
      (SheafOfModules.unit X.ringCatSheaf).over W :=
  overlapUnitMultiplier (overlapCoordinateSection 0 ^ 2)

/-- The x-squared reverse transition.

[source] Stacks01MS
[locator] Lemma 27.10.2, local generator f^n of O(nd), including negative n.
[relation] specified_specialization
[source] Stacks00AM
[locator] Lemma 6.33.3, gluing sheaves of modules with specified overlap identifications.
[relation] specified_specialization
[status] definition
[scope] The transition is a fixed actual sheaf endomorphism; inverse and frame-compatibility laws are separately stated.
-/
def reverseNegativeTwoTransition :
    (SheafOfModules.unit X.ringCatSheaf).over W ⟶
      (SheafOfModules.unit X.ringCatSheaf).over W :=
  overlapUnitMultiplier (overlapCoordinateSection 1 ^ 2)

/-- The negative y-squared transition of the raw coordinate differentials.

[source] Stacks01MS
[locator] Lemma 27.10.2, local generator f^n of O(nd), including negative n.
[relation] specified_specialization
[source] Stacks00AM
[locator] Lemma 6.33.3, gluing sheaves of modules with specified overlap identifications.
[relation] specified_specialization
[status] definition
[scope] The transition is a fixed actual sheaf endomorphism; inverse and frame-compatibility laws are separately stated.
-/
def differentialTransition :
    (SheafOfModules.unit X.ringCatSheaf).over W ⟶
      (SheafOfModules.unit X.ringCatSheaf).over W :=
  overlapUnitMultiplier (-(overlapCoordinateSection 0 ^ 2))

/-- The specified degree-minus-two transitions are mutual inverses.

[source] Stacks01MS
[locator] Lemma 27.10.2, local generator f^n of O(nd), including negative n.
[relation] specified_specialization
[source] Stacks00AM
[locator] Lemma 6.33.3, gluing sheaves of modules with specified overlap identifications.
[relation] specified_specialization
[status] statement
[scope] This is the named transition-cocycle obligation; no inverse law is used in constructing the maps.
-/
def negativeTwoTransitionInverseStatement : Prop :=
  negativeTwoTransition ≫ reverseNegativeTwoTransition = 𝟙 _ ∧
    reverseNegativeTwoTransition ≫ negativeTwoTransition = 𝟙 _

/-- The raw differential frames satisfy dy=-y^2 dx.

[source] Stacks01UT
[locator] Lemma 29.33.5, affine differential comparison compatible with derivations.
[relation] specified_specialization
[source] Stacks00RX
[locator] Lemma 10.131.14, polynomial differentials and their coordinate basis.
[relation] specified_specialization
[source] Stacks00RT
[locator] Lemma 10.131.8, localization of differentials and the quotient rule.
[relation] specified_specialization
[status] statement
[scope] An equation of actual module-sheaf maps, with the inversion minus sign explicit.
-/
def differentialFrameTransitionStatement : Prop :=
  overlapDifferentialFrame 0 = differentialTransition ≫ overlapDifferentialFrame 1

/-- The normalized frames satisfy the degree-minus-two transition.

[source] Stacks01MS
[locator] Lemma 27.10.2, local generator f^n of O(nd), including negative n.
[relation] specified_specialization
[source] Stacks00AM
[locator] Lemma 6.33.3, gluing sheaves of modules with specified overlap identifications.
[relation] specified_specialization
[source] Stacks01UT
[locator] Lemma 29.33.5, affine differential comparison compatible with derivations.
[relation] specified_specialization
[source] Stacks00RX
[locator] Lemma 10.131.14, polynomial differentials and their coordinate basis.
[relation] specified_specialization
[status] statement
[scope] Normalization removes the differential sign without changing the fixed transition of O(-2).
-/
def normalizedFrameTransitionStatement : Prop :=
  normalizedOverlapDifferentialFrame 0 =
    negativeTwoTransition ≫ normalizedOverlapDifferentialFrame 1

/-- The actual raw and normalized frame maps are isomorphisms.

[source] Stacks01UT
[locator] Lemma 29.33.5, affine differential comparison compatible with derivations.
[relation] specified_specialization
[source] Stacks00RX
[locator] Lemma 10.131.14, polynomial differentials and their coordinate basis.
[relation] specified_specialization
[status] statement
[scope] Coordinate local freeness is a conclusion, not a parameter to the frame map.
-/
def chartDifferentialFramesIsomorphismStatement : Prop :=
  ∀ i : Fin 2, IsIso (chartDifferentialFrame i) ∧
    IsIso (normalizedChartDifferentialFrame i)

/-- An actual module sheaf with the specified degree-minus-two coordinate trivializations.

[source] Stacks01MN
[locator] Definition 27.10.1, O(n)=tilde(S(n)).
[relation] standard_twist_reference
[source] Stacks01MS
[locator] Lemma 27.10.2, local generator f^n of O(nd), including negative n.
[relation] specified_specialization
[source] Stacks00AM
[locator] Lemma 6.33.3, gluing sheaves of modules with specified overlap identifications.
[relation] specified_specialization
[status] definition
[scope] Fields are actual sheaf data and the exact transition. Existence is separate; no differential or canonical isomorphism is a field.
-/
structure NegativeTwoTwistData where
  sheaf : X.Modules
  frame : ∀ i : Fin 2,
    (SheafOfModules.unit X.ringCatSheaf).over (standardSchemeChart i) ≅
      sheaf.over (standardSchemeChart i)
  transition :
    restrictComparisonOver (overlapLeChart 0) (frame 0).hom =
      negativeTwoTransition ≫
        restrictComparisonOver (overlapLeChart 1) (frame 1).hom

/-- The fixed two-chart descent data are effective.

[source] Stacks01MS
[locator] Lemma 27.10.2, local generator f^n of O(nd), including negative n.
[relation] specified_specialization
[source] Stacks00AM
[locator] Lemma 6.33.3, gluing sheaves of modules with specified overlap identifications.
[relation] specified_specialization
[source] Stacks01MT
[locator] Lemma 27.10.3, invertibility of O(n) on a degree-one standard-open cover.
[relation] specified_specialization
[status] statement
[scope] A named existence obligation, required before choosing an actual twist sheaf.
-/
def negativeTwoTwistExistenceStatement : Prop := Nonempty NegativeTwoTwistData

/-- Choose actual twist data only from the explicit existence proof.

[source] Stacks01MS
[locator] Lemma 27.10.2, local generator f^n of O(nd), including negative n.
[relation] specified_specialization
[source] Stacks00AM
[locator] Lemma 6.33.3, gluing sheaves of modules with specified overlap identifications.
[relation] specified_specialization
[source] Stacks00AN
[locator] Lemma 6.33.4, equivalence between sheaves and compatible gluing data.
[relation] specified_specialization
[status] definition
[scope] Choice does not supply its own existence proof.
-/
def chosenNegativeTwoTwistData (h : negativeTwoTwistExistenceStatement) :
    NegativeTwoTwistData := Classical.choice h

/-- The actual module sheaf underlying the chosen specified twist datum.

[source] Stacks01MS
[locator] Lemma 27.10.2, local generator f^n of O(nd), including negative n.
[relation] specified_specialization
[source] Stacks00AM
[locator] Lemma 6.33.3, gluing sheaves of modules with specified overlap identifications.
[relation] specified_specialization
[status] definition
[scope] The only proof parameter is the named existence target; no opaque sheaf placeholder is inserted.
-/
def negativeTwoTwist (h : negativeTwoTwistExistenceStatement) : X.Modules :=
  (chosenNegativeTwoTwistData h).sheaf

/-- Any two specified twist data admit a unique isomorphism preserving their frames.

[source] Stacks01MS
[locator] Lemma 27.10.2, local generator f^n of O(nd), including negative n.
[relation] specified_specialization
[source] Stacks00AM
[locator] Lemma 6.33.3, gluing sheaves of modules with specified overlap identifications.
[relation] specified_specialization
[source] Stacks00AN
[locator] Lemma 6.33.4, fully faithful gluing comparison.
[relation] specified_specialization
[status] statement
[scope] Uniqueness is required only with the prescribed frame compatibility; it is not a claim that line bundles have only one isomorphism.
-/
def negativeTwoTwistUniquenessStatement (T S : NegativeTwoTwistData) : Prop :=
  ∃! e : T.sheaf ≅ S.sheaf,
    ∀ i : Fin 2, (T.frame i).hom ≫ e.hom.over (standardSchemeChart i) =
      (S.frame i).hom

/-- The fixed twist is uniquely isomorphic to differentials with the normalized coordinate formulas.

[source] Stacks01MS
[locator] Lemma 27.10.2, local generator f^n of O(nd), including negative n.
[relation] specified_specialization
[source] Stacks00AM
[locator] Lemma 6.33.3, gluing sheaves of modules with specified overlap identifications.
[relation] specified_specialization
[source] Stacks0FUK
[locator] Lemma 50.11.2, proof: Omega^n on P^n is O(-n-1).
[relation] n_equals_one_specialization
[status] statement
[scope] Frame invertibility, transition agreement and gluing are conclusions needed to prove this target, not assumptions stored in T.
-/
def twistDifferentialComparisonStatement (T : NegativeTwoTwistData) : Prop :=
  ∃! e : T.sheaf ≅ projectiveLineDifferentialSheaf,
    ∀ i : Fin 2, (T.frame i).hom ≫ e.hom.over (standardSchemeChart i) =
      normalizedChartDifferentialFrame i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual degree-one exterior-to-module map on the structure-module presheaf.

[source] Stacks01CF
[locator] Section 17.21, degree-one exterior construction.
[relation] derived_degree_one_comparison
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/ExteriorPower/Basic.lean, exteriorPower.oneEquiv and oneEquiv_ιMulti.
[relation] existing_definition_reuse
[source] ToricBaseline20261125
[locator] Toric/GlobalDifferentialStatements.lean, exteriorPresheaf and exteriorSemilinearMap_wedge.
[relation] existing_definition_reuse
[status] definition
[scope] Naturality is proved on the genuine exterior generators. This is an actual morphism, not an assumed isomorphism.
-/
def exteriorOnePresheafComparison (M : X.PresheafOfModules) :
    exteriorPresheaf M 1 ⟶ M where
  app U := ModuleCat.ofHom
    (exteriorPower.oneEquiv (X.presheaf.obj U) (M.obj U)).toLinearMap
  naturality {U V} i := by
    apply ModuleCat.hom_ext
    apply exteriorPower.linearMap_ext (R := X.presheaf.obj U)
    apply AlternatingMap.ext
    intro v
    change exteriorPower.oneEquiv (X.presheaf.obj V) (M.obj V)
      (exteriorSemilinearMap (X.presheaf.map i).hom (M.restrictₛₗ i) 1
        (exteriorPower.ιMulti (X.presheaf.obj U) 1 v)) =
      M.restrictₛₗ i (exteriorPower.oneEquiv (X.presheaf.obj U) (M.obj U)
        (exteriorPower.ιMulti (X.presheaf.obj U) 1 v))
    rw [exteriorSemilinearMap_wedge, exteriorPower.oneEquiv_ιMulti,
      exteriorPower.oneEquiv_ιMulti]

/-- The actual degree-one exterior sheaf comparison obtained by sheafification descent.

[source] Stacks01CG
[locator] Lemma 17.21.1.
[relation] specified_specialization
[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Presheaf/Sheafification.lean, sheafificationHomEquiv.
[relation] existing_definition_reuse
[status] definition
[scope] The map is specified before any IsIso target and does not identify sheafification with its presheaf definitionally.
-/
def firstExteriorComparison (M : X.Modules) : exteriorSheaf M 1 ⟶ M :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm
    (exteriorOnePresheafComparison ((Scheme.Modules.toPresheafOfModules X).obj M))

/-- The specified first-exterior comparison is an isomorphism.

[source] Stacks01CF
[locator] Section 17.21, degree-one exterior identity.
[relation] derived_degree_one_target
[status] statement
[scope] Applies to every actual O-module sheaf on this scheme; no local-freeness hypothesis is needed.
-/
def firstExteriorComparisonIsomorphismStatement (M : X.Modules) : Prop :=
  IsIso (firstExteriorComparison M)

/-- The first-exterior comparison takes a onefold wedge to its actual section.

[source] Stacks01CG
[locator] Lemma 17.21.1.
[relation] specified_specialization
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/ExteriorPower/Basic.lean, exteriorPower.oneEquiv_ιMulti.
[relation] existing_definition_reuse
[status] statement
[scope] The formula explicitly includes the exterior sheafification unit.
-/
def firstExteriorComparisonLocalFormulaStatement (M : X.Modules) : Prop :=
  ∀ (U : X.Opens) (v : Fin 1 → M.val.obj (op U)),
    (firstExteriorComparison M).val.app (op U)
      ((exteriorSheafificationMap M 1).app (op U)
        (exteriorPower.ιMulti Γ(X, U) 1 v)) = v 0

/-- The fixed twist is uniquely isomorphic to actual relative top forms with the prescribed coordinate formulas.

[source] Stacks0FUK
[locator] Lemma 50.11.2, proof: Omega^n on P^n is O(-n-1).
[relation] n_equals_one_specialization
[source] Stacks00AN
[locator] Lemma 6.33.4, unique framed gluing comparison.
[relation] specified_specialization
[status] statement
[scope] Compares with the actual exterior-sheaf object, through the fixed firstExteriorComparison. It does not substitute an abstract line bundle for the canonical forms.
-/
def twistCanonicalComparisonStatement (T : NegativeTwoTwistData) : Prop :=
  ∃! e : T.sheaf ≅ projectiveLineTopFormsSheaf,
    ∀ i : Fin 2,
      (T.frame i).hom ≫ e.hom.over (standardSchemeChart i) ≫
        (firstExteriorComparison projectiveLineDifferentialSheaf).over (standardSchemeChart i) =
          normalizedChartDifferentialFrame i

end Toric.ProjectiveLineCanonicalOverlapStatements
