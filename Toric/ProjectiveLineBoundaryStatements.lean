module
public import Toric.ProjectiveLineCanonicalOverlapStatements
public import Toric.CartierPresentationStatements
public import Toric.FanoPairStatements

/-!
# The actual projective-line Cartier boundary and its quadratic section

The local equation is x=X0/X1 on U1 and y=X1/X0 on U0. Each equation
is obtained from an actual structure-sheaf section by the function-field
map, and then made a unit using an explicit nonzero proof. An explicit
overlap-unit proof assembles an actual quotient-germ Cartier divisor.
Integrality, chart nonemptiness, coordinate nonvanishing, overlap units,
effectivity and the geometric comparisons all have named target statements.

The frames of O(-D) are y and x, hence have transition y^2, matching the
previous independent degree-minus-two descent datum. The canonical section
1 of O(D) has local coefficient X0 X1 / Xi^2. This constructs the section
in the actual Cartier sheaf; no separate graded-module tilde O(2) object
is claimed. Every statement target is a proposition definition, not a proof.
-/

@[expose] public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry

namespace Toric.ProjectiveLineBoundaryStatements
open ProjectiveLineGeometryStatements ProjectiveLineCoordinateStatements
open ProjectiveLineCanonicalOverlapStatements CanonicalBoundaryStatements
open CartierDivisorStatements CartierPresentationStatements CartierSheafStatements
open CartierAmplenessStatements GlobalDifferentialStatements FanoPairStatements

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "X" => projectiveLineScheme
local notation "W" => schemeTorusOpen

/-- The fixed homogeneous Proj is an integral scheme.

[source] Stacks01NG
[locator] Lemma 27.13.3, standard homogeneous-coordinate affine opens, n=1 over C.
[relation] specified_specialization
[source] Mathlib401d
[locator] AlgebraicGeometry.IsIntegral; Mathlib/AlgebraicGeometry/FunctionField.lean, its integral-scheme function-field API.
[relation] existing_definition_reuse
[status] statement
[scope] This proposition does not install an instance. The later function-field constructions require an explicit IsIntegral X instance.
-/
def projectiveLineIntegralStatement : Prop := IsIntegral X

/-- Both specified standard homogeneous-coordinate opens are nonempty.

[source] Stacks01NG
[locator] Lemma 27.13.3, standard homogeneous-coordinate affine opens, n=1 over C.
[relation] specified_specialization
[status] statement
[scope] Nonemptiness is separate from the already proved cover and affineness, and is required by germToFunctionField.
-/
def chartNonemptyStatement : Prop :=
  ∀ i : Fin 2, Nonempty (standardSchemeChart i)

/-- The specified structure morphism of the projective line is proper.

[source] Stacks01WC
[locator] Lemma 29.44.5, locally projective morphisms are proper.
[relation] specified_specialization
[source] Stacks01NG
[locator] Lemma 27.13.3, standard homogeneous-coordinate affine opens, n=1 over C.
[relation] specified_specialization
[source] ToricContinuation20261128
[locator] Toric/ProjectiveLineCanonicalOverlapStatements.lean, projectiveLineStructureMap.
[relation] same_batch_definition_dependency
[status] statement
[scope] The target concerns the fixed homogeneous-coefficient structure map, without assuming an arbitrary projective-space identification.
-/
def projectiveLineProperStatement : Prop := IsProper projectiveLineStructureMap

/-- The specified homogeneous quadratic divided by the square of the chart denominator.

[source] Stacks01NG
[locator] Lemma 27.13.3, standard homogeneous-coordinate affine opens, n=1 over C.
[relation] specified_specialization
[source] Stacks01MS
[locator] Lemma 27.10.2, standard local generators for positive and negative twists.
[relation] specified_specialization
[source] Stacks01MT
[locator] Lemma 27.10.3, invertible twists when degree-one standard opens cover.
[relation] specified_specialization
[source] Mathlib401d
[locator] HomogeneousLocalization.Away.mk; Proj.basicOpenIsoAway.
[relation] existing_definition_reuse
[source] ToricBaseline20261125
[locator] Toric/ProjectiveLineGeometryStatements.lean, boundaryQuadratic_homogeneous.
[relation] existing_definition_reuse
[status] definition
[scope] This is the actual degree-zero fraction X0 X1 / Xi^2 in the actual chart section ring, independent of all Cartier existence inputs.
-/
def boundaryQuadraticLocalSection (i : Fin 2) : Γ(X, standardSchemeChart i) :=
  (chartSectionIso i).hom
    (HomogeneousLocalization.Away.mk projectiveLineGrading
      (MvPolynomial.isHomogeneous_X ℂ i) 2 boundaryQuadratic
      (by simpa using boundaryQuadratic_homogeneous))

/-- The quadratic local coefficient is the chart coordinate x or y.

[source] Stacks01NG
[locator] Lemma 27.13.3, standard homogeneous-coordinate affine opens, n=1 over C.
[relation] specified_specialization
[source] Stacks01MS
[locator] Lemma 27.10.2, standard local generators for positive and negative twists.
[relation] specified_specialization
[source] Stacks01MT
[locator] Lemma 27.10.3, invertible twists when degree-one standard opens cover.
[relation] specified_specialization
[status] statement
[scope] At i=1 this is X0 X1 / X1^2 = x, and at i=0 it is X0 X1 / X0^2 = y, as equalities of actual section-ring elements.
-/
def boundaryQuadraticCoordinateStatement (i : Fin 2) : Prop :=
  boundaryQuadraticLocalSection i = chartCoordinateSection i

variable [IsIntegral X]
variable (hne : chartNonemptyStatement)

/-- The actual chart coordinate transported into the projective-line function field.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), local meromorphic equations modulo local units.
[relation] specified_specialization
[source] Stacks01X5
[locator] Lemma 31.26.3, function-field realization on integral schemes.
[relation] specified_specialization
[source] Stacks01NG
[locator] Lemma 27.13.3, standard homogeneous-coordinate affine opens, n=1 over C.
[relation] specified_specialization
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/FunctionField.lean, Scheme.germToFunctionField.
[relation] existing_definition_reuse
[status] definition
[scope] The function-field map is Mathlib's map for the actual nonempty open. Integrality and the named chart-nonemptiness proof are explicit.
-/
def boundaryCoordinateRational (i : Fin 2) : X.functionField := by
  letI : Nonempty (standardSchemeChart i) := hne i
  exact X.germToFunctionField (standardSchemeChart i) (chartCoordinateSection i)

/-- Both specified rational chart coordinates are nonzero.

[source] Stacks01NG
[locator] Lemma 27.13.3, standard homogeneous-coordinate affine opens, n=1 over C.
[relation] specified_specialization
[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), local meromorphic equations modulo local units.
[relation] specified_specialization
[source] Stacks01X5
[locator] Lemma 31.26.3, function-field realization on integral schemes.
[relation] specified_specialization
[status] statement
[scope] This target is required to make the specified rational equations into function-field units. Nonzero is not inferred from chart nonemptiness alone.
-/
def boundaryCoordinateNonzeroStatement : Prop :=
  ∀ i : Fin 2, boundaryCoordinateRational hne i ≠ 0

variable (hn : boundaryCoordinateNonzeroStatement hne)

/-- The specified nonzero rational coordinate as a function-field unit.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), local meromorphic equations modulo local units.
[relation] specified_specialization
[source] Stacks01X5
[locator] Lemma 31.26.3, function-field realization on integral schemes.
[relation] specified_specialization
[source] Mathlib401d
[locator] Mathlib/Algebra/GroupWithZero/Units/Basic.lean, Units.mk0.
[relation] existing_definition_reuse
[status] definition
[scope] The unit is constructed from the actual coordinate and the explicit nonzero proof; no local invertibility at boundary points is asserted.
-/
def boundaryEquation (i : Fin 2) : X.functionFieldˣ :=
  Units.mk0 (boundaryCoordinateRational hne i) (hn i)

/-- Ratios of the prescribed local equations are units in every actual overlap stalk.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), local meromorphic equations modulo local units.
[relation] specified_specialization
[source] Stacks01X5
[locator] Lemma 31.26.3, function-field realization on integral schemes.
[relation] specified_specialization
[source] Stacks01NG
[locator] Lemma 27.13.3, standard homogeneous-coordinate affine opens, n=1 over C.
[relation] specified_specialization
[status] statement
[scope] This is precisely the compatibility required by CartierPresentation. Function-field nonzero alone is insufficient for this local-unit condition.
-/
def boundaryOverlapUnitStatement : Prop :=
  ∀ (i j : Fin 2) (p : X), p ∈ standardSchemeChart i →
    p ∈ standardSchemeChart j →
    boundaryEquation hne hn i / boundaryEquation hne hn j ∈ stalkUnitSubgroup X p

/-- The nonempty-chart, nonzero-coordinate and overlap-unit inputs exist.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), local meromorphic equations modulo local units.
[relation] specified_specialization
[source] Stacks01X5
[locator] Lemma 31.26.3, function-field realization on integral schemes.
[relation] specified_specialization
[source] Stacks01NG
[locator] Lemma 27.13.3, standard homogeneous-coordinate affine opens, n=1 over C.
[relation] specified_specialization
[status] statement
[scope] The conclusion explicitly exposes all non-integrality construction inputs; integrality remains the separate typeclass hypothesis of this target.
-/
def boundaryPresentationInputsExistStatement : Prop :=
  ∃ hne : chartNonemptyStatement,
    ∃ hn : boundaryCoordinateNonzeroStatement hne, boundaryOverlapUnitStatement hne hn

/-- The prescribed rational equations are regular on their specified charts.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), local meromorphic equations modulo local units.
[relation] specified_specialization
[source] Stacks01X5
[locator] Lemma 31.26.3, function-field realization on integral schemes.
[relation] specified_specialization
[source] Stacks01NG
[locator] Lemma 27.13.3, standard homogeneous-coordinate affine opens, n=1 over C.
[relation] specified_specialization
[status] statement
[scope] Regularity is stated in the actual stalk-ring images. It is independent of the later overlap proof and supplies the local effectivity criterion.
-/
def boundaryLocalEquationRegularStatement : Prop :=
  ∀ i : Fin 2, RegularOn X (standardSchemeChart i)
    (boundaryEquation hne hn i : X.functionField)

variable (hu : boundaryOverlapUnitStatement hne hn)

/-- The actual two-chart Cartier presentation with equations y and x.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), local meromorphic equations modulo local units.
[relation] specified_specialization
[source] Stacks01X5
[locator] Lemma 31.26.3, function-field realization on integral schemes.
[relation] specified_specialization
[source] ToricBaseline20261125
[locator] Toric/CartierPresentationStatements.lean, CartierPresentation; Toric/ProjectiveLineSchemeCoverProofs.lean, standardSchemeCover.
[relation] existing_definition_reuse
[status] definition
[scope] The cover is proved from the existing standard-chart cover. Its local equations are fixed actual rational functions, and only the named overlap-unit proof is supplied.
-/
def boundaryPresentation : CartierPresentation X (Fin 2) where
  opens := standardSchemeChart
  equation := boundaryEquation hne hn
  covers p := by
    have hc : standardSchemeChart 0 ⊔ standardSchemeChart 1 = ⊤ :=
      ProjectiveLineSchemeCoverProofs.standardSchemeCover
    have hp : p ∈ standardSchemeChart 0 ⊔ standardSchemeChart 1 := by
      rw [hc]
      trivial
    change p ∈ standardSchemeChart 0 ∨ p ∈ standardSchemeChart 1 at hp
    rcases hp with hp | hp
    · exact ⟨0, hp⟩
    · exact ⟨1, hp⟩
  overlap := hu

/-- The actual quotient-germ Cartier divisor assembled from the specified equations.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), local meromorphic equations modulo local units.
[relation] specified_specialization
[source] Stacks01X5
[locator] Lemma 31.26.3, function-field realization on integral schemes.
[relation] specified_specialization
[source] ToricBaseline20261125
[locator] Toric/CartierPresentationStatements.lean, fromPresentation and fromPresentation_represents.
[relation] existing_definition_reuse
[status] definition
[scope] This is an element of the constructed Cartier-divisor group. Assembly and local representative compatibility are existing proved results; effectivity is stated separately.
-/
def boundaryCartier : CartierDivisor X :=
  fromPresentation X (boundaryPresentation hne hn hu)

/-- The actual assembled projective-line boundary is effective.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), local meromorphic equations modulo local units.
[relation] specified_specialization
[source] Stacks01X5
[locator] Lemma 31.26.3, function-field realization on integral schemes.
[relation] specified_specialization
[source] Stacks0C4S
[locator] Definition 31.15.1(2), canonical section of an effective Cartier divisor.
[relation] specified_specialization
[source] Stacks01X0
[locator] Lemma 31.15.10(1)-(2), effective divisors and regular sections.
[relation] specified_specialization
[status] statement
[scope] Effectivity is a target about the constructed divisor and the actual regular-germ criterion. It is not stored in the Cartier constructor.
-/
def boundaryEffectivityStatement : Prop :=
  IsEffectiveCartier X (boundaryCartier hne hn hu)

/-- The nontrivial Cartier-germ support is precisely the homogeneous toric boundary.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), local meromorphic equations modulo local units.
[relation] specified_specialization
[source] Stacks01X5
[locator] Lemma 31.26.3, function-field realization on integral schemes.
[relation] specified_specialization
[source] Stacks0C4S
[locator] Definition 31.15.1(2), canonical section of an effective Cartier divisor.
[relation] specified_specialization
[source] Stacks01X0
[locator] Lemma 31.15.10(1)-(2), effective divisors and regular sections.
[relation] specified_specialization
[source] ToricBaseline20261125
[locator] Toric/ProjectiveLineGeometryStatements.lean, schemeBoundary and schemeTorusOpen_eq.
[relation] existing_definition_reuse
[status] statement
[scope] The equality concerns all scheme points. It does not construct a closed subscheme or assert only a closed-point comparison.
-/
def boundarySupportStatement : Prop :=
  {p : X | cartierGerm X (boundaryCartier hne hn hu) p ≠ 1} = schemeBoundary

/-- The actual frame 1/y or 1/x of the positive boundary Cartier sheaf.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), local meromorphic equations modulo local units.
[relation] specified_specialization
[source] Stacks01X5
[locator] Lemma 31.26.3, function-field realization on integral schemes.
[relation] specified_specialization
[source] CLS2011
[locator] Theorem 6.0.18, p.253, local Cartier-sheaf generators.
[relation] specified_specialization
[source] ToricBaseline20261125
[locator] Toric/CartierSheafStatements.lean, cartierLocalSheafIso.
[relation] existing_definition_reuse
[status] definition
[scope] The inverse of multiplication by the local equation is the actual trivializing map. The frame is an isomorphism of module sheaves on the chart open site.
-/
def positiveBoundaryFrame (i : Fin 2) :
    (SheafOfModules.unit X.ringCatSheaf).over (standardSchemeChart i) ≅
      (cartierSheaf X (boundaryCartier hne hn hu)).over (standardSchemeChart i) :=
  (cartierLocalSheafIso X (boundaryCartier hne hn hu) (standardSchemeChart i)
    (boundaryEquation hne hn i)
    (fromPresentation_represents X (boundaryPresentation hne hn hu) i)).symm

/-- The reciprocal of a boundary equation represents the negative Cartier divisor.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), local meromorphic equations modulo local units.
[relation] specified_specialization
[source] Stacks01X5
[locator] Lemma 31.26.3, function-field realization on integral schemes.
[relation] specified_specialization
[source] ToricBaseline20261125
[locator] Toric/CartierPresentationStatements.lean, fromPresentation_represents; Toric/CartierDivisorStatements.lean, CartierDivisor and quotientGerm.
[relation] existing_definition_reuse
[status] proved
[scope] This elementary well-definedness proof uses the actual quotient-group homomorphism and the already proved representative equation. It introduces no geometric theorem assumption.
-/
theorem negativeBoundaryEquationRepresents (i : Fin 2) :
    RepresentsOn X (-boundaryCartier hne hn hu) (standardSchemeChart i)
      (boundaryEquation hne hn i)⁻¹ := by
  intro p hp
  change quotientGerm X p ((boundaryEquation hne hn i)⁻¹) =
    (cartierGerm X (boundaryCartier hne hn hu) p)⁻¹
  rw [map_inv]
  exact congrArg Inv.inv
    (fromPresentation_represents X (boundaryPresentation hne hn hu) i p hp)

/-- The actual frame y or x of the negative boundary Cartier sheaf.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), local meromorphic equations modulo local units.
[relation] specified_specialization
[source] Stacks01X5
[locator] Lemma 31.26.3, function-field realization on integral schemes.
[relation] specified_specialization
[source] CLS2011
[locator] Theorem 6.0.18, p.253, local Cartier-sheaf generators.
[relation] specified_specialization
[source] ToricBaseline20261125
[locator] Toric/CartierSheafStatements.lean, cartierLocalSheafIso.
[relation] existing_definition_reuse
[status] definition
[scope] The local Cartier equation for -D is the reciprocal. Inverting its coefficient trivialization gives generator y on U0 and x on U1.
-/
def negativeBoundaryFrame (i : Fin 2) :
    (SheafOfModules.unit X.ringCatSheaf).over (standardSchemeChart i) ≅
      (cartierSheaf X (-boundaryCartier hne hn hu)).over (standardSchemeChart i) :=
  (cartierLocalSheafIso X (-boundaryCartier hne hn hu) (standardSchemeChart i)
    (boundaryEquation hne hn i)⁻¹
    (negativeBoundaryEquationRepresents hne hn hu i)).symm

/-- The positive Cartier frames have the prescribed degree-two transition.

[source] Stacks01MS
[locator] Lemma 27.10.2, standard local generators for positive and negative twists.
[relation] specified_specialization
[source] Stacks01MT
[locator] Lemma 27.10.3, invertible twists when degree-one standard opens cover.
[relation] specified_specialization
[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), local meromorphic equations modulo local units.
[relation] specified_specialization
[source] Stacks01X5
[locator] Lemma 31.26.3, function-field realization on integral schemes.
[relation] specified_specialization
[status] statement
[scope] The equality is frame0 = x^2 frame1 on the actual overlap: (1/y)/(1/x) = x^2. It fixes the positive-twist convention without claiming a separate graded tilde object.
-/
def positiveBoundaryTransitionStatement : Prop :=
  restrictComparisonOver (overlapLeChart 0) (positiveBoundaryFrame hne hn hu 0).hom =
    reverseNegativeTwoTransition ≫
      restrictComparisonOver (overlapLeChart 1) (positiveBoundaryFrame hne hn hu 1).hom

/-- The negative Cartier frames have the prescribed degree-minus-two transition.

[source] Stacks01MS
[locator] Lemma 27.10.2, standard local generators for positive and negative twists.
[relation] specified_specialization
[source] Stacks01MT
[locator] Lemma 27.10.3, invertible twists when degree-one standard opens cover.
[relation] specified_specialization
[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), local meromorphic equations modulo local units.
[relation] specified_specialization
[source] Stacks01X5
[locator] Lemma 31.26.3, function-field realization on integral schemes.
[relation] specified_specialization
[status] statement
[scope] The equality is frame0 = y^2 frame1 on the actual overlap: y/x = y^2. This is the transition used by the independently specified negative twist datum.
-/
def negativeBoundaryTransitionStatement : Prop :=
  restrictComparisonOver (overlapLeChart 0) (negativeBoundaryFrame hne hn hu 0).hom =
    negativeTwoTransition ≫
      restrictComparisonOver (overlapLeChart 1) (negativeBoundaryFrame hne hn hu 1).hom

/-- The actual negative Cartier sheaf with its specified degree-minus-two descent frames.

[source] Stacks01MS
[locator] Lemma 27.10.2, standard local generators for positive and negative twists.
[relation] specified_specialization
[source] Stacks01MT
[locator] Lemma 27.10.3, invertible twists when degree-one standard opens cover.
[relation] specified_specialization
[source] ToricContinuation20261128
[locator] Toric/ProjectiveLineCanonicalOverlapStatements.lean, NegativeTwoTwistData.
[relation] same_batch_definition_dependency
[status] definition
[scope] This conditional construction requires exactly the named transition proof. It shows how the actual Cartier sheaf supplies the independent twist datum once the target is proved.
-/
def boundaryNegativeTwoTwistData (ht : negativeBoundaryTransitionStatement hne hn hu) :
    NegativeTwoTwistData where
  sheaf := cartierSheaf X (-boundaryCartier hne hn hu)
  frame := negativeBoundaryFrame hne hn hu
  transition := ht

/-- The negative boundary Cartier sheaf is uniquely the specified framed degree-minus-two twist.

[source] Stacks01MS
[locator] Lemma 27.10.2, standard local generators for positive and negative twists.
[relation] specified_specialization
[source] Stacks01MT
[locator] Lemma 27.10.3, invertible twists when degree-one standard opens cover.
[relation] specified_specialization
[source] Stacks00AN
[locator] Lemma 6.33.4, equivalence with sheaf gluing data and fully faithful descent.
[relation] specified_specialization
[status] statement
[scope] The comparison is unique only after fixing its formulas on both actual chart frames. No canonical-sheaf isomorphism is hidden in the twist datum.
-/
def boundaryTwistComparisonStatement (T : NegativeTwoTwistData) : Prop :=
  ∃! e : cartierSheaf X (-boundaryCartier hne hn hu) ≅ T.sheaf,
    ∀ i : Fin 2, (negativeBoundaryFrame hne hn hu i).hom ≫
      e.hom.over (standardSchemeChart i) = (T.frame i).hom

/-- The negative boundary Cartier sheaf is uniquely the actual top-form sheaf with the normalized local formula.

[source] CLS2011
[locator] Theorem 8.2.3, pp.366-367, canonical divisor is minus the toric boundary.
[relation] specified_specialization
[source] Stacks0FUK
[locator] Lemma 50.11.2, proof identifying the projective-space top-form sheaf with O(-n-1).
[relation] specified_specialization
[source] ToricContinuation20261128
[locator] Toric/ProjectiveLineCanonicalOverlapStatements.lean, normalizedChartDifferentialFrame and firstExteriorComparison.
[relation] same_batch_definition_dependency
[status] statement
[scope] The formula is x maps to dx on U1 and y maps to -dy on U0. The first-exterior comparison is the specified actual morphism, so the exterior-form sheaf is not silently identified with differentials.
-/
def boundaryCanonicalComparisonStatement : Prop :=
  ∃! e : cartierSheaf X (-boundaryCartier hne hn hu) ≅ projectiveLineTopFormsSheaf,
    ∀ i : Fin 2, (negativeBoundaryFrame hne hn hu i).hom ≫
      e.hom.over (standardSchemeChart i) ≫
        (firstExteriorComparison projectiveLineDifferentialSheaf).over
          (standardSchemeChart i) = normalizedChartDifferentialFrame i

/-- The actual canonical rational section 1 in the positive boundary Cartier sheaf.

[source] Stacks0C4S
[locator] Definition 31.15.1(2), canonical section of an effective Cartier divisor.
[relation] specified_specialization
[source] Stacks01X0
[locator] Lemma 31.15.10(1)-(2), effective divisors and regular sections.
[relation] specified_specialization
[source] ToricBaseline20261125
[locator] Toric/FanoPairStatements.lean, effectiveCanonicalSection.
[relation] existing_definition_reuse
[status] definition
[scope] The actual section uses an explicit proof of the named effectivity target. Its identification with the homogeneous quadratic is the separate local-coefficient statement below.
-/
def boundaryQuadraticSection (hD : boundaryEffectivityStatement hne hn hu) :
    cartierSections X (boundaryCartier hne hn hu) ⊤ :=
  effectiveCanonicalSection X (boundaryCartier hne hn hu) hD

/-- The actual Cartier canonical section has the prescribed homogeneous-quadratic coefficient on each chart.

[source] Stacks0C4S
[locator] Definition 31.15.1(2), canonical section of an effective Cartier divisor.
[relation] specified_specialization
[source] Stacks01X0
[locator] Lemma 31.15.10(1)-(2), effective divisors and regular sections.
[relation] specified_specialization
[source] Stacks01MS
[locator] Lemma 27.10.2, standard local generators for positive and negative twists.
[relation] specified_specialization
[source] Stacks01MT
[locator] Lemma 27.10.3, invertible twists when degree-one standard opens cover.
[relation] specified_specialization
[source] ToricBaseline20261125
[locator] Toric/CartierAmplenessStatements.lean, localCoefficientEquiv; Toric/CartierSheafStatements.lean, cartierRestriction.
[relation] existing_definition_reuse
[status] statement
[scope] The equality is in the actual chart section ring: the coefficient of rational section 1 is X0 X1 / Xi^2, hence x or y by the earlier named identity.
-/
def boundarySectionLocalCoefficientStatement
    (hD : boundaryEffectivityStatement hne hn hu) (i : Fin 2) : Prop :=
  localCoefficientEquiv X (boundaryCartier hne hn hu) (standardSchemeChart i)
    (boundaryEquation hne hn i)
    (fromPresentation_represents X (boundaryPresentation hne hn hu) i)
    (cartierRestriction X (boundaryCartier hne hn hu)
      (homOfLE (show standardSchemeChart i ≤ ⊤ from le_top))
      (boundaryQuadraticSection hne hn hu hD)) = boundaryQuadraticLocalSection i

/-- The actual canonical-section nonvanishing open is the fixed homogeneous torus open.

[source] Stacks0C4S
[locator] Definition 31.15.1(2), canonical section of an effective Cartier divisor.
[relation] specified_specialization
[source] Stacks01X0
[locator] Lemma 31.15.10(1)-(2), effective divisors and regular sections.
[relation] specified_specialization
[source] Stacks01CY
[locator] Lemma 17.25.10, nonvanishing open of a section of an invertible sheaf.
[relation] specified_specialization
[source] ToricBaseline20261125
[locator] Toric/ProjectiveLineGeometryStatements.lean, schemeTorusOpen.
[relation] existing_definition_reuse
[status] statement
[scope] This is equality of actual opens, hence fixes the actual open complement scheme. No claim of a closed-subscheme zero-locus construction is included.
-/
def boundaryNonvanishingStatement
    (hD : boundaryEffectivityStatement hne hn hu) : Prop :=
  nonvanishingOpen X (boundaryCartier hne hn hu)
    (boundaryQuadraticSection hne hn hu hD) = W

/-- The constructed boundary has the concrete Cartier-section ampleness property.

[source] Stacks01Q3
[locator] Proposition 28.27.13(1) and (4), affine nonvanishing basis criterion.
[relation] specified_specialization
[source] Stacks01PT
[locator] Lemma 28.27.2, positive tensor powers preserve ampleness.
[relation] specified_specialization
[source] CLS2011
[locator] Theorem 6.1.14, p.271, toric ampleness criterion applied to the projective-line boundary.
[relation] specified_specialization
[status] statement
[scope] The positive boundary corresponds by its explicit transitions to degree two. This target uses actual sections of O(nD) and affine nonvanishing bases; the general tensor-power bridge remains separately stated.
-/
def boundaryAmpleStatement : Prop :=
  CartierAffineBasisAmple X (boundaryCartier hne hn hu)

variable [SmoothOfRelativeDimension 1 projectiveLineStructureMap]

/-- The actual effective-boundary divisor has the actual anticanonical sheaf class.

[source] CLS2011
[locator] Theorem 8.2.3, pp.366-367, canonical divisor is minus the toric boundary.
[relation] specified_specialization
[source] Stacks0FUK
[locator] Lemma 50.11.2, proof identifying the projective-space top-form sheaf with O(-n-1).
[relation] specified_specialization
[source] ToricBaseline20261125
[locator] Toric/FanoPairStatements.lean, IsAnticanonicalDivisor; Toric/GlobalDifferentialStatements.lean, smoothRelativeCanonicalSheaf.
[relation] existing_definition_reuse
[status] statement
[scope] The explicit smooth-relative-dimension hypothesis gives the meaning of the constructed smooth canonical sheaf. The predicate quantifies an actual module-sheaf isomorphism O(-D) to that sheaf.
-/
def boundaryAnticanonicalStatement : Prop :=
  IsAnticanonicalDivisor X projectiveLineStructureMap 1 (boundaryCartier hne hn hu)

/-- The actual projective-line boundary is a concrete effective anticanonical Fano pair.

[source] CLS2011
[locator] Theorem 8.2.3, pp.366-367, canonical divisor is minus the toric boundary.
[relation] specified_specialization
[source] Stacks0FUK
[locator] Lemma 50.11.2, proof identifying the projective-space top-form sheaf with O(-n-1).
[relation] specified_specialization
[source] CLS2011
[locator] Definition 8.3.1, p.379, smooth projective anticanonical ampleness convention.
[relation] specified_specialization
[source] Stacks01Q3
[locator] Proposition 28.27.13(1) and (4), affine nonvanishing basis formulation.
[relation] specified_specialization
[source] ToricBaseline20261125
[locator] Toric/FanoPairStatements.lean, IsFanoPair.
[relation] existing_definition_reuse
[status] statement
[scope] The conclusion packages actual properness, effectivity, the canonical sheaf isomorphism and the concrete Cartier ampleness predicate. Integrality, smooth relative dimension and the stated divisor-construction inputs stay explicit; no SYZ or mirror-duality assertion is included.
-/
def boundaryFanoPairStatement : Prop :=
  IsFanoPair X projectiveLineStructureMap 1 (boundaryCartier hne hn hu)

end Toric.ProjectiveLineBoundaryStatements
