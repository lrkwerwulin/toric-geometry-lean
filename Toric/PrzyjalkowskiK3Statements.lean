module
public import Toric.PrzyjalkowskiTameStatements
public import Toric.PrzyjalkowskiSheafCohomologyStatements
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk

/-!
# K3 surfaces, actual generic fibers and elliptic fibrations with section
Both the K3 irregularity and elliptic genus are defined by actual derived
cohomology modules. The generic fiber is the pullback over the actual function
field of the projective line. A section is an actual scheme morphism.
This module does not substitute an abstract Weierstrass point type for that fiber.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Toric.PrzyjalkowskiK3Statements
open GlobalDifferentialStatements PrzyjalkowskiTameStatements
open PrzyjalkowskiLogCompactificationStatements PrzyjalkowskiSheafCohomologyStatements
open ProjectiveLineGeometryStatements
universe u
/-- An algebraic complex K3 surface is smooth, proper, integral, has H^1(O)=0 and trivial canonical sheaf.

[source] Przyjalkowski2018v2; Huybrechts2016; Stacks072J; AxiomStacksF56a316
[locator] Section 5.4.2, Definition 5.33; Huybrechts Chapter 1, Definition 1.1.
[relation] actual_scheme_and_cohomology_implementation
[status] definition; actual mathematical object or predicate.
[scope] Proper algebraic K3 convention; projectivity is a separate characteristic-zero theorem, not inserted into the definition.
-/
def IsK3Surface {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  IsIntegral X ∧ IsProper s ∧ SmoothOfRelativeDimension 2 s ∧
    Subsingleton (structureModuleCohomology s 1) ∧
      Nonempty (relativeFormsSheaf s 2 ≅ SheafOfModules.unit X.ringCatSheaf)

/-- A genuine smooth proper pointed genus-one curve over a field.

[source] Stacks072J; Stacks0BY6; AxiomStacksF56a316
[locator] Stacks Section 105.2, tag 072J; Section 53.8, tag 0BY6.
[relation] actual_scheme_and_cohomology_implementation
[status] definition; actual mathematical object or predicate.
[scope] Includes geometrically connectedness, actual H^0/H^1 dimensions, and a rational identity section.
-/
def IsEllipticCurve {k : Type u} [Field k] {E : Scheme.{u}}
    (s : E ⟶ Spec (CommRingCat.of k)) (o : Spec (CommRingCat.of k) ⟶ E) : Prop :=
  IsProper s ∧ SmoothOfRelativeDimension 1 s ∧ GeometricallyConnected s ∧
    Module.finrank k (structureModuleCohomology s 0) = 1 ∧
    curveGenus s = 1 ∧ o ≫ s = 𝟙 _

/-- The base projective line has the integrality needed for its function field.

[source] Stacks01ND; ToricLocal20261125
[locator] Stacks Section 27.13; actual projectiveLineScheme.
[relation] actual_scheme_and_cohomology_implementation
[status] statement; target proposition, no proof supplied.
[scope] Explicit well-definedness target for subsequent function-field constructions.
-/
def projectiveLineIntegralStatement : Prop := IsIntegral projectiveLineScheme

/-- Canonical generic-point morphism, using the actual generic stalk.

[source] Mathlib401d
[locator] Mathlib AlgebraicGeometry.FunctionField and Scheme.fromSpecStalk.
[relation] actual_scheme_and_cohomology_implementation
[status] definition; actual mathematical object or predicate.
[scope] Actual scheme morphisms and actual right-derived sheaf cohomology; no numerical genus is supplied.
-/
def genericPointMorphism (B : Scheme.{u}) [IsIntegral B] :
    Spec (CommRingCat.of B.functionField) ⟶ B :=
  B.fromSpecStalk (genericPoint B)

/-- The scheme-theoretic generic fiber, retaining its natural base field.

[source] Przyjalkowski2018v2; Huybrechts2016; Stacks072J; AxiomStacksF56a316
[locator] Section 5.4.2, Definition 5.33; Huybrechts Chapter 1, Definition 1.1.
[relation] actual_scheme_and_cohomology_implementation
[status] definition; actual mathematical object or predicate.
[scope] Actual scheme morphisms and actual right-derived sheaf cohomology; no numerical genus is supplied.
-/
def genericFiber {X B : Scheme.{u}} [IsIntegral B] (π : X ⟶ B) : Scheme.{u} :=
  pullback π (genericPointMorphism B)

/-- Structural map of the actual generic fiber.

[source] Przyjalkowski2018v2; Huybrechts2016; Stacks072J; AxiomStacksF56a316
[locator] Section 5.4.2, Definition 5.33; Huybrechts Chapter 1, Definition 1.1.
[relation] actual_scheme_and_cohomology_implementation
[status] definition; actual mathematical object or predicate.
[scope] Actual scheme morphisms and actual right-derived sheaf cohomology; no numerical genus is supplied.
-/
def genericFiberStructureMap {X B : Scheme.{u}} [IsIntegral B] (π : X ⟶ B) :
    genericFiber π ⟶ Spec (CommRingCat.of B.functionField) :=
  pullback.snd π (genericPointMorphism B)

/-- Base-change of the actual section to the actual generic fiber.

[source] Przyjalkowski2018v2; Huybrechts2016; Stacks072J; AxiomStacksF56a316
[locator] Section 5.4.2, Definition 5.33; Huybrechts Chapter 1, Definition 1.1.
[relation] actual_scheme_and_cohomology_implementation
[status] definition; actual mathematical object or predicate.
[scope] Actual scheme morphisms and actual right-derived sheaf cohomology; no numerical genus is supplied.
-/
def genericFiberSection {X B : Scheme.{u}} [IsIntegral B]
    (π : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ π = 𝟙 B) :
    Spec (CommRingCat.of B.functionField) ⟶ genericFiber π :=
  pullback.lift (genericPointMorphism B ≫ σ) (𝟙 _)
    (by simp only [Category.assoc, hσ, Category.comp_id, Category.id_comp])

/-- Definition 5.33 as an actual K3 fibration and actual pointed generic elliptic curve.

[source] Przyjalkowski2018v2; Huybrechts2016; Stacks072J; AxiomStacksF56a316
[locator] Section 5.4.2, Definition 5.33; Huybrechts Chapter 1, Definition 1.1.
[relation] actual_scheme_and_cohomology_implementation
[status] definition; actual mathematical object or predicate.
[scope] The required integrality of the projective line is a visible instance; it has its own stated target above.
-/
def IsEllipticK3WithSection [IsIntegral projectiveLineScheme] {X : Scheme.{0}}
    (π : X ⟶ projectiveLineScheme) (σ : projectiveLineScheme ⟶ X) : Prop :=
  IsK3Surface (π ≫ projectiveLineStructureMap) ∧
    ∃ hσ : σ ≫ π = 𝟙 _,
      IsEllipticCurve (genericFiberStructureMap π) (genericFiberSection π σ hσ)

/-- The base-changed point really is a section.

[source] Przyjalkowski2018v2; Huybrechts2016; Stacks072J; AxiomStacksF56a316
[locator] Section 5.4.2, Definition 5.33; Huybrechts Chapter 1, Definition 1.1.
[relation] actual_scheme_and_cohomology_implementation
[status] statement; target proposition, no proof supplied.
[scope] Actual scheme morphisms and actual right-derived sheaf cohomology; no numerical genus is supplied.
-/
def genericFiberSectionLawStatement {X B : Scheme.{u}} [IsIntegral B]
    (π : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ π = 𝟙 B) : Prop :=
  genericFiberSection π σ hσ ≫ genericFiberStructureMap π = 𝟙 _

/-- Proof independence of the generic section.

[source] Przyjalkowski2018v2; Huybrechts2016; Stacks072J; AxiomStacksF56a316
[locator] Section 5.4.2, Definition 5.33; Huybrechts Chapter 1, Definition 1.1.
[relation] actual_scheme_and_cohomology_implementation
[status] statement; target proposition, no proof supplied.
[scope] Actual scheme morphisms and actual right-derived sheaf cohomology; no numerical genus is supplied.
-/
def genericFiberSectionProofIndependentStatement {X B : Scheme.{u}} [IsIntegral B]
    (π : X ⟶ B) (σ : B ⟶ X) (hσ hσ' : σ ≫ π = 𝟙 B) : Prop :=
  genericFiberSection π σ hσ = genericFiberSection π σ hσ'

/-- The structure-sheaf dimensions of a K3 surface.

[source] Przyjalkowski2018v2; Huybrechts2016; Stacks072J; AxiomStacksF56a316
[locator] Huybrechts Chapter 1, Section 1; Serre duality consequence.
[relation] actual_scheme_and_cohomology_implementation
[status] statement; target proposition, no proof supplied.
[scope] H^2=1 requires duality; it is not made part of the K3 definition.
-/
def k3StructureCohomologyStatement {X : Scheme.{0}}
    (s : X ⟶ Spec (CommRingCat.of ℂ)) (_hX : IsK3Surface s) : Prop :=
  Module.finrank ℂ (structureModuleCohomology s 0) = 1 ∧
    Module.finrank ℂ (structureModuleCohomology s 1) = 0 ∧
    Module.finrank ℂ (structureModuleCohomology s 2) = 1

/-- Proper algebraic K3 surfaces over C are projective.

[source] Przyjalkowski2018v2; Huybrechts2016; Stacks072J; AxiomStacksF56a316
[locator] Huybrechts Chapter 1, basic algebraic K3 facts.
[relation] actual_scheme_and_cohomology_implementation
[status] statement; target proposition, no proof supplied.
[scope] This is an algebraic-scheme assertion; nonalgebraic compact complex K3 surfaces are not in its domain.
-/
def k3ProjectiveStatement {X : Scheme.{0}}
    (s : X ⟶ Spec (CommRingCat.of ℂ)) (_hX : IsK3Surface s) : Prop :=
  IsProjectiveOverComplex s

/-- Finite dimensionality needed for K3 Hodge numbers.

[source] Stacks02O3; ToricLocal20261125
[locator] Stacks Lemma 30.19.2; smooth differentials.
[relation] actual_scheme_and_cohomology_implementation
[status] statement; target proposition, no proof supplied.
[scope] Actual scheme morphisms and actual right-derived sheaf cohomology; no numerical genus is supplied.
-/
def k3FormsFiniteStatement {X : Scheme.{0}}
    (s : X ⟶ Spec (CommRingCat.of ℂ)) (_hX : IsK3Surface s) (p q : ℕ) : Prop :=
  FiniteDimensional ℂ (sheafCohomology s (relativeFormsSheaf s q) p)

/-- The K3 fibration is proper and flat.

[source] Przyjalkowski2018v2; Huybrechts2016; Stacks072J; AxiomStacksF56a316
[locator] Definition 5.33; properness over C and flatness over a smooth curve.
[relation] actual_scheme_and_cohomology_implementation
[status] statement; target proposition, no proof supplied.
[scope] Flatness is a target deduced from the actual surface, base curve and nonconstant generic fiber; it is not presumed as an unrelated field.
-/
def ellipticFibrationProperFlatStatement [IsIntegral projectiveLineScheme]
    {X : Scheme.{0}} (π : X ⟶ projectiveLineScheme)
    (σ : projectiveLineScheme ⟶ X) (_h : IsEllipticK3WithSection π σ) : Prop :=
  IsProper π ∧ Flat π

/-- All scheme-theoretic fibers have arithmetic genus one.

[source] Przyjalkowski2018v2; Huybrechts2016; Stacks072J; AxiomStacksF56a316
[locator] Section 5.4.2; flat proper family invariance of arithmetic genus.
[relation] actual_scheme_and_cohomology_implementation
[status] statement; target proposition, no proof supplied.
[scope] Singular fibers remain actual schemes; geometric smooth genus is not substituted.
-/
def ellipticFibersGenusOneStatement [IsIntegral projectiveLineScheme]
    {X : Scheme.{0}} (π : X ⟶ projectiveLineScheme)
    (σ : projectiveLineScheme ⟶ X) (_h : IsEllipticK3WithSection π σ) : Prop :=
  ∀ b : projectiveLineScheme, curveGenus (π.fiberToSpecResidueField b) = 1

end Toric.PrzyjalkowskiK3Statements
