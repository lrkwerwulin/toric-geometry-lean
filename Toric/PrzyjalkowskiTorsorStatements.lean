module
public import Toric.Scheme
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Scheme-theoretic torsors and the section argument in Lemma 7.45

A free action on complex points alone is insufficient to justify a scheme
isomorphism. The exact bridge used here is the isomorphism
G x_S X -> X x_S X, (g,x) |-> (gx,x), of Stacks 0498. The section
trivialization is Stacks 0499 and specializes to the torus quotient argument
of review Lemma 7.45. All group objects, actions and regular functions are
actual mathlib objects. Proposition-valued targets do not supply proofs.
-/

@[expose] public noncomputable section

namespace Toric.PrzyjalkowskiTorsorStatements

open CategoryTheory AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory

attribute [local instance] Over.cartesianMonoidalCategory

variable {S : Scheme} (G X : Over S) [GrpObj G] [ModObj G X]

/-- The action comparison morphism (g,x) maps to (gx,x).
[source] Stacks0498; MathlibPinned
[locator] Stacks Definition 39.11.1, tag 0498; CategoryTheory.ModObj and Over.cartesianMonoidalCategory.
[relation] existing_objects_coordinate_implementation
[status] definition; actual morphism of schemes over S.
[scope] The group and action laws are the actual mathlib GrpObj and ModObj typeclasses, not predicates on complex points.
-/
def principalActionComparison : G ⊗ X ⟶ X ⊗ X :=
  lift (ModObj.smul (M := G) (X := X)) (snd G X)

/-- The precise scheme-theoretic pseudo-torsor condition.
[source] Stacks0498
[locator] Definition 39.11.1, tag 0498.
[relation] direct_formal_definition
[status] definition; actual isomorphism predicate.
[scope] The comparison map is required to be an isomorphism over S. Local nonemptiness is not built into a pseudo-torsor; a section supplies it later.
-/
def IsSchemePseudoTorsor : Prop := IsIso (principalActionComparison G X)

/-- Scheme-theoretic freeness via the comparison map being a monomorphism.
[source] Stacks0498; Przyjalkowski2018v2
[locator] Stacks Definition 39.11.1; review Lemma 7.45, free action hypothesis.
[relation] clarification_of_scheme_theoretic_freeness
[status] definition; actual categorical monomorphism condition.
[scope] This is stronger information than freeness only on complex-valued points; transitivity is a separate pseudo-torsor condition.
-/
def IsSchemeTheoreticallyFree : Prop := Mono (principalActionComparison G X)

/-- The map g maps to g acting on the chosen section.
[source] Stacks0499; Przyjalkowski2018v2
[locator] Lemma 39.11.2, tag 0499; Lemma 7.45.
[relation] direct_morphism_construction
[status] definition; actual morphism over S.
[scope] A section is a morphism from the terminal object of Over S, so its composition with the structure map is checked by the category.
-/
def sectionOrbitMap (σ : 𝟙_ (Over S) ⟶ X) : G ⟶ X :=
  lift (𝟙 G) (toUnit G ≫ σ) ≫ ModObj.smul (M := G) (X := X)

/-- The section trivialization theorem with its exact scheme hypothesis.
[source] Stacks0499; Przyjalkowski2018v2
[locator] Stacks Lemma 39.11.2(2), tag 0499; review Lemma 7.45.
[relation] literature_statement
[status] statement; proposition defined without proof.
[scope] It gives an isomorphism of actual schemes over S, not merely a bijection of closed points.
-/
def sectionTrivializationStatement (σ : 𝟙_ (Over S) ⟶ X) : Prop :=
  IsSchemePseudoTorsor G X → IsIso (sectionOrbitMap G X σ)

/-- Packaging a proved section-orbit isomorphism as an actual isomorphism.
[source] Stacks0499; MathlibPinned
[locator] Lemma 39.11.2(2); CategoryTheory.asIso.
[relation] proof_parameterized_construction
[status] definition; actual isomorphism.
[scope] The IsIso witness is an explicit parameter; this definition does not assume the unproved trivialization statement.
-/
def sectionTrivialization (σ : 𝟙_ (Over S) ⟶ X)
    (h : IsIso (sectionOrbitMap G X σ)) : G ≅ X :=
  letI := h
  asIso (sectionOrbitMap G X σ)

/-- Simply transitive action on all scheme-valued points.
[source] Stacks0499
[locator] Lemma 39.11.2(1), tag 0499.
[relation] functor_of_points_formulation
[status] definition; quantified actual morphism condition.
[scope] Quantifies every scheme T over S, not only Spec C; empty X(T) makes the condition vacuous as required for a pseudo-torsor.
-/
def IsSimplyTransitiveOnSchemePoints : Prop :=
  ∀ T : Over S, ∀ x y : T ⟶ X,
    ∃! g : T ⟶ G, lift g x ≫ ModObj.smul (M := G) (X := X) = y

/-- Equivalence between the isomorphism definition and functor-of-points definition.
[source] Stacks0499
[locator] Lemma 39.11.2(1), tag 0499.
[relation] literature_statement
[status] statement; proposition defined without proof.
[scope] The quantification over all test schemes is essential.
-/
def pseudoTorsorPointsComparisonStatement : Prop :=
  IsSchemePseudoTorsor G X ↔ IsSimplyTransitiveOnSchemePoints G X

/-- The pseudo-torsor condition implies scheme-theoretic freeness.
[source] Stacks0498; MathlibPinned
[locator] Definition 39.11.1; every isomorphism is a monomorphism.
[relation] derived_well_definedness
[status] statement; proposition defined without proof.
[scope] This records one direction; freeness alone is not asserted sufficient.
-/
def pseudoTorsorFreeStatement : Prop :=
  IsSchemePseudoTorsor G X → IsSchemeTheoreticallyFree G X

/-- A character represented by an invertible global regular function.
[source] Przyjalkowski2018v2; Stacks0498
[locator] Lemma 7.45, character chi; group multiplication and unit diagrams.
[relation] global_regular_function_implementation
[status] definition; exact multiplicativity and unit equations.
[scope] The character is a unit of the actual global section ring. Both equations live in actual global sections on fibre products and the base.
-/
def IsGlobalUnitCharacter (χ : Γ(G.left, ⊤)ˣ) : Prop :=
  ((MonObj.mul (X := G)).left.appTop).hom (χ : Γ(G.left, ⊤)) =
    ((fst G G).left.appTop).hom (χ : Γ(G.left, ⊤)) *
      ((snd G G).left.appTop).hom (χ : Γ(G.left, ⊤)) ∧
  ((MonObj.one (X := G)).left.appTop).hom (χ : Γ(G.left, ⊤)) = 1

/-- Semi-invariance as an equality of actual pulled-back regular functions.
[source] Przyjalkowski2018v2; PSh2015bV3
[locator] Lemma 7.45; PSh2015bV3 Lemma 3.1.
[relation] scheme_theoretic_restatement
[status] definition; equality in the actual global section ring.
[scope] This avoids checking the equality only on complex points or assuming the scheme reduced without stating it.
-/
def IsSemiInvariantFunction (χ : Γ(G.left, ⊤)ˣ) (F : Γ(X.left, ⊤)) : Prop :=
  ((ModObj.smul (M := G) (X := X)).left.appTop).hom F =
    ((fst G X).left.appTop).hom (χ : Γ(G.left, ⊤)) *
      ((snd G X).left.appTop).hom F

/-- The descended coefficient is restriction of the regular function to the section.
[source] Przyjalkowski2018v2; PSh2015bV3
[locator] Lemma 7.45; PSh2015bV3 Lemma 3.1.
[relation] explicit_regular_function_construction
[status] definition; actual pullback of global sections.
[scope] Its target is the actual base section ring, not a freely chosen function.
-/
def sectionCoefficient (σ : 𝟙_ (Over S) ⟶ X) (F : Γ(X.left, ⊤)) : Γ(S, ⊤) :=
  (σ.left.appTop).hom F

/-- Lemma 7.45's semi-invariant factorization under the section orbit map.
[source] Przyjalkowski2018v2; PSh2015bV3; Stacks0499
[locator] Lemma 7.45; PSh2015bV3 Lemma 3.1; Stacks Lemma 39.11.2(2).
[relation] literature_statement_with_actual_global_sections
[status] statement; proposition defined without proof.
[scope] Together with sectionTrivializationStatement this is the claimed factorization under an isomorphism. The equality itself follows from semi-invariance even before assuming a pseudo-torsor.
-/
def semiInvariantSectionFactorizationStatement (σ : 𝟙_ (Over S) ⟶ X)
    (χ : Γ(G.left, ⊤)ˣ) (F : Γ(X.left, ⊤)) : Prop :=
  IsSemiInvariantFunction G X χ F →
    ((sectionOrbitMap G X σ).left.appTop).hom F =
      (χ : Γ(G.left, ⊤)) * (G.hom.appTop).hom (sectionCoefficient X σ F)

/-- Categorical quotient property supplied by a pseudo-torsor with section.
[source] Stacks0499; Przyjalkowski2018v2
[locator] Stacks Lemma 39.11.2; review Lemma 7.45, X/T quotient.
[relation] derived_quotient_universal_property
[status] statement; proposition defined without proof.
[scope] This universal property is for actual invariant scheme morphisms over the base.
-/
def sectionQuotientUniversalStatement (_σ : 𝟙_ (Over S) ⟶ X) : Prop :=
  IsSchemePseudoTorsor G X →
    ∀ (Z : Over S) (f : X ⟶ Z),
      ModObj.smul (M := G) (X := X) ≫ f = snd G X ≫ f →
        ∃! g : 𝟙_ (Over S) ⟶ Z, toUnit X ≫ g = f

end Toric.PrzyjalkowskiTorsorStatements
