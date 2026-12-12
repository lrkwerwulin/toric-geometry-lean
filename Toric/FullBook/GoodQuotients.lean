module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Good and geometric quotients

The three clauses of CLS Definition 5.0.5 use the actual structure-sheaf
pullback and the actual Zariski topology. Invariant sections are compared
after restriction to common opens, so no transport across an unproved
equality of opens is hidden in the definition.
-/

@[expose] public noncomputable section
namespace Toric.FullBook.GoodQuotients

open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {G : Type u} [Group G] {X Y : Scheme}

/-- [source] CLS2011 [locator] §5.0, group actions by morphisms.
[status] definition [scope] actual scheme automorphisms with the group laws. -/
abbrev Action (G : Type u) [Group G] (X : Scheme) := G →* Aut X

/-- [source] CLS2011 [locator] Definition 5.0.5, invariant morphism.
[status] definition [scope] equality of the actual composed scheme morphisms. -/
def IsInvariantMorphism (ρ : Action G X) (q : X ⟶ Y) : Prop :=
  ∀ g, (ρ g).asIso.hom ≫ q = q

/-- [source] CLS2011 [locator] Definition 5.0.5, invariant subsets.
[status] definition [scope] each actual automorphism carries the set onto itself. -/
def IsInvariantSet (ρ : Action G X) (S : Set X) : Prop :=
  ∀ g, (ρ g).asIso.hom '' S = S

/-- [source] CLS2011 [locator] Definition 5.0.5(a), invariant regular functions.
[status] definition [scope] actual structure-sheaf sections and pullbacks,
compared on W intersect g^-1(W). On an invariant W this is precisely invariance on W. -/
def IsInvariantSection (ρ : Action G X) (W : X.Opens) (s : Γ(X, W)) : Prop :=
  ∀ g : G,
    X.presheaf.map (homOfLE (show W ⊓ ((ρ g).asIso.hom ⁻¹ᵁ W) ≤
      (ρ g).asIso.hom ⁻¹ᵁ W from inf_le_right)).op ((ρ g).asIso.hom.app W s) =
    X.presheaf.map (homOfLE (show W ⊓ ((ρ g).asIso.hom ⁻¹ᵁ W) ≤ W from inf_le_left)).op s

/-- [source] CLS2011 [locator] Definition 5.0.5.
[status] definition [scope] all three clauses: the canonical pullback
identifies functions with invariant functions, invariant closed sets have
closed images, and disjoint invariant closed sets have disjoint images. -/
def IsGoodQuotient (ρ : Action G X) (q : X ⟶ Y) : Prop :=
  IsInvariantMorphism ρ q ∧
  (∀ U : Y.Opens, Function.Injective (q.app U).hom ∧
    Set.range (q.app U).hom = {s | IsInvariantSection ρ (q ⁻¹ᵁ U) s}) ∧
  (∀ S : Set X, IsClosed S → IsInvariantSet ρ S → IsClosed (q '' S)) ∧
  (∀ S T : Set X, IsClosed S → IsClosed T → IsInvariantSet ρ S →
    IsInvariantSet ρ T → Disjoint S T → Disjoint (q '' S) (q '' T))

/-- [source] CLS2011 [locator] Theorem 5.0.6(a), categorical universal property.
[status] definition [scope] every invariant scheme morphism uniquely descends;
the category here is schemes, explicitly recorded rather than arbitrary set maps. -/
def IsCategoricalQuotient (ρ : Action G X) (q : X ⟶ Y) : Prop :=
  IsInvariantMorphism ρ q ∧ ∀ (Z : Scheme) (f : X ⟶ Z),
    IsInvariantMorphism ρ f → ∃! h : Y ⟶ Z, q ≫ h = f

/-- [source] CLS2011 [locator] Theorem 5.0.6(a), scheme version.
[status] statement [scope] universal descent for the actual morphisms;
the source states the corresponding result in its category of varieties. -/
def categoricalStatement (ρ : Action G X) (q : X ⟶ Y) : Prop :=
  IsGoodQuotient ρ q → IsCategoricalQuotient ρ q

/-- [source] CLS2011 [locator] Theorem 5.0.6(b).
[status] statement [scope] surjectivity on the actual underlying scheme spaces. -/
def surjectiveStatement (ρ : Action G X) (q : X ⟶ Y) : Prop :=
  IsGoodQuotient ρ q → Function.Surjective q

/-- [source] CLS2011 [locator] Theorem 5.0.6(c).
[status] statement [scope] the actual Zariski topology is the quotient topology. -/
def quotientTopologyStatement (ρ : Action G X) (q : X ⟶ Y) : Prop :=
  IsGoodQuotient ρ q → ∀ U : Set Y, IsOpen U ↔ IsOpen (q ⁻¹' U)

/-- [source] CLS2011 [locator] §5.0, orbit closures.
[status] definition [scope] actual orbit in the scheme's topological space. -/
def orbit (ρ : Action G X) (x : X) : Set X := {y | ∃ g, (ρ g).asIso.hom x = y}

/-- [source] CLS2011 [locator] Theorem 5.0.6(e), closed-point version.
[status] statement [scope] the source's variety points are represented by
closed points; closedness of their images is kept explicit for general schemes. -/
def orbitClosureStatement (ρ : Action G X) (q : X ⟶ Y) : Prop :=
  IsGoodQuotient ρ q → ∀ x y : X,
    IsClosed ({x} : Set X) → IsClosed ({y} : Set X) →
    IsClosed ({q x} : Set Y) → IsClosed ({q y} : Set Y) →
      (q x = q y ↔ (closure (orbit ρ x) ∩ closure (orbit ρ y)).Nonempty)

/-- [source] CLS2011 [locator] §5.0, geometric quotient.
[status] definition [scope] a good quotient whose fibers on closed variety
points are exactly orbits. It does not assert a complex-point orbit formula
for nonclosed generic scheme points. -/
def IsGeometricQuotient (ρ : Action G X) (q : X ⟶ Y) : Prop :=
  IsGoodQuotient ρ q ∧ ∀ x y : X,
    IsClosed ({x} : Set X) → IsClosed ({y} : Set X) →
      (q x = q y ↔ ∃ g : G, (ρ g).asIso.hom x = y)

/-- [source] CLS2011 [locator] Theorem 5.0.6(d), restriction of the action.
[status] definition [scope] the actual open immersion intertwines the
given action with the action on the open subscheme. -/
def IsRestrictedAction (ρ : Action G X) (W : X.Opens) (τ : Action G W.toScheme) : Prop :=
  ∀ g, (τ g).asIso.hom ≫ W.ι = W.ι ≫ (ρ g).asIso.hom

/-- [source] CLS2011 [locator] Theorem 5.0.6(d).
[status] statement [scope] the canonical restricted morphism has a good
quotient structure under the restricted original action. -/
def restrictionStatement (ρ : Action G X) (q : X ⟶ Y) : Prop :=
  IsGoodQuotient ρ q → ∀ U : Y.Opens,
    ∃ τ : Action G (q ⁻¹ᵁ U).toScheme,
      IsRestrictedAction ρ (q ⁻¹ᵁ U) τ ∧ IsGoodQuotient τ (q ∣_ U)

/-- [source] CLS2011 [locator] Proposition 5.0.11(b).
[status] definition [scope] the geometric quotient is the canonical
restriction, and the action must restrict the specified original action. -/
def HasGeometricRestriction (ρ : Action G X) (q : X ⟶ Y) (U : Y.Opens) : Prop :=
  ∃ τ : Action G (q ⁻¹ᵁ U).toScheme,
    IsRestrictedAction ρ (q ⁻¹ᵁ U) τ ∧ IsGeometricQuotient τ (q ∣_ U)

/-- [source] CLS2011 [locator] §5.0, after Proposition 5.0.11.
[status] definition [scope] the open is Zariski dense, not merely nonempty;
this distinction matters for reducible schemes. -/
def IsAlmostGeometricQuotient (ρ : Action G X) (q : X ⟶ Y) : Prop :=
  IsGoodQuotient ρ q ∧ ∃ U : Y.Opens, Dense (U : Set Y) ∧ HasGeometricRestriction ρ q U

/-- [source] CLS2011 [locator] Proposition 5.0.12, local good quotient.
[status] definition [scope] the map is the canonical restriction of q and
the action restricts the specified ambient action, rather than unrelated local data. -/
def HasGoodRestriction (ρ : Action G X) (q : X ⟶ Y) (U : Y.Opens) : Prop :=
  ∃ τ : Action G (q ⁻¹ᵁ U).toScheme,
    IsRestrictedAction ρ (q ⁻¹ᵁ U) τ ∧ IsGoodQuotient τ (q ∣_ U)

/-- [source] CLS2011 [locator] Proposition 5.0.12.
[status] statement [scope] locality on the target for any actual open
cover. Invariance of the original morphism is retained as a hypothesis. -/
def localCriterionStatement {ι : Type*} (ρ : Action G X) (q : X ⟶ Y)
    (V : ι → Y.Opens) : Prop :=
  IsInvariantMorphism ρ q → (∀ y : Y, ∃ i, y ∈ V i) →
    (∀ i, HasGoodRestriction ρ q (V i)) → IsGoodQuotient ρ q

end Toric.FullBook.GoodQuotients
