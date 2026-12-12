module

public import Toric.FullBook.ToricAmbientVarieties

/-! # Stacks birational MORPHISMS: actual component-generic points and stalk maps

This definition belongs to a fixed scheme morphism. It is separate from
an abstract birational equivalence between two scheme objects.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Toric.FullBook.BirationalMorphisms

universe u

/-- [source] Stacks morphisms [locator] definition-birational, component-generic points.
[relation] the ACTUAL point closure is an ACTUAL irreducible component of the ORIGINAL scheme.
[status] definition [scope] native topology/irreducible components, not a freely supplied generic-point predicate. -/
def IsComponentGenericPoint (X : Scheme.{u}) (x : X) : Prop :=
  closure ({x} : Set X) ∈ irreducibleComponents X

/-- [source] Stacks morphisms [locator] definition-birational, BOTH clauses and finite-component scope.
[relation] ACTUAL fixed scheme morphism bijects original component-generic points and EVERY induced native generic stalk-ring map is an isomorphism.
[status] definition [scope] actual finite component sets, original point map and f.stalkMap; no arbitrary function-field isomorphism or unrelated abstract birational scheme equivalence. Finiteness is included explicitly, matching the stated scope of the source definition. -/
def IsBirational {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  (irreducibleComponents X).Finite ∧ (irreducibleComponents Y).Finite ∧
  (∀ x : X, IsComponentGenericPoint X x → IsComponentGenericPoint Y (f x)) ∧
  (∀ y : Y, IsComponentGenericPoint Y y →
    ∃! x : X, IsComponentGenericPoint X x ∧ f x = y) ∧
  ∀ x : X, IsComponentGenericPoint X x → IsIso (f.stalkMap x)

end Toric.FullBook.BirationalMorphisms
