module

public import Toric.FullBook.GoodQuotients

/-! # The actual morphism supplied by an action's categorical quotient -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Toric.FullBook.SchemeQuotientDescent

universe u
variable {G : Type u} [Group G] {X Y Z B T : Scheme}
variable (ρ : GoodQuotients.Action G X) (q : X ⟶ Y)
variable (hq : GoodQuotients.IsCategoricalQuotient ρ q)

/-- [source] CLS2011; Stacks groupoids-quotients [locator] proof of Proposition 5.4.7; definition-categorical.
[relation] the unique descended scheme morphism of a specified invariant morphism.
[status] conditional construction [scope] requires the actual categorical property of the given action and map. -/
def descend (f : X ⟶ Z) (hf : GoodQuotients.IsInvariantMorphism ρ f) : Y ⟶ Z :=
  Classical.choose (hq.2 Z f hf)

/-- [source] CLS2011 [locator] dotted-arrow triangle in Proposition 5.4.7.
[relation] composing the descended morphism with the quotient recovers the original morphism.
[status] proved [scope] equality of actual scheme morphisms. -/
theorem factor (f : X ⟶ Z) (hf : GoodQuotients.IsInvariantMorphism ρ f) :
    q ≫ descend ρ q hq f hf = f := (Classical.choose_spec (hq.2 Z f hf)).1

/-- [source] CLS2011; Stacks groupoids-quotients [locator] uniqueness in categorical descent.
[relation] any other morphism with the same composite is the specified descended morphism.
[status] proved [scope] no set-theoretic choice of orbit representatives is used. -/
theorem unique (f : X ⟶ Z) (hf : GoodQuotients.IsInvariantMorphism ρ f)
    (g : Y ⟶ Z) (hg : q ≫ g = f) : g = descend ρ q hq f hf :=
  (Classical.choose_spec (hq.2 Z f hf)).2 g hg

include hq in
/-- [source] Stacks groupoids-quotients [locator] categorical quotient uniqueness.
[relation] equality after precomposition with the quotient detects equality of morphisms.
[status] proved [scope] works for all scheme targets. -/
theorem hom_ext (f g : Y ⟶ Z) (h : q ≫ f = q ≫ g) : f = g := by
  have hi : GoodQuotients.IsInvariantMorphism ρ (q ≫ g) := by
    intro a
    simpa only [Category.assoc] using congrArg (fun k : X ⟶ Y => k ≫ g) (hq.1 a)
  exact (unique ρ q hq (q ≫ g) hi f h).trans (unique ρ q hq (q ≫ g) hi g rfl).symm

/-- [source] CLS2011 [locator] the torus triangle in Proposition 5.4.7.
[relation] a commuting diagram before descent gives the exact specified torus restriction after descent.
[status] proved [scope] all four maps in the triangle are fixed. -/
theorem restrict_triangle (f : X ⟶ Z) (hf : GoodQuotients.IsInvariantMorphism ρ f)
    (a : T ⟶ X) (b : T ⟶ Y) (c : T ⟶ Z) (hab : a ≫ q = b) (hac : a ≫ f = c) :
    b ≫ descend ρ q hq f hf = c := by
  rw [← hab, Category.assoc, factor, hac]

/-- [source] CLS2011 [locator] descent of the projective morphism over C.
[relation] the descended morphism respects a fixed base when the original diagram does.
[status] proved [scope] base compatibility is equality of actual structure morphisms. -/
theorem over_base (f : X ⟶ Z) (hf : GoodQuotients.IsInvariantMorphism ρ f)
    (bY : Y ⟶ B) (bZ : Z ⟶ B) (h : f ≫ bZ = q ≫ bY) :
    descend ρ q hq f hf ≫ bZ = bY := by
  apply hom_ext ρ q hq
  rw [← Category.assoc, factor, h]

/-- [source] CLS2011 [locator] image comparison for the quotient in Proposition 5.4.7.
[relation] a surjective quotient and its descended morphism have the same image as the original morphism.
[status] proved [scope] surjectivity is an explicit hypothesis on scheme points. -/
theorem range_eq (f : X ⟶ Z) (hf : GoodQuotients.IsInvariantMorphism ρ f)
    (hs : Function.Surjective q) : Set.range (descend ρ q hq f hf) = Set.range f := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨x, (congrArg (fun k : X ⟶ Z => k x) (factor ρ q hq f hf)).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨q x, congrArg (fun k : X ⟶ Z => k x) (factor ρ q hq f hf)⟩

end Toric.FullBook.SchemeQuotientDescent
