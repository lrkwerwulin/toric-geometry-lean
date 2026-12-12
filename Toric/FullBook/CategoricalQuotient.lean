module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# External definition: categorical quotients of a relation

Source: Stacks Project, `groupoids-quotients.tex`, definitions `invariant`
and `categorical`, at the downloaded revision recorded in provenance.json.
This is the categorical universal-property part used in CLS §5.0.
It does not by itself define a good quotient or a geometric quotient.
The category parameter permits the intended category of varieties, schemes,
or schemes over a fixed base without replacing morphisms by arbitrary functions.
-/

@[expose] public noncomputable section

namespace Toric.FullBook.CategoricalQuotient

open CategoryTheory CategoryTheory.Limits

universe u v
variable {C : Type u} [Category.{v} C]
variable {R X Y Z : C}

/-- [source] StacksProject [locator] groupoids-quotients, definition-invariant.
[status] definition [scope] a map equalizing the actual source and target arrows. -/
def Invariant (s t : R ⟶ X) (f : X ⟶ Y) : Prop := s ≫ f = t ≫ f

/-- [source] StacksProject [locator] groupoids-quotients, definition-categorical.
[status] definition [scope] existence and uniqueness of descent for every target
in the specified category; no descent theorem is hidden in input data. -/
def IsCategoricalQuotient (s t : R ⟶ X) (q : X ⟶ Y) : Prop :=
  Invariant s t q ∧
    ∀ (Z : C) (f : X ⟶ Z), Invariant s t f →
      ∃! g : Y ⟶ Z, q ≫ g = f

/-- [source] StacksProject [locator] groupoids-quotients, definition-invariant.
[status] proved [scope] invariance is preserved by postcomposition. -/
theorem invariant_comp (s t : R ⟶ X) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : Invariant s t f) : Invariant s t (f ≫ g) := by
  dsimp [Invariant] at *
  rw [← Category.assoc, hf, Category.assoc]

/-- [source] StacksProject [locator] groupoids-quotients, definition-categorical.
[status] definition [scope] the selected descent map of the stated universal property. -/
def descend (s t : R ⟶ X) (q : X ⟶ Y)
    (hq : IsCategoricalQuotient s t q) (f : X ⟶ Z) (hf : Invariant s t f) : Y ⟶ Z :=
  Classical.choose (hq.2 Z f hf)

/-- [source] StacksProject [locator] groupoids-quotients, definition-categorical.
[status] proved [scope] the selected map factors the original morphism. -/
theorem descend_factor (s t : R ⟶ X) (q : X ⟶ Y)
    (hq : IsCategoricalQuotient s t q) (f : X ⟶ Z) (hf : Invariant s t f) :
    q ≫ descend s t q hq f hf = f :=
  (Classical.choose_spec (hq.2 Z f hf)).1

/-- [source] StacksProject [locator] groupoids-quotients, definition-categorical.
[status] proved [scope] uniqueness of descent, stated for the actual comparison map. -/
theorem descend_unique (s t : R ⟶ X) (q : X ⟶ Y)
    (hq : IsCategoricalQuotient s t q) (f : X ⟶ Z) (hf : Invariant s t f)
    (g : Y ⟶ Z) (hg : q ≫ g = f) : g = descend s t q hq f hf :=
  (Classical.choose_spec (hq.2 Z f hf)).2 g hg

/-- [source] StacksProject [locator] groupoids-quotients, categorical uniqueness.
[status] proved [scope] categorical quotients are epimorphisms in the stated category. -/
theorem quotient_hom_ext (s t : R ⟶ X) (q : X ⟶ Y)
    (hq : IsCategoricalQuotient s t q) (f g : Y ⟶ Z) (h : q ≫ f = q ≫ g) : f = g := by
  have hi : Invariant s t (q ≫ g) := invariant_comp s t q g hq.1
  exact (descend_unique s t q hq (q ≫ g) hi f h).trans
    (descend_unique s t q hq (q ≫ g) hi g rfl).symm

/-- [source] StacksProject [locator] groupoids-quotients, categorical quotient uniqueness.
[status] definition [scope] actual isomorphism between two quotients of the same relation. -/
def quotientIso (s t : R ⟶ X) (q : X ⟶ Y) (r : X ⟶ Z)
    (hq : IsCategoricalQuotient s t q) (hr : IsCategoricalQuotient s t r) : Y ≅ Z where
  hom := descend s t q hq r hr.1
  inv := descend s t r hr q hq.1
  hom_inv_id := by
    apply quotient_hom_ext s t q hq
    rw [← Category.assoc, descend_factor, descend_factor, Category.comp_id]
  inv_hom_id := by
    apply quotient_hom_ext s t r hr
    rw [← Category.assoc, descend_factor, descend_factor, Category.comp_id]

/-- [source] CLS2011 [locator] §5.0, quotients over the coefficient field.
[status] definition [scope] the actual category of schemes over a specified base. -/
abbrev SchemesOver (B : AlgebraicGeometry.Scheme) := Over B

end Toric.FullBook.CategoricalQuotient
