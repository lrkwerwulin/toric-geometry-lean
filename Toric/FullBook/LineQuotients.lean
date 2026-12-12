module

public import Toric.FullBook.SheafProjectivization
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-! # Actual invertible quotients and their pullback compatibility -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry

namespace Toric.FullBook.LineQuotients

variable {X S T : Scheme} (E : X.Modules)

/-- [source] Stacks constructions [locator] definition-projective-bundle and the following universal property.
[relation] a line quotient of the actual pullback of E to an X-scheme.
[status] structure definition [scope] the arrow is an epimorphism of actual module sheaves, and the target is locally free of rank one. -/
structure Data (f : S ⟶ X) where
  line : S.Modules
  invertible : SheafFoundations.Invertible S line
  arrow : (Scheme.Modules.pullback f).obj E ⟶ line
  epi : Epi arrow

/-- [source] Stacks constructions [locator] isomorphism classes of pairs (L,psi) after definition-projective-bundle.
[relation] two quotient arrows agree through an actual isomorphism of their target sheaves.
[status] definition [scope] the quotient map, not just the abstract line sheaf, is preserved. -/
def Equivalent {f : S ⟶ X} (q r : Data E f) : Prop :=
  ∃ e : q.line ≅ r.line, q.arrow ≫ e.hom = r.arrow

/-- [source] Stacks constructions [locator] isomorphism classes of line quotients.
[relation] every quotient is isomorphic to itself through its identity.
[status] proved [scope] includes the actual quotient arrow. -/
theorem equivalent_refl {f : S ⟶ X} (q : Data E f) : Equivalent E q q :=
  ⟨Iso.refl _, by simp⟩

/-- [source] Stacks constructions [locator] isomorphism classes of line quotients.
[relation] an isomorphism of quotients can be inverted.
[status] proved [scope] equality of quotient arrows is retained. -/
theorem equivalent_symm {f : S ⟶ X} {q r : Data E f}
    (h : Equivalent E q r) : Equivalent E r q := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  rw [← he]
  simp

/-- [source] Stacks constructions [locator] isomorphism classes of line quotients.
[relation] compatible isomorphisms of quotient lines compose.
[status] proved [scope] supplies the equivalence relation on quotient pairs. -/
theorem equivalent_trans {f : S ⟶ X} {q r t : Data E f}
    (h : Equivalent E q r) (k : Equivalent E r t) : Equivalent E q t := by
  obtain ⟨e, he⟩ := h
  obtain ⟨i, hi⟩ := k
  refine ⟨e ≪≫ i, ?_⟩
  simp only [Iso.trans_hom, ← Category.assoc, he, hi]

/-- [source] Stacks constructions [locator] the set of isomorphism classes represented by P(E).
[relation] the actual equivalence relation preserving the quotient arrow.
[status] construction [scope] contains no arbitrary identification of different quotient lines. -/
def quotientSetoid (f : S ⟶ X) : Setoid (Data E f) where
  r := Equivalent E
  iseqv := ⟨equivalent_refl E, fun h => equivalent_symm E h,
    fun h k => equivalent_trans E h k⟩

/-- [source] CLS2011 [locator] the surjection in Lemma 7.0.8(c).
[relation] precomposing a line quotient with the pullback of a sheaf epimorphism produces a line quotient.
[status] construction [scope] pullback preserves epimorphisms because it is a left adjoint; no new geometric conclusion is assumed. -/
def precompose {F : X.Modules} (α : E ⟶ F) [Epi α] {f : S ⟶ X}
    (q : Data F f) : Data E f where
  line := q.line
  invertible := q.invertible
  arrow := (Scheme.Modules.pullback f).map α ≫ q.arrow
  epi := by
    let := q.epi
    infer_instance

/-- [source] Stacks constructions [locator] pullback of the canonical surjection in the projective-bundle universal property.
[relation] the precise pullback arrow uses the canonical composition and equality isomorphisms of module-sheaf pullback.
[status] construction [scope] f is the original structure morphism, and h is the actual over-X triangle. -/
def pulledArrow {f : S ⟶ X} {π : T ⟶ X} (q : Data E π)
    (u : S ⟶ T) (h : u ≫ π = f) :
    (Scheme.Modules.pullback f).obj E ⟶ (Scheme.Modules.pullback u).obj q.line :=
  (((Scheme.Modules.pullbackComp u π).app E) ≪≫
    (Scheme.Modules.pullbackCongr h).app E).inv ≫ (Scheme.Modules.pullback u).map q.arrow

/-- [source] Stacks constructions [locator] inverse bijections between morphisms and line quotients after definition-projective-bundle.
[relation] u realizes a given quotient precisely when its pulled-back universal quotient is that quotient up to a compatible line isomorphism.
[status] definition [scope] uses the actual arrow and canonical pullback coherences, not an unconstrained abstract line isomorphism. -/
def Realizes {f : S ⟶ X} {π : T ⟶ X} (q : Data E f) (r : Data E π)
    (u : S ⟶ T) (h : u ≫ π = f) : Prop :=
  ∃ e : (Scheme.Modules.pullback u).obj r.line ≅ q.line,
    pulledArrow E r u h ≫ e.hom = q.arrow

end Toric.FullBook.LineQuotients
