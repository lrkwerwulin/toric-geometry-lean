module

public import Toric.FullBook.CoxLocalization

/-! # Functorial homogeneous localization and the degree-zero exactness target -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open Toric.FanoMirrorStatements

namespace Toric.FullBook.CoxLocalizationFunctor

open CoxLocalization

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)
variable (f : CoxRing.Ring R) (d : CoxRing.DegreeGroup R) (hf : f ∈ CoxGrading.piece R d)

/-- [source] CLS2011 [locator] localized graded maps in Example 6.0.10.
[relation] homogeneous localization followed by taking a fixed degree is an actual functor.
[status] construction [scope] the target category is modules over the actual degree-zero localized ring. -/
def componentFunctor (a : CoxRing.DegreeGroup R) :
    CoxGradedModules.Data R ⥤ ModuleCat (ZeroRing R f) where
  obj M := ModuleCat.of (ZeroRing R f) (component R f d hf M a)
  map g := ModuleCat.ofHom (componentMap R f d hf g a)
  map_id M := by
    ext z
    obtain ⟨k, m, hm, he⟩ := z.property
    change ambientMap R f (𝟙 M) z.val = z.val
    rw [← he, ambientMap_fraction]
    rfl
  map_comp g h := by
    ext z
    obtain ⟨k, m, hm, he⟩ := z.property
    change ambientMap R f (g ≫ h) z.val = ambientMap R f h (ambientMap R f g z.val)
    rw [← he, ambientMap_fraction, ambientMap_fraction, ambientMap_fraction]
    rfl

instance componentFunctor_preservesZero (a : CoxRing.DegreeGroup R) :
    (componentFunctor R f d hf a).PreservesZeroMorphisms where
  map_zero M N := by
    ext z
    apply Subtype.ext
    obtain ⟨k, m, hm, he⟩ := z.property
    change ambientMap R f (0 : M ⟶ N) z.val = 0
    rw [← he, ambientMap_fraction]
    exact LocalizedModule.zero_mk _

/-- [source] CLS2011 [locator] Example 6.0.10 and its degree-zero localization argument.
[relation] taking a homogeneous degree after localization preserves short exact sequences of graded modules.
[status] statement; unproved [scope] both the graded complex and the localized module complex use their actual maps. -/
def localizedShortExactStatement (a : CoxRing.DegreeGroup R)
    (S : ShortComplex (CoxGradedModules.Data R)) : Prop :=
  CoxGradedModules.IsShortExact S → (S.map (componentFunctor R f d hf a)).ShortExact

/-- [source] CLS2011 [locator] (S(alpha)_f)_0=(S_f)_alpha in the proof of Proposition 5.3.7.
[relation] the zero-degree localized piece of a shifted module is the original degree-alpha piece.
[status] proved [scope] equality inside the same actual localized module, preserving the scalar action. -/
theorem shifted_zero_component (M : CoxGradedModules.Data R) (a : CoxRing.DegreeGroup R) :
    component R f d hf (CoxGradedModules.shift R M a) 0 = component R f d hf M a := by
  ext z
  simp only [mem_component_iff, CoxGradedModules.shift, zero_add]

end Toric.FullBook.CoxLocalizationFunctor
