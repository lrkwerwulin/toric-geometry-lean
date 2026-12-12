module

public import Toric.FullBook.CoxLocalization

/-! # The regular Cox module and the degree-zero localization ring

The underlying module localization is definitionally the usual ring
localization. The comparison below also identifies the specified degree-zero
submodule with the homogeneous localization ring, by its actual fraction map.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric.FanoMirrorStatements

namespace Toric.FullBook.CoxRegularLocalization

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)
variable (f : CoxRing.Ring R) (d : CoxRing.DegreeGroup R) (hf : f ∈ CoxGrading.piece R d)

/-- [source] CLS2011 [locator] the ring components in Lemma 5.3.5.
[relation] the ordinary localization is the actual localization of the regular S-module.
[status] proved construction [scope] the map is the identity on fraction representatives, with the degree-zero scalar action. -/
def ambientEquiv : CoxLocalization.Ambient R f (CoxGradedModules.regular R) ≃ₗ[CoxLocalization.ZeroRing R f]
    Localization.Away f where
  toFun z := z
  invFun z := z
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- [source] CLS2011 [locator] (S_f)_0 in Proposition 5.3.3 and Lemma 5.3.5.
[relation] the canonical fraction embedding of the degree-zero ring into the degree-zero regular module.
[status] construction [scope] no abstract isomorphism or existence assumption is substituted for the prescribed fraction map. -/
def zeroToRegular : CoxLocalization.ZeroRing R f →ₗ[CoxLocalization.ZeroRing R f]
    CoxLocalization.degreeZero R f d hf (CoxGradedModules.regular R) where
  toFun c := ⟨c.val, by
    obtain ⟨k, s, hs, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (CoxGrading.piece R) hf c
    refine ⟨k, s, ?_, ?_⟩
    · change s ∈ CoxGrading.piece R (0 + k • d)
      simpa only [zero_add] using hs
    · exact (HomogeneousLocalization.Away.val_mk (CoxGrading.piece R) k hf s hs).symm⟩
  map_add' c e := Subtype.ext (HomogeneousLocalization.val_add c e)
  map_smul' c e := Subtype.ext (HomogeneousLocalization.val_mul c e)

/-- [source] CLS2011 [locator] (S_f)_0 as a ring and as a module, Proposition 5.3.3.
[relation] the prescribed degree-zero fraction map is injective.
[status] proved [scope] this includes zero denominators through the actual localization relation. -/
theorem zeroToRegular_injective : Function.Injective (zeroToRegular R f d hf) := by
  intro c e h
  apply HomogeneousLocalization.val_injective
  exact congrArg Subtype.val h

/-- [source] CLS2011 [locator] (S_f)_0 as a ring and as a module, Proposition 5.3.3.
[relation] every degree-zero regular-module fraction comes from its homogeneous ring fraction.
[status] proved [scope] the numerator has the precise degree k*d. -/
theorem zeroToRegular_surjective : Function.Surjective (zeroToRegular R f d hf) := by
  rintro ⟨z, k, s, hs, he⟩
  have hs' : s ∈ CoxGrading.piece R (k • d) := by
    change s ∈ CoxGrading.piece R (0 + k • d) at hs
    simpa only [zero_add] using hs
  refine ⟨HomogeneousLocalization.Away.mk (CoxGrading.piece R) hf k s hs', ?_⟩
  apply Subtype.ext
  exact (HomogeneousLocalization.Away.val_mk (CoxGrading.piece R) k hf s hs').trans he

/-- [source] CLS2011 [locator] the degree-zero coefficient ring in Proposition 5.3.3.
[relation] canonical linear equivalence of the constructed ring and the regular-module component.
[status] proved construction [scope] its forward map is exactly the homogeneous fraction map just defined. -/
def zeroEquiv : CoxLocalization.ZeroRing R f ≃ₗ[CoxLocalization.ZeroRing R f]
    CoxLocalization.degreeZero R f d hf (CoxGradedModules.regular R) :=
  LinearEquiv.ofBijective (zeroToRegular R f d hf)
    ⟨zeroToRegular_injective R f d hf, zeroToRegular_surjective R f d hf⟩

/-- [source] CLS2011 [locator] homogeneous fractions in Proposition 5.3.3.
[relation] the comparison sends the ring fraction s/f^k to the identical module fraction.
[status] proved [scope] equality is in the ordinary localized underlying module. -/
theorem zeroEquiv_fraction (k : ℕ) (s : CoxRing.Ring R) (hs : s ∈ CoxGrading.piece R (k • d)) :
    (zeroEquiv R f d hf (HomogeneousLocalization.Away.mk (CoxGrading.piece R) hf k s hs)).val =
      LocalizedModule.mk s (CoxLocalization.denominator R f k) :=
  HomogeneousLocalization.Away.val_mk (CoxGrading.piece R) k hf s hs

end Toric.FullBook.CoxRegularLocalization
