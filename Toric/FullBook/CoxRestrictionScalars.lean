module

public import Toric.FullBook.CoxLocalizationRestriction

/-! # Scalar maps for homogeneous localization restrictions -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric.FanoMirrorStatements

namespace Toric.FullBook.CoxRestrictionScalars

open CoxLocalization

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)
variable (f q : CoxRing.Ring R)

/-- [source] CLS2011 [locator] scalar restriction in Lemma 5.3.2.
[relation] the ordinary localization ring map as an S-linear map.
[status] construction [scope] its scalar compatibility uses the actual polynomial-ring structure maps. -/
def ringLinearMap : Localization.Away f →ₗ[CoxRing.Ring R] Localization.Away (f * q) where
  toFun := CoxLocalizationRestriction.ringMap R f q
  map_add' := (CoxLocalizationRestriction.ringMap R f q).map_add
  map_smul' r x := by
    simp only [Algebra.smul_def, map_mul, CoxLocalizationRestriction.ringMap_algebraMap, RingHom.id_apply]

/-- [source] CLS2011 [locator] ring and regular-module restriction in Lemma 5.3.2.
[relation] the regular-module restriction is exactly the actual ring localization map.
[status] proved [scope] uniqueness is proved using the localization universal property and fixed numerator map. -/
theorem regularMap_eq_ringMap (z : Ambient R f (CoxGradedModules.regular R)) :
    CoxLocalizationRestriction.ambientMap R f q (CoxGradedModules.regular R) z =
      CoxLocalizationRestriction.ringMap R f q z := by
  have he : CoxLocalizationRestriction.ambientMap R f q (CoxGradedModules.regular R) =
      ringLinearMap R f q := by
    exact LocalizedModule.lift_unique (Submonoid.powers f)
      (LocalizedModule.mkLinearMap (Submonoid.powers (f * q)) (CoxRing.Ring R))
      (CoxLocalizationRestriction.action_units R f q (CoxGradedModules.regular R))
      (ringLinearMap R f q) (by
        apply LinearMap.ext
        intro s
        exact CoxLocalizationRestriction.ringMap_algebraMap R f q s)
  exact congrArg (fun t => t z) he

/-- [source] CLS2011 [locator] homogeneous fraction restriction in Lemma 5.3.2.
[relation] s/f^k maps to q^k*s/(f*q)^k in the actual ring localization.
[status] proved [scope] agrees with the previously constructed module restriction. -/
theorem ringMap_fraction (s : CoxRing.Ring R) (k : ℕ) :
    CoxLocalizationRestriction.ringMap R f q (Localization.mk s (denominator R f k)) =
      Localization.mk (q ^ k * s) (denominator R (f * q) k) := by
  rw [← regularMap_eq_ringMap]
  exact CoxLocalizationRestriction.ambientMap_fraction R f q (CoxGradedModules.regular R) s k

variable (d e : CoxRing.DegreeGroup R) (hf : f ∈ CoxGrading.piece R d)
  (hq : q ∈ CoxGrading.piece R e)

/-- [source] CLS2011 [locator] degree-zero restriction in Lemma 5.3.2.
[relation] underlying map from the first degree-zero ring to the second via the canonical regular-module identifications.
[status] construction [scope] the intervening component restriction is the actual fraction map, not an arbitrary additive map. -/
def zeroMapFun (c : ZeroRing R f) : ZeroRing R (f * q) :=
  (CoxRegularLocalization.zeroEquiv R (f * q) (d + e)
    (CoxLocalizationRestriction.product_homogeneous R f q d e hf hq)).symm
      (CoxLocalizationRestriction.componentAddHom R f q d e hf hq (CoxGradedModules.regular R) 0
        (CoxRegularLocalization.zeroEquiv R f d hf c))

/-- [source] CLS2011 [locator] degree-zero restriction in Lemma 5.3.2.
[relation] the degree-zero map has precisely the ordinary localization ring map as its fraction value.
[status] proved [scope] verifies the actual map under the injective homogeneous-localization embedding. -/
theorem zeroMapFun_val (c : ZeroRing R f) :
    (zeroMapFun R f q d e hf hq c).val = CoxLocalizationRestriction.ringMap R f q c.val := by
  let E := CoxRegularLocalization.zeroEquiv R (f * q) (d + e)
    (CoxLocalizationRestriction.product_homogeneous R f q d e hf hq)
  let z := CoxLocalizationRestriction.componentAddHom R f q d e hf hq (CoxGradedModules.regular R) 0
    (CoxRegularLocalization.zeroEquiv R f d hf c)
  have hz := congrArg Subtype.val (E.apply_symm_apply z)
  change (zeroMapFun R f q d e hf hq c).val = z.val at hz
  rw [hz]
  exact regularMap_eq_ringMap R f q c.val

/-- [source] CLS2011 [locator] degree-zero coefficient-ring restriction in Lemma 5.3.2.
[relation] the actual ring homomorphism induced by localization at the additional factor.
[status] proved construction [scope] ring laws follow from the specified map into the ordinary localization. -/
def zeroRingMap : ZeroRing R f →+* ZeroRing R (f * q) where
  toFun := zeroMapFun R f q d e hf hq
  map_one' := by
    apply HomogeneousLocalization.val_injective
    simp only [zeroMapFun_val, HomogeneousLocalization.val_one, map_one]
  map_mul' c b := by
    apply HomogeneousLocalization.val_injective
    simp only [zeroMapFun_val, HomogeneousLocalization.val_mul, map_mul]
  map_zero' := by
    apply HomogeneousLocalization.val_injective
    simp only [zeroMapFun_val, HomogeneousLocalization.val_zero, map_zero]
  map_add' c b := by
    apply HomogeneousLocalization.val_injective
    simp only [zeroMapFun_val, HomogeneousLocalization.val_add, map_add]

end Toric.FullBook.CoxRestrictionScalars
