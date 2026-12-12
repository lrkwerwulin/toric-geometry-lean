module

public import Toric.FullBook.CoxRestrictionScalars

/-! # Semilinear homogeneous module restrictions -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric.FanoMirrorStatements

namespace Toric.FullBook.CoxRestrictionModules

open CoxLocalization

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)
variable (f q : CoxRing.Ring R)

/-- [source] CLS2011 [locator] scalar compatibility of module restriction in Proposition 5.3.3.
[relation] the actual module localization map is semilinear over the actual localization ring map.
[status] proved [scope] verified on arbitrary fractions; no freeness or finite-generation hypothesis is used. -/
theorem ambientMap_smul (M : CoxGradedModules.Data R) (c : Localization.Away f) (z : Ambient R f M) :
    CoxLocalizationRestriction.ambientMap R f q M (c • z) =
      CoxLocalizationRestriction.ringMap R f q c • CoxLocalizationRestriction.ambientMap R f q M z := by
  induction c using LocalizedModule.induction_on with
  | _ s t =>
    obtain ⟨l, hl⟩ := t.property
    have ht : t = denominator R f l := Subtype.ext hl.symm
    subst t
    induction z using LocalizedModule.induction_on with
    | _ m v =>
      obtain ⟨k, hk⟩ := v.property
      have hv : v = denominator R f k := Subtype.ext hk.symm
      subst v
      change CoxLocalizationRestriction.ambientMap R f q M
        (Localization.mk s (denominator R f l) • LocalizedModule.mk m (denominator R f k)) =
        CoxLocalizationRestriction.ringMap R f q (Localization.mk s (denominator R f l)) •
          CoxLocalizationRestriction.ambientMap R f q M (LocalizedModule.mk m (denominator R f k))
      rw [LocalizedModule.mk_smul_mk, ← denominator_add,
        CoxLocalizationRestriction.ambientMap_fraction, CoxRestrictionScalars.ringMap_fraction,
        CoxLocalizationRestriction.ambientMap_fraction, LocalizedModule.mk_smul_mk,
        denominator_add]
      congr 1
      rw [pow_add, mul_smul, mul_smul]
      exact congrArg (fun x : M.carrier => q ^ l • x) (smul_comm (q ^ k) s m)

variable (d e : CoxRing.DegreeGroup R) (hf : f ∈ CoxGrading.piece R d)
  (hq : q ∈ CoxGrading.piece R e)

/-- [source] CLS2011 [locator] restrictions of degree-zero localized modules, Proposition 5.3.3.
[relation] the homogeneous-component restriction is semilinear over the constructed degree-zero ring homomorphism.
[status] proved [scope] both maps are the same actual fraction restrictions used on ambient localizations. -/
theorem componentAddHom_smul (M : CoxGradedModules.Data R) (a : CoxRing.DegreeGroup R)
    (c : ZeroRing R f) (z : component R f d hf M a) :
    CoxLocalizationRestriction.componentAddHom R f q d e hf hq M a (c • z) =
      CoxRestrictionScalars.zeroRingMap R f q d e hf hq c •
        CoxLocalizationRestriction.componentAddHom R f q d e hf hq M a z := by
  apply Subtype.ext
  change CoxLocalizationRestriction.ambientMap R f q M (c.val • z.val) =
    (CoxRestrictionScalars.zeroRingMap R f q d e hf hq c).val •
      CoxLocalizationRestriction.ambientMap R f q M z.val
  rw [show (CoxRestrictionScalars.zeroRingMap R f q d e hf hq c).val =
      CoxLocalizationRestriction.ringMap R f q c.val from
        CoxRestrictionScalars.zeroMapFun_val R f q d e hf hq c]
  exact ambientMap_smul R f q M c.val z.val

/-- [source] CLS2011 [locator] restrictions of the affine associated modules, Proposition 5.3.3.
[relation] the genuine semilinear map of homogeneous components over the specified zero-degree ring map.
[status] construction [scope] records the ring homomorphism explicitly in the type of the linear map. -/
def componentMap (M : CoxGradedModules.Data R) (a : CoxRing.DegreeGroup R) :
    component R f d hf M a →ₛₗ[CoxRestrictionScalars.zeroRingMap R f q d e hf hq]
      component R (f * q) (d + e) (CoxLocalizationRestriction.product_homogeneous R f q d e hf hq) M a where
  __ := CoxLocalizationRestriction.componentAddHom R f q d e hf hq M a
  map_smul' := componentAddHom_smul R f q d e hf hq M a

end Toric.FullBook.CoxRestrictionModules
