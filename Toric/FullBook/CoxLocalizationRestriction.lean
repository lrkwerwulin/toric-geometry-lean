module

public import Toric.FullBook.CoxRegularLocalization

/-! # Restriction from localization at f to localization at f*q

This is the algebraic map needed for a face inclusion of fan charts. Its
fraction formula is proved before restricting to homogeneous components.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric.FanoMirrorStatements

namespace Toric.FullBook.CoxLocalizationRestriction

open CoxLocalization
variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)
variable (f q : CoxRing.Ring R)

/-- [source] CLS2011 [locator] localization in the proof of Lemma 5.3.2.
[relation] f is invertible in the actual localization at f*q.
[status] proved [scope] includes arbitrary factors and zero divisors. -/
theorem factor_isUnit : IsUnit (algebraMap (CoxRing.Ring R) (Localization.Away (f * q)) f) :=
  IsLocalization.Away.isUnit_of_dvd (f * q) (dvd_mul_right f q)

/-- [source] CLS2011 [locator] localization in Lemma 5.3.2.
[relation] the canonical ring map from S_f to S_(f*q).
[status] construction [scope] induced by the identity map on the original polynomial ring. -/
def ringMap : Localization.Away f →+* Localization.Away (f * q) :=
  IsLocalization.Away.lift f (factor_isUnit R f q)

theorem ringMap_algebraMap (s : CoxRing.Ring R) :
    ringMap R f q (algebraMap (CoxRing.Ring R) (Localization.Away f) s) =
      algebraMap (CoxRing.Ring R) (Localization.Away (f * q)) s :=
  IsLocalization.Away.lift_eq _ _ _

theorem action_units (M : CoxGradedModules.Data R) (s : Submonoid.powers f) :
    IsUnit (algebraMap (CoxRing.Ring R) (Module.End (CoxRing.Ring R) (Ambient R (f * q) M)) s) := by
  rw [← (Algebra.lsmul (CoxRing.Ring R) (A := Localization.Away (f * q))
    (CoxRing.Ring R) (Ambient R (f * q) M)).commutes]
  apply IsUnit.map
  obtain ⟨k, hk⟩ := s.property
  rw [← hk, map_pow]
  exact (factor_isUnit R f q).pow k

/-- [source] CLS2011 [locator] module localization in the proof of Proposition 5.3.3.
[relation] the actual linear map from M_f to M_(f*q), induced by m mapping to m/1.
[status] construction [scope] localization universality is used; no quotient representative is chosen. -/
def ambientMap (M : CoxGradedModules.Data R) :
    Ambient R f M →ₗ[CoxRing.Ring R] Ambient R (f * q) M :=
  LocalizedModule.lift (Submonoid.powers f) (LocalizedModule.mkLinearMap (Submonoid.powers (f * q)) M.carrier)
    (action_units R f q M)

theorem ambientMap_mk_one (M : CoxGradedModules.Data R) (m : M.carrier) :
    ambientMap R f q M (LocalizedModule.mk m 1) = LocalizedModule.mk m 1 :=
  LocalizedModule.lift_mk_one _ _ _ _

/-- [source] CLS2011 [locator] module restriction in Proposition 5.3.3.
[relation] the fraction m/f^k restricts to q^k*m/(f*q)^k.
[status] proved [scope] multiplication by the invertible denominator proves the formula in the actual quotient localization. -/
theorem ambientMap_fraction (M : CoxGradedModules.Data R) (m : M.carrier) (k : ℕ) :
    ambientMap R f q M (LocalizedModule.mk m (denominator R f k)) =
      LocalizedModule.mk (q ^ k • m) (denominator R (f * q) k) := by
  apply (Module.End.isUnit_iff _).mp (action_units R f q M (denominator R f k)) |>.injective
  change (f ^ k) • ambientMap R f q M (LocalizedModule.mk m (denominator R f k)) =
    (f ^ k) • LocalizedModule.mk (q ^ k • m) (denominator R (f * q) k)
  rw [← (ambientMap R f q M).map_smul]
  have hsource : (f ^ k) • LocalizedModule.mk m (denominator R f k) =
      LocalizedModule.mk m 1 := by
    rw [LocalizedModule.smul'_mk]
    simpa only [Submonoid.smul_def, denominator] using
      LocalizedModule.mk_cancel (denominator R f k) m
  rw [hsource, ambientMap_mk_one, LocalizedModule.smul'_mk, ← mul_smul, ← mul_pow]
  simpa only [Submonoid.smul_def, denominator] using
    (LocalizedModule.mk_cancel (denominator R (f * q) k) m).symm

variable (d e : CoxRing.DegreeGroup R) (hf : f ∈ CoxGrading.piece R d)
  (hq : q ∈ CoxGrading.piece R e)

include hf hq

/-- [source] CLS2011 [locator] homogeneous restriction in Lemma 5.3.2.
[relation] the product denominator has the sum of the actual two class degrees.
[status] proved [scope] the class group can have torsion. -/
theorem product_homogeneous : f * q ∈ CoxGrading.piece R (d + e) :=
  SetLike.mul_mem_graded hf hq

/-- [source] CLS2011 [locator] module restriction in Proposition 5.3.3.
[relation] the canonical restriction sends degree-a fractions to degree-a fractions.
[status] proved [scope] the target numerator is multiplied by q^k, with its degree included explicitly. -/
theorem ambientMap_mem_component (M : CoxGradedModules.Data R) (a : CoxRing.DegreeGroup R)
    (z : component R f d hf M a) :
    ambientMap R f q M z.val ∈ component R (f * q) (d + e) (product_homogeneous R f q d e hf hq) M a := by
  obtain ⟨k, m, hm, he⟩ := z.property
  refine ⟨k, q ^ k • m, ?_, ?_⟩
  · simpa only [nsmul_add, add_assoc, add_left_comm, add_comm] using
      M.smul_mem (SetLike.pow_mem_graded k hq) hm
  · rw [← he, ambientMap_fraction]

/-- [source] CLS2011 [locator] restrictions of the local degree-a modules, Proposition 5.3.3.
[relation] the actual additive restriction map on homogeneous components.
[status] construction [scope] semilinearity over the degree-zero ring is a separate compatibility to be established. -/
def componentAddHom (M : CoxGradedModules.Data R) (a : CoxRing.DegreeGroup R) :
    component R f d hf M a →+ component R (f * q) (d + e) (product_homogeneous R f q d e hf hq) M a where
  toFun z := ⟨ambientMap R f q M z, ambientMap_mem_component R f q d e hf hq M a z⟩
  map_zero' := Subtype.ext ((ambientMap R f q M).map_zero)
  map_add' z w := Subtype.ext ((ambientMap R f q M).map_add z w)

end Toric.FullBook.CoxLocalizationRestriction
