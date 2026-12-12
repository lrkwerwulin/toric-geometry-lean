module
public import Toric.Integral

/-!
# Integral monomials and saturation

An ambient character is integral over a semigroup algebra exactly when its
exponent lies in the saturation of the semigroup. The converse uses a monic
integral equation and compares the coefficient at its leading exponent.

This characterizes integral monomials; it does not assert that every
integral element has integral homogeneous components.
-/

@[expose] public noncomputable section

namespace Toric

variable {k : Type*} [CommRing k] {n : ℕ}

/-- A semigroup algebra embedded in the lattice algebra has no coefficients
outside its semigroup. -/
theorem coeff_zero_of_not_mem_semigroupSubalgebra
    (S : AddSubmonoid (Lattice n))
    {p : AddMonoidAlgebra k (Lattice n)}
    (hp : p ∈ semigroupSubalgebra k S) {m : Lattice n} (hm : m ∉ S) :
    p.coeff m = 0 := by
  obtain ⟨q, rfl⟩ := hp
  exact Finsupp.mapDomain_of_notMem_range q.coeff m (by simpa using hm)

/-- A monic equation for a character forces a positive multiple of its
exponent into the semigroup. No finite generation assumption is used. -/
theorem mem_saturation_of_chi_integral [Nontrivial k]
    (S : AddSubmonoid (Lattice n)) (m : Lattice n)
    (hi : IsIntegral (semigroupSubalgebra k S) (chi (k := k) m)) :
    m ∈ saturation S := by
  classical
  obtain ⟨p, hp, hroot⟩ := hi
  by_contra hm
  have hlead :
      (p.eval₂ (algebraMap (semigroupSubalgebra k S)
        (AddMonoidAlgebra k (Lattice n))) (chi m)).coeff (p.natDegree • m) = 1 := by
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single p.natDegree]
    · have hmonic : p.leadingCoeff = 1 := hp
      rw [Polynomial.coeff_natDegree, hmonic, map_one, one_mul, ← chi_nsmul]
      simp [chi]
    · intro i hi hne
      have hle : i ≤ p.natDegree :=
        Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)
      have hlt : i < p.natDegree := lt_of_le_of_ne hle hne
      have hnot : (p.natDegree - i) • m ∉ S := by
        intro hmem
        exact hm ⟨p.natDegree - i, Nat.sub_pos_of_lt hlt, hmem⟩
      have hshift : p.natDegree • m - i • m = (p.natDegree - i) • m := by
        rw [sub_eq_iff_eq_add, ← add_smul, Nat.sub_add_cancel hle]
      rw [← chi_nsmul]
      simp only [chi, AddMonoidAlgebra.coeff_mul_single_apply, mul_one,
        ← sub_eq_add_neg]
      rw [hshift]
      exact coeff_zero_of_not_mem_semigroupSubalgebra S (p.coeff i).property hnot
    · intro h
      exact (h (Polynomial.natDegree_mem_support_of_ne_zero hp.ne_zero)).elim
  change p.eval₂ _ _ = 0 at hroot
  rw [hroot] at hlead
  simp at hlead

theorem chi_integral_iff_mem_saturation [Nontrivial k]
    (S : AddSubmonoid (Lattice n)) (m : Lattice n) :
    IsIntegral (semigroupSubalgebra k S) (chi (k := k) m) ↔ m ∈ saturation S :=
  ⟨mem_saturation_of_chi_integral S m, chi_integral_of_mem_saturation S m⟩

/-- Over a field, multiplying a character by a nonzero scalar does not
change this criterion. -/
theorem single_integral_iff_mem_saturation
    {K : Type*} [Field K] (S : AddSubmonoid (Lattice n)) (m : Lattice n)
    (c : K) (hc : c ≠ 0) :
    IsIntegral (semigroupSubalgebra K S) (AddMonoidAlgebra.single m c) ↔
      m ∈ saturation S := by
  have he : AddMonoidAlgebra.single m c = c • chi (k := K) m := by simp [chi]
  constructor
  · intro h
    have hs := h.smul c⁻¹
    rw [he, smul_smul, inv_mul_cancel₀ hc, one_smul] at hs
    exact mem_saturation_of_chi_integral S m hs
  · intro h
    rw [he]
    exact (chi_integral_of_mem_saturation (k := K) S m h).smul c


/-- A semigroup character is invertible exactly when its negative exponent
also belongs to the semigroup. This concerns monomial units only. -/
theorem semigroup_chi_isUnit_iff_neg_mem [Nontrivial k]
    (S : AddSubmonoid (Lattice n)) (s : S) :
    IsUnit (chi (k := k) s) ↔ -(s : Lattice n) ∈ S := by
  constructor
  · rintro ⟨u, hu⟩
    let p : AddMonoidAlgebra k S := ↑u⁻¹
    have hp : chi (k := k) s * p = 1 := by
      rw [← hu]
      exact u.val_inv
    have hprod :
        chi (k := k) (s : Lattice n) * algebraMapOf S.subtype p = 1 := by
      simpa using
        congrArg (algebraMapOf (k := k) S.subtype) hp
    have hinv := congrArg
      (fun q : AddMonoidAlgebra k (Lattice n) =>
        chi (k := k) (-(s : Lattice n)) * q) hprod
    have hmap : algebraMapOf (k := k) S.subtype p =
        chi (-(s : Lattice n)) := by
      simpa only [← mul_assoc, ← chi_add, neg_add_cancel, chi_zero,
        one_mul, mul_one] using hinv
    exact (chi_mem_semigroupSubalgebra (k := k) S (-(s : Lattice n))).mp ⟨p, hmap⟩
  · intro hs
    let t : S := ⟨-(s : Lattice n), hs⟩
    have hst : s + t = 0 := by
      apply Subtype.ext
      simp [t]
    have hts : t + s = 0 := by rw [add_comm, hst]
    refine ⟨⟨chi s, chi t, ?_, ?_⟩, rfl⟩
    · rw [← chi_add, hst, chi_zero]
    · rw [← chi_add, hts, chi_zero]

end Toric
