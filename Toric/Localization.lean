module
public import Toric.Integral
public import Toric.Scheme
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# The dense open torus (§1.1)

When `S` generates its ambient lattice, a single character opens the
torus chart: `k[M]` is a localization of `k[S]` away from that character.
-/

@[expose] public noncomputable section

namespace Toric

variable {k : Type*} [CommRing k] {n : ℕ}

theorem exists_conductor_direction (S : AffineSemigroup n)
    (hS : GeneratesLattice S.toAddSubmonoid) :
    ∃ a : S, ∀ m : Lattice n, ∃ d : ℕ, m + d • (a : Lattice n) ∈ S.toAddSubmonoid := by
  classical
  obtain ⟨G, hG, hfin⟩ := (AddSubmonoid.fg_iff S.toAddSubmonoid).mp S.fg
  let g := hfin.toFinset
  have hg (x : Lattice n) (hx : x ∈ g) : x ∈ S.toAddSubmonoid := by
    rw [← hG]
    exact AddSubmonoid.subset_closure (hfin.mem_toFinset.mp hx)
  let a : Lattice n := ∑ x ∈ g, x
  have ha : a ∈ S.toAddSubmonoid := S.toAddSubmonoid.sum_mem hg
  have hbound (v : Lattice n) (hv : v ∈ S.toAddSubmonoid) :
      ∃ d : ℕ, d • a - v ∈ S.toAddSubmonoid := by
    rw [← hG] at hv
    induction hv using AddSubmonoid.closure_induction with
    | mem v hv =>
      refine ⟨1, ?_⟩
      rw [one_smul]
      have he : a - v = ∑ x ∈ g.erase v, x := by
        exact (eq_sub_iff_add_eq.mpr (Finset.sum_erase_add _ _ (hfin.mem_toFinset.mpr hv))).symm
      rw [he]
      exact S.toAddSubmonoid.sum_mem fun x hx => hg x (Finset.mem_of_mem_erase hx)
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨d, hd⟩ := hx
      obtain ⟨e, he⟩ := hy
      refine ⟨d + e, ?_⟩
      have h : (d + e) • a - (x + y) = (d • a - x) + (e • a - y) := by
        rw [add_smul]; abel
      rw [h]
      exact S.toAddSubmonoid.add_mem hd he
  refine ⟨⟨a, ha⟩, ?_⟩
  intro m
  obtain ⟨u, v, huv⟩ := hS m
  obtain ⟨d, hd⟩ := hbound v v.property
  refine ⟨d, ?_⟩
  have h : m + d • a = (u : Lattice n) + (d • a - (v : Lattice n)) := by
    rw [huv]; abel
  rw [h]
  exact S.toAddSubmonoid.add_mem u.property hd

theorem isUnit_chi (m : Lattice n) : IsUnit (chi (k := k) m) := by
  refine ⟨⟨chi m, chi (-m), ?_, ?_⟩, rfl⟩ <;> simp [← chi_add]

theorem exists_monomial_denominator (S : AffineSemigroup n) (a : S)
    (ha : ∀ m : Lattice n, ∃ d : ℕ, m + d • (a : Lattice n) ∈ S.toAddSubmonoid)
    (p : AddMonoidAlgebra k (Lattice n)) :
    ∃ (d : ℕ) (q : S.Algebra k),
      p * chi (a : Lattice n) ^ d = algebraMapOf S.toAddSubmonoid.subtype q := by
  induction p using AddMonoidAlgebra.induction_on with
  | of m =>
    obtain ⟨d, hd⟩ := ha m
    refine ⟨d, chi (⟨m + d • (a : Lattice n), hd⟩ : S), ?_⟩
    change chi m * chi (a : Lattice n) ^ d = _
    rw [← chi_nsmul, ← chi_add, algebraMapOf_chi]
    rfl
  | add p q hp hq =>
    obtain ⟨d, p', hp⟩ := hp
    obtain ⟨e, q', hq⟩ := hq
    refine ⟨d + e, p' * chi a ^ e + q' * chi a ^ d, ?_⟩
    calc
      (p + q) * chi (a : Lattice n) ^ (d + e) =
          (p * chi (a : Lattice n) ^ d) * chi (a : Lattice n) ^ e +
          (q * chi (a : Lattice n) ^ e) * chi (a : Lattice n) ^ d := by
        rw [pow_add]; ring
      _ = _ := by rw [hp, hq]; simp
  | smul c p hp =>
    obtain ⟨d, q, hq⟩ := hp
    exact ⟨d, c • q, by rw [smul_mul_assoc, hq, map_smul]⟩

theorem localization_away_character (S : AffineSemigroup n) (a : S)
    (ha : ∀ m : Lattice n, ∃ d : ℕ, m + d • (a : Lattice n) ∈ S.toAddSubmonoid) :
    letI : Algebra (S.Algebra k) (AddMonoidAlgebra k (Lattice n)) :=
      (algebraMapOf (k := k) S.toAddSubmonoid.subtype).toRingHom.toAlgebra
    IsLocalization.Away (chi (k := k) a) (AddMonoidAlgebra k (Lattice n)) := by
  let : Algebra (S.Algebra k) (AddMonoidAlgebra k (Lattice n)) :=
    (algebraMapOf (k := k) S.toAddSubmonoid.subtype).toRingHom.toAlgebra
  apply (isLocalization_iff (Submonoid.powers (chi (k := k) a))
    (AddMonoidAlgebra k (Lattice n))).mpr
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, d, rfl⟩
    change IsUnit (algebraMapOf S.toAddSubmonoid.subtype (chi a ^ d))
    rw [map_pow, algebraMapOf_chi]
    exact (isUnit_chi _).pow d
  · intro p
    obtain ⟨d, q, hq⟩ := exists_monomial_denominator S a ha p
    refine ⟨⟨q, ⟨chi a ^ d, ⟨d, rfl⟩⟩⟩, ?_⟩
    change p * algebraMapOf S.toAddSubmonoid.subtype (chi a ^ d) =
      algebraMapOf S.toAddSubmonoid.subtype q
    simpa using hq
  · intro x y hxy
    have h : x = y := algebraMapOf_injective _ Subtype.val_injective hxy
    exact ⟨1, by rw [h]⟩

open CategoryTheory AlgebraicGeometry

def torusInclusion (S : AffineSemigroup n) :
    Spec (CommRingCat.of (AddMonoidAlgebra k (Lattice n))) ⟶ S.toScheme k :=
  Spec.map (CommRingCat.ofHom (algebraMapOf (k := k) S.toAddSubmonoid.subtype).toRingHom)

theorem torusInclusion_isOpenImmersion (S : AffineSemigroup n)
    (hS : GeneratesLattice S.toAddSubmonoid) :
    IsOpenImmersion (torusInclusion (k := k) S) := by
  obtain ⟨a, ha⟩ := exists_conductor_direction S hS
  let : Algebra (S.Algebra k) (AddMonoidAlgebra k (Lattice n)) :=
    (algebraMapOf (k := k) S.toAddSubmonoid.subtype).toRingHom.toAlgebra
  have := localization_away_character (k := k) S a ha
  exact IsOpenImmersion.of_isLocalization (S := AddMonoidAlgebra k (Lattice n)) (chi a)

theorem torusInclusion_dense (S : AffineSemigroup n) :
    DenseRange (torusInclusion (k := k) S) := by
  change DenseRange (PrimeSpectrum.comap (algebraMapOf (k := k) S.toAddSubmonoid.subtype).toRingHom)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
  rw [(RingHom.injective_iff_ker_eq_bot
    (algebraMapOf (k := k) S.toAddSubmonoid.subtype).toRingHom).mp
    (algebraMapOf_injective _ Subtype.val_injective)]
  exact bot_le

end Toric
