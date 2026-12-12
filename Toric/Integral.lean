module
public import Toric.Saturation
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Integral monomials (§1.3)

If a positive multiple of `m` belongs to `S`, then `χ^m` is integral
over `k[S]`, viewed inside `k[M]`. This is the monomial step in the
normality argument. Relative integral closedness in the ambient group
algebra implies saturation in that ambient lattice.
-/

@[expose] public noncomputable section

namespace Toric

variable {k : Type*} [CommRing k] {n : ℕ}

def semigroupSubalgebra (k : Type*) [CommRing k] (S : AddSubmonoid (Lattice n)) :
    Subalgebra k (AddMonoidAlgebra k (Lattice n)) :=
  (algebraMapOf (k := k) S.subtype).range

theorem chi_mem_semigroupSubalgebra [Nontrivial k] (S : AddSubmonoid (Lattice n))
    (m : Lattice n) : chi (k := k) m ∈ semigroupSubalgebra k S ↔ m ∈ S := by
  constructor
  · rintro ⟨p, hp⟩
    by_contra hm
    have hn : m ∉ Set.range S.subtype := by simpa using hm
    have hz : (algebraMapOf (k := k) S.subtype p).coeff m = 0 :=
      Finsupp.mapDomain_of_notMem_range p.coeff m hn
    change algebraMapOf S.subtype p = chi m at hp
    rw [hp] at hz
    simp [chi] at hz
  · intro hm
    exact ⟨chi (⟨m, hm⟩ : S), algebraMapOf_chi S.subtype _⟩

theorem chi_integral_of_mem_saturation (S : AddSubmonoid (Lattice n))
    (m : Lattice n) (hm : m ∈ saturation S) :
    IsIntegral (semigroupSubalgebra k S) (chi (k := k) m) := by
  obtain ⟨d, hd, hdm⟩ := hm
  apply IsIntegral.of_pow hd
  rw [← chi_nsmul]
  let a : semigroupSubalgebra k S :=
    ⟨chi (d • m), ⟨chi (⟨d • m, hdm⟩ : S), algebraMapOf_chi S.subtype _⟩⟩
  exact isIntegral_algebraMap (x := a)

/-- Every element of the saturation algebra, not only its monomials, is integral
over the original semigroup algebra, with both embedded in the lattice algebra. -/
theorem saturationSubalgebra_isIntegral (S : AddSubmonoid (Lattice n))
    (p : AddMonoidAlgebra k (Lattice n))
    (hp : p ∈ semigroupSubalgebra k (saturation S)) :
    IsIntegral (semigroupSubalgebra k S) p := by
  obtain ⟨q, rfl⟩ := hp
  induction q using AddMonoidAlgebra.induction_on with
  | of m =>
    change IsIntegral (semigroupSubalgebra k S)
      (algebraMapOf (saturation S).subtype (chi m))
    rw [algebraMapOf_chi]
    exact chi_integral_of_mem_saturation S m.val m.property
  | add q r hq hr =>
    simpa only [map_add] using hq.add hr
  | smul c q hq =>
    change IsIntegral (semigroupSubalgebra k S)
      ((algebraMapOf (saturation S).subtype) (c • q))
    rw [map_smul]
    exact hq.smul c

theorem saturated_of_relatively_integrallyClosed [Nontrivial k]
    (S : AddSubmonoid (Lattice n))
    [IsIntegrallyClosedIn (semigroupSubalgebra k S) (AddMonoidAlgebra k (Lattice n))] :
    IsSaturated S := by
  intro m d hd hdm
  have hi := chi_integral_of_mem_saturation (k := k) S m ⟨d, hd, hdm⟩
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hi
  apply (chi_mem_semigroupSubalgebra (k := k) S m).mp
  exact ha ▸ a.property

/-- The semigroup generates the chosen ambient character lattice as a group. -/
def GeneratesLattice (S : AddSubmonoid (Lattice n)) : Prop :=
  ∀ m : Lattice n, ∃ a b : S, (a : Lattice n) = (b : Lattice n) + m

/-- The normality criterion, direction normal ⇒ saturated, in the correct character lattice.
The converse is not asserted here. -/
theorem saturated_of_isIntegrallyClosed [IsDomain k] (S : AffineSemigroup n)
    (hS : GeneratesLattice S.toAddSubmonoid) [IsIntegrallyClosed (S.Algebra k)] :
    IsSaturated S.toAddSubmonoid := by
  intro m d hd hdm
  obtain ⟨a, b, hab⟩ := hS m
  let c : S := ⟨d • m, hdm⟩
  have he : d • a = d • b + c := by
    apply Subtype.ext
    change d • (a : Lattice n) = d • (b : Lattice n) + d • m
    rw [hab, smul_add]
  have hpow : chi (k := k) b ^ d ∣ chi a ^ d := by
    refine ⟨chi c, ?_⟩
    rw [← chi_nsmul, ← chi_nsmul, ← chi_add, he]
  have hdiv : chi (k := k) b ∣ chi a :=
    (IsIntegrallyClosed.pow_dvd_pow_iff (Nat.ne_of_gt hd)).mp hpow
  obtain ⟨p, hp⟩ := hdiv
  have hemb : algebraMapOf (k := k) S.toAddSubmonoid.subtype p = chi m := by
    apply mul_left_cancel₀ (show chi (k := k) (b : Lattice n) ≠ 0 by simp [chi])
    calc
      chi (b : Lattice n) * algebraMapOf S.toAddSubmonoid.subtype p =
          algebraMapOf S.toAddSubmonoid.subtype (chi b * p) := by simp
      _ = chi (a : Lattice n) := by rw [← hp, algebraMapOf_chi]; rfl
      _ = chi (b : Lattice n) * chi m := by rw [← chi_add, ← hab]
  exact (chi_mem_semigroupSubalgebra (k := k) S.toAddSubmonoid m).mp ⟨p, hemb⟩

end Toric
