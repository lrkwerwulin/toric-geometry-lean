module
public import Toric.Integral
public import Toric.Presentation
public import Toric.Gordan

/-!
# Examples and boundary cases

The cusp semigroup `⟨2,3⟩` generates `ℤ`, but is not saturated; its
semigroup algebra is consequently not integrally closed. The relation
`x³ - y²` belongs to its toric ideal. The empty generating family tests
the zero cone, including the zero-dimensional lattice.
-/

@[expose] public noncomputable section

namespace Toric.Examples

def cuspGenerators : Fin 2 → Lattice 1 := ![fun _ => 2, fun _ => 3]

def cusp : AffineSemigroup 1 := affineSemigroupOf cuspGenerators

theorem cusp_exponent (u : Fin 2 →₀ ℕ) :
    exponentMap cuspGenerators u 0 = 2 * (u 0 : ℤ) + 3 * (u 1 : ℤ) := by
  change (u.sum fun i d => d • cuspGenerators i) 0 = _
  rw [Finsupp.sum_fintype _ (fun i d => d • cuspGenerators i)
    (fun _ => zero_smul _ _)]
  simp [Fin.sum_univ_two, cuspGenerators, nsmul_eq_mul, mul_comm]

theorem two_mem_cusp : (fun _ : Fin 1 => (2 : ℤ)) ∈ cusp.toAddSubmonoid :=
  generator_mem cuspGenerators 0

theorem three_mem_cusp : (fun _ : Fin 1 => (3 : ℤ)) ∈ cusp.toAddSubmonoid :=
  generator_mem cuspGenerators 1

theorem one_not_mem_cusp : (fun _ : Fin 1 => (1 : ℤ)) ∉ cusp.toAddSubmonoid := by
  rintro ⟨u, hu⟩
  have he := congrFun hu 0
  rw [cusp_exponent] at he
  omega

theorem cusp_not_saturated : ¬ IsSaturated cusp.toAddSubmonoid := by
  intro h
  apply one_not_mem_cusp
  apply h (fun _ => 1) 2 (by decide)
  convert two_mem_cusp using 1
  ext i
  norm_num

theorem cusp_generates_lattice : GeneratesLattice cusp.toAddSubmonoid := by
  intro m
  let a : cusp := ⟨fun _ => 2, two_mem_cusp⟩
  let b : cusp := ⟨fun _ => 3, three_mem_cusp⟩
  by_cases h : 0 ≤ m 0
  · refine ⟨(m 0).toNat • b, (m 0).toNat • a, ?_⟩
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [a, b, nsmul_eq_mul, Int.toNat_of_nonneg h]
    ring
  · refine ⟨(-m 0).toNat • a, (-m 0).toNat • b, ?_⟩
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have h' : 0 ≤ -m 0 := by omega
    simp [a, b, nsmul_eq_mul, Int.toNat_of_nonneg h']
    ring

theorem cusp_not_integrallyClosed (k : Type*) [CommRing k] [IsDomain k] :
    ¬ IsIntegrallyClosed (cusp.Algebra k) := by
  intro h
  have := h
  exact cusp_not_saturated
    (saturated_of_isIntegrallyClosed (k := k) cusp cusp_generates_lattice)

theorem cusp_relation (k : Type*) [CommRing k] :
    (MvPolynomial.X (0 : Fin 2) ^ 3 - MvPolynomial.X (1 : Fin 2) ^ 2 :
      MvPolynomial (Fin 2) k) ∈ toricIdeal cuspGenerators := by
  change monomialMap cuspGenerators _ = 0
  rw [map_sub, map_pow, map_pow, monomialMap_X, monomialMap_X, sub_eq_zero]
  rw [← chi_nsmul, ← chi_nsmul]
  congr 1

theorem zero_cone_latticePoints (n : ℕ) :
    latticePoints (coneOf (Fin.elim0 : Fin 0 → Lattice n)) = ⊥ := by
  ext m
  rw [AddSubmonoid.mem_bot]
  change realize m ∈ coneOf (Fin.elim0 : Fin 0 → Lattice n) ↔ m = 0
  rw [mem_coneOf_iff]
  constructor
  · rintro ⟨c, _, hc⟩
    simp only [Fin.sum_univ_zero] at hc
    exact realize_injective (hc.symm.trans (map_zero realize).symm)
  · rintro rfl
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp⟩

example (n : ℕ) :
    (latticePoints (coneOf (Fin.elim0 : Fin 0 → Lattice n))).FG := gordan _

example : (latticePoints (coneOf (Fin.elim0 : Fin 0 → Lattice 0))).FG := gordan _

end Toric.Examples
