module
public import Toric.Torus
public import Toric.Presentation
public import Toric.Background
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Tactic.NormNum

/-!
# Monomial parametrizations over the complex numbers (§1.1)

Distinct Laurent monomials give linearly independent functions on the
torus. Therefore the ideal of a monomial parametrization is precisely
the kernel of its coordinate algebra map. `monomialVariety` is the
algebraic closure `V(I(image Φ_A))` of that image.
-/

@[expose] public noncomputable section

namespace Toric

variable {n : ℕ} {ι : Type*}

def scalarCharacter (m : Lattice n) : Torus ℂ n →* ℂ :=
  (Units.coeHom ℂ).comp (character m)

theorem scalarCharacter_injective : Function.Injective (scalarCharacter (n := n)) := by
  intro m m' h
  ext i
  let t : Torus ℂ n := Pi.mulSingle i (Units.mk0 (2 : ℂ) (by norm_num))
  have hi : (2 : ℂ) ^ m i = (2 : ℂ) ^ m' i := by
    simpa [t, scalarCharacter, character, Pi.mulSingle_apply] using DFunLike.congr_fun h t
  have hr : (2 : ℝ) ^ m i = (2 : ℝ) ^ m' i := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_zpow, Complex.ofReal_ofNat] using hi
  exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hr

theorem characters_linearIndependent :
    LinearIndependent ℂ (fun m : Lattice n => (scalarCharacter m : Torus ℂ n → ℂ)) :=
  (linearIndependent_monoidHom (Torus ℂ n) ℂ).comp scalarCharacter scalarCharacter_injective

theorem characterCombination_apply (p : AddMonoidAlgebra ℂ (Lattice n)) (t : Torus ℂ n) :
    (Finsupp.linearCombination ℂ
      (fun m : Lattice n => (scalarCharacter m : Torus ℂ n → ℂ)) p.coeff) t =
        evaluateLaurent t p := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum, evaluateLaurent,
    AddMonoidAlgebra.lift_apply, scalarCharacter, torusEvaluation]

theorem laurent_eq_zero_of_evaluations (p : AddMonoidAlgebra ℂ (Lattice n))
    (hp : ∀ t : Torus ℂ n, evaluateLaurent t p = 0) : p = 0 := by
  have hc : p.coeff = 0 := linearIndependent_iff.mp characters_linearIndependent p.coeff (by
    ext t
    rw [characterCombination_apply, hp]
    rfl)
  exact AddMonoidAlgebra.coeff_injective (by simpa using hc)

def parametrization (A : ι → Lattice n) (t : Torus ℂ n) : ι → ℂ :=
  fun i => character (A i) t

theorem evaluate_monomialMap (A : ι → Lattice n) (t : Torus ℂ n) :
    (evaluateLaurent t).comp (monomialMap A) = MvPolynomial.aeval (parametrization A t) := by
  ext i
  simp [parametrization]

theorem vanishingIdeal_parametrization (A : ι → Lattice n) :
    MvPolynomial.vanishingIdeal ℂ (Set.range (parametrization A)) = toricIdeal A := by
  ext p
  constructor
  · intro hp
    apply laurent_eq_zero_of_evaluations
    intro t
    have he := hp (parametrization A t) ⟨t, rfl⟩
    simpa only [← evaluate_monomialMap A t, AlgHom.comp_apply] using he
  · intro hp x hx
    obtain ⟨t, rfl⟩ := hx
    rw [← evaluate_monomialMap A t, AlgHom.comp_apply, RingHom.mem_ker.mp hp, map_zero]

def monomialVariety (A : ι → Lattice n) : Set (ι → ℂ) :=
  MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (Set.range (parametrization A)))

theorem monomialVariety_eq_zeroLocus (A : ι → Lattice n) :
    monomialVariety A = MvPolynomial.zeroLocus ℂ (toricIdeal (k := ℂ) A) := by
  rw [monomialVariety, vanishingIdeal_parametrization]

theorem vanishingIdeal_monomialVariety [Finite ι] (A : ι → Lattice n) :
    MvPolynomial.vanishingIdeal ℂ (monomialVariety A) = toricIdeal A := by
  rw [← vanishingIdeal_parametrization A]
  exact MvPolynomial.zeroLocus_vanishingIdeal_galoisConnection.u_l_u_eq_u _

def coordinateRingEquivSemigroup [Finite ι] (A : ι → Lattice n) :
    CoordinateRing (monomialVariety A) ≃ₐ[ℂ] AddMonoidAlgebra ℂ (generatedSemigroup A) :=
  (Ideal.quotientEquivAlgOfEq ℂ (vanishingIdeal_monomialVariety A)).trans
    (quotientEquivSemigroupAlgebra A)

end Toric
