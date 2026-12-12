module
public import Toric.FanoMirrorStatements
public import Mathlib.Tactic

/-!
# First verified proofs of the Laurent mirror of the projective plane

Source: Auroux, arXiv:0706.3207, Proposition 5.5, equation (5.1).
These elementary algebraic consequences concern the actual Laurent group
algebra and its units-valued torus evaluation, not disk-counting.
-/

@[expose] public noncomputable section

namespace Toric.FanoMirrorStatements

open Toric

variable {n r : ℕ} {k : Type*} [CommRing k]

/-- Evaluation of the actual group-algebra Laurent sum. -/
theorem potentialEvaluation_proved (v : Fin r → Lattice n)
    (c : Fin r → k) (t : Torus k n) :
    potentialEvaluationStatement v c t := by
  simp [potentialEvaluationStatement, laurentPotential, Algebra.smul_def]

section Field
variable {K : Type*} [Field K]

/-- The three standard monomials of the projective-plane mirror. -/
theorem p2PotentialEvaluation_proved (q : K) (t : Torus K 2) :
    p2PotentialEvaluationStatement q t := by
  unfold p2PotentialEvaluationStatement p2Potential
  rw [show evaluateLaurent t (laurentPotential p2Exponents (p2Coefficients q)) =
      ∑ i, p2Coefficients q i * (character (p2Exponents i) t : K) from
      potentialEvaluation_proved _ _ _]
  simp [Fin.sum_univ_three, Fin.prod_univ_two, p2Exponents, p2Coefficients,
    character_apply, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

/-- Clearing denominators in the two logarithmic critical equations.
This auxiliary lemma uses only the field operations and nonzero coordinates. -/
theorem p2CriticalEquations_algebra (q x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    (x - q / (x * y) = 0 ∧ y - q / (x * y) = 0) ↔
      x = y ∧ x ^ 3 = q := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have hxy : x = y := (sub_eq_zero.mp h₁).trans (sub_eq_zero.mp h₂).symm
    have hq := (eq_div_iff (mul_ne_zero hx hy)).mp (sub_eq_zero.mp h₁)
    refine ⟨hxy, ?_⟩
    rw [← hxy] at hq
    calc
      x ^ 3 = x * (x * x) := by ring
      _ = q := hq
  · rintro ⟨rfl, hq⟩
    have h : x = q / (x * x) := (eq_div_iff (mul_ne_zero hx hx)).mpr (by
      calc
        x * (x * x) = x ^ 3 := by ring
        _ = q := hq)
    exact ⟨sub_eq_zero.mpr h, sub_eq_zero.mpr h⟩

end Field
end Toric.FanoMirrorStatements
