module

public import Toric.FullBook.WeightedCoxExample
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Lean.Elab.Tactic.Omega

/-! # The actual quotient-ring presentation of the weighted example -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Toric.FullBook.WeightedCoxPresentation

open WeightedCoxExample

/-- [source] CLS2011 [locator] quotient by (x,y) in Example 5.3.11.
[relation] the actual endomorphism erasing the first two polynomial variables.
[status] construction [scope] the third variable is retained. -/
def erasure : WeightedCoxExample.Ring →ₐ[ℂ] WeightedCoxExample.Ring :=
  MvPolynomial.aeval (fun i : Fin 3 => if i ∈ ({0, 1} : Set (Fin 3))ᶜ then MvPolynomial.X i else 0)

/-- [source] CLS2011 [locator] quotient by (x,y) in Example 5.3.11.
[relation] erasure factors through the fixed evaluation to C[z] and its fixed polynomial lift.
[status] proved [scope] checked on the actual polynomial generators. -/
theorem erasure_eq : erasure = polynomialLift.comp quotientEvaluation := by
  ext i
  by_cases hi : i = 2
  · subst i
    simp [erasure, polynomialLift, quotientEvaluation]
  · have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl <;> simp [erasure, polynomialLift, quotientEvaluation]

/-- [source] CLS2011 [locator] S/(x,y)=C[z] underlying Example 5.3.11.
[relation] the fixed evaluation map has exactly the stated ideal as kernel.
[status] proved [scope] the ideal is not assumed radical or replaced by an abstract kernel. -/
theorem evaluation_kernel : RingHom.ker quotientEvaluation.toRingHom = xyIdeal := by
  have hker : RingHom.ker (polynomialLift.comp quotientEvaluation).toRingHom =
      RingHom.ker quotientEvaluation.toRingHom := by
    ext p
    change polynomialLift (quotientEvaluation p) = 0 ↔ quotientEvaluation p = 0
    constructor
    · intro hp
      have h := congrArg quotientEvaluation hp
      simpa only [evaluation_lift, map_zero] using h
    · intro hp
      simp [hp]
  rw [← hker, ← erasure_eq]
  symm
  convert
    (MvPolynomial.span_X_image_eq_ker_aeval_ite_mem (R := ℂ) ({0, 1} : Set (Fin 3)))
      using 1 <;> simp [xyIdeal, erasure]
  ext p
  rfl

/-- [source] CLS2011 [locator] S/(x,y)=C[z] underlying Example 5.3.11.
[relation] the actual complex-algebra quotient is canonically isomorphic to C[z].
[status] proved construction [scope] induced by the same evaluation map used for the module action. -/
def quotientEquiv : (WeightedCoxExample.Ring ⧸ xyIdeal) ≃ₐ[ℂ] Polynomial ℂ := by
  rw [← evaluation_kernel]
  exact Ideal.quotientKerAlgEquivOfSurjective evaluation_surjective

/-- [source] CLS2011 [locator] the graded module in Example 5.3.11.
[relation] the explicit support-defined pieces form an internal direct sum and are compatible with the actual weighted polynomial action.
[status] statement; unproved [scope] the quotient-ring identification is proved above; this additional grading certificate and the shifted-piece image comparison remain separate obligations. -/
def gradedStructureStatement : Prop :=
  Nonempty (DirectSum.Decomposition (fun a : ℤ => (modulePiece a).toAddSubgroup)) ∧
    ∀ (a b : ℤ) (s : WeightedCoxExample.Ring) (p : WeightedCoxExample.Module),
      MvPolynomial.IsWeightedHomogeneous (fun i => (weight i : ℤ)) s a →
        p ∈ modulePiece b → quotientEvaluation s * p ∈ modulePiece (a + b)

end Toric.FullBook.WeightedCoxPresentation
