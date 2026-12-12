module
public import Toric.ProjectiveLineFibrationProofs
public import Mathlib.Analysis.Calculus.Deriv.Pow

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
/-!
# Actual second derivatives of the projective-line Laurent candidate

For the existing W_L(z)=z+q/z, q=exp(-2*pi*L), the actual complex derivative
function has derivative 2q/z^3 at every z nonzero. The proof first differentiates
the explicit rational formula, then transports the result by eventual equality
on a neighborhood avoiding zero. It therefore computes deriv(deriv W) itself.

The nondegenerate-critical-point predicate explicitly requires differentiability
of W and deriv W, together with W'=0 and W'' nonzero. Its points on C units are
exactly the existing two units +-exp(-pi*L), whose affine-coordinate Hessians
are +-2/exp(-pi*L). The formulas hold for every real L; their placement in the
fixed-parameter mirror annulus when L>0 is already handled in the imported file.

Auroux supplies the candidate potential and normalization. All derivative and
Hessian assertions below are direct derived verifications, not additional
numbered results attributed to that paper. No holomorphic Morse lemma, vanishing
cycle, monodromy, or algebraic-analytic critical-locus comparison is asserted.
There is one actual predicate definition and ten checked theorems, with no
new unproved target proposition.
-/

@[expose] public noncomputable section
open Complex Topology Filter
open Toric.ProjectiveLineFibrationStatements Toric.ProjectiveLineFibrationProofs
namespace Toric.ProjectiveLineMorseProofs

/-- The explicit one-variable complex derivative criterion for a nondegenerate critical point.

[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/Deriv/Basic.lean, HasDerivAt, HasDerivAt.deriv, HasDerivAt.differentiableAt and deriv.
[relation] existing_complex_derivative_API
[status] definition
[scope] Requires actual complex differentiability of both f and deriv f at the point, deriv f=0, and deriv(deriv f) nonzero. The differentiability clauses prevent total-derivative defaults from creating a spurious critical-point condition. This is a local differential criterion; no holomorphic Morse normal-form theorem is encoded.
-/
def IsNondegenerateComplexCriticalPoint (f : ℂ → ℂ) (z : ℂ) : Prop :=
  DifferentiableAt ℂ f z ∧ DifferentiableAt ℂ (deriv f) z ∧
    deriv f z = 0 ∧ deriv (deriv f) z ≠ 0

/-- The actual complex derivative of the existing Laurent candidate away from zero.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] potential_formula_source_with_direct_derived_Hessian_calculation
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/Deriv/Basic.lean, HasDerivAt, HasDerivAt.deriv, HasDerivAt.differentiableAt and deriv.
[relation] existing_complex_derivative_API
[status] proved
[scope] Applies the previously proved HasDerivAt result to the exact existing function W_L(z)=z+q/z, q=exp(-2*pi*L). The nonzero-domain hypothesis is explicit.
-/
theorem laurentFunction_deriv (L : ℝ) (z : ℂ) (hz : z ≠ 0) :
    deriv (laurentFunction L) z = 1 - (mirrorParameter L : ℂ) / z ^ 2 :=
  (laurentFunction_hasDerivAt L z hz).deriv

/-- The derivative of the explicit first-derivative formula is 2q/z cubed.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] potential_formula_source_with_direct_derived_Hessian_calculation
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/Deriv/Pow.lean, HasDerivAt.pow; Mathlib/Analysis/Calculus/Deriv/Inv.lean, HasDerivAt.fun_div; Mathlib/Analysis/Calculus/Deriv/Add.lean, HasDerivAt.const_sub.
[relation] existing_complex_derivative_API
[status] proved
[scope] This is a direct quotient, power and subtraction-rule calculation over C. It is not attributed to a numbered Hessian theorem in Auroux. The denominator is nonzero by the explicit z nonzero assumption.
-/
theorem laurentDerivative_hasDerivAt (L : ℝ) (z : ℂ) (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ => 1 - (mirrorParameter L : ℂ) / w ^ 2)
      (2 * (mirrorParameter L : ℂ) / z ^ 3) z := by
  have h := ((hasDerivAt_const z (mirrorParameter L : ℂ)).fun_div
    ((hasDerivAt_id z).pow 2) (pow_ne_zero 2 hz)).const_sub 1
  convert! h using 1
  simp only [Pi.pow_apply, id_eq]
  field_simp
  ring

/-- The actual derivative function deriv W has complex derivative 2q/z cubed.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] potential_formula_source_with_direct_derived_Hessian_calculation
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/Deriv/Pow.lean, HasDerivAt.pow; Mathlib/Analysis/Calculus/Deriv/Inv.lean, HasDerivAt.fun_div; Mathlib/Analysis/Calculus/Deriv/Add.lean, HasDerivAt.const_sub.
[relation] existing_complex_derivative_API
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/Deriv/Basic.lean, HasDerivAt.congr_of_eventuallyEq; Mathlib/Topology/Separation/Basic.lean, eventually_ne_nhds.
[relation] existing_complex_derivative_API
[status] proved
[scope] The first-derivative formula holds on a neighborhood avoiding zero; eventual equality transports the actual HasDerivAt statement. Thus this differentiates deriv W itself, not merely an unrelated candidate formula.
-/
theorem laurentFunction_secondHasDerivAt (L : ℝ) (z : ℂ) (hz : z ≠ 0) :
    HasDerivAt (deriv (laurentFunction L))
      (2 * (mirrorParameter L : ℂ) / z ^ 3) z := by
  apply (laurentDerivative_hasDerivAt L z hz).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hz] with w hw
  exact laurentFunction_deriv L w hw

/-- The actual second complex derivative equals 2q/z cubed on the punctured line.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] potential_formula_source_with_direct_derived_Hessian_calculation
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/Deriv/Basic.lean, HasDerivAt, HasDerivAt.deriv, HasDerivAt.differentiableAt and deriv.
[relation] existing_complex_derivative_API
[status] proved
[scope] Extracts the value of deriv(deriv W) from the proved second HasDerivAt statement. No assertion is made about the total extension at zero.
-/
theorem laurentFunction_secondDeriv (L : ℝ) (z : ℂ) (hz : z ≠ 0) :
    deriv (deriv (laurentFunction L)) z = 2 * (mirrorParameter L : ℂ) / z ^ 3 :=
  (laurentFunction_secondHasDerivAt L z hz).deriv

/-- The actual second complex derivative is nonzero at every nonzero complex point.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] potential_formula_source_with_direct_derived_Hessian_calculation
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/Deriv/Basic.lean, HasDerivAt, HasDerivAt.deriv, HasDerivAt.differentiableAt and deriv.
[relation] existing_complex_derivative_API
[status] proved
[scope] For all real L, exp(-2*pi*L) is nonzero, and C has characteristic zero. Hence 2q/z^3 is nonzero. This statement is specific to the actual complex exponential parameter; it is not an arbitrary-characteristic assertion.
-/
theorem laurentFunction_secondDeriv_ne_zero (L : ℝ) (z : ℂ) (hz : z ≠ 0) :
    deriv (deriv (laurentFunction L)) z ≠ 0 := by
  rw [laurentFunction_secondDeriv L z hz]
  exact div_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))) (pow_ne_zero 3 hz)

/-- The two existing critical units are precisely the nondegenerate complex critical points on C star.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] potential_formula_source_with_direct_derived_Hessian_calculation
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/Deriv/Basic.lean, HasDerivAt, HasDerivAt.deriv, HasDerivAt.differentiableAt and deriv.
[relation] existing_complex_derivative_API
[status] proved
[scope] Both derivative-existence clauses are proved. The remaining critical equation is the already verified z^2=q, whose two complex-unit solutions were already constructed. Exhaustiveness is restricted to C units; no extension at zero or holomorphic Morse lemma is used.
-/
theorem nondegenerateCriticalPoint_iff (L : ℝ) (z : ℂˣ) :
    IsNondegenerateComplexCriticalPoint (laurentFunction L) (z : ℂ) ↔
      z = positiveCriticalPoint L ∨ z = negativeCriticalPoint L := by
  have hd := laurentFunction_hasDerivAt L (z : ℂ) (Units.ne_zero z)
  have hdd := laurentFunction_secondHasDerivAt L (z : ℂ) (Units.ne_zero z)
  rw [IsNondegenerateComplexCriticalPoint,
    and_iff_right hd.differentiableAt, and_iff_right hdd.differentiableAt,
    and_iff_left (laurentFunction_secondDeriv_ne_zero L (z : ℂ) (Units.ne_zero z)),
    laurentFunction_deriv L (z : ℂ) (Units.ne_zero z), criticalEquation L z]
  exact criticalPoints_exhaustive L z

/-- The actual positive critical unit exp(-pi*L) is nondegenerate.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] potential_formula_source_with_direct_derived_Hessian_calculation
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/Deriv/Basic.lean, HasDerivAt, HasDerivAt.deriv, HasDerivAt.differentiableAt and deriv.
[relation] existing_complex_derivative_API
[status] proved
[scope] Uses the actual Units.mk0 critical point from ProjectiveLineFibrationProofs and the derivative-based criterion above. For positive L its membership in the fixed-parameter mirror annulus is supplied by the earlier independent annulus theorem.
-/
theorem positiveCriticalPoint_nondegenerate (L : ℝ) :
    IsNondegenerateComplexCriticalPoint (laurentFunction L) (positiveCriticalPoint L : ℂ) :=
  (nondegenerateCriticalPoint_iff L (positiveCriticalPoint L)).mpr (Or.inl rfl)

/-- The actual negative critical unit -exp(-pi*L) is nondegenerate.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] potential_formula_source_with_direct_derived_Hessian_calculation
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/Deriv/Basic.lean, HasDerivAt, HasDerivAt.deriv, HasDerivAt.differentiableAt and deriv.
[relation] existing_complex_derivative_API
[status] proved
[scope] Uses the actual negative complex unit and the same complex derivative criterion. No vanishing cycle, monodromy, or comparison with an algebraic critical scheme is asserted.
-/
theorem negativeCriticalPoint_nondegenerate (L : ℝ) :
    IsNondegenerateComplexCriticalPoint (laurentFunction L) (negativeCriticalPoint L : ℂ) :=
  (nondegenerateCriticalPoint_iff L (negativeCriticalPoint L)).mpr (Or.inr rfl)

/-- The actual Hessian value at the positive critical point is 2/exp(-pi*L).

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] potential_formula_source_with_direct_derived_Hessian_calculation
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/Deriv/Basic.lean, HasDerivAt, HasDerivAt.deriv, HasDerivAt.differentiableAt and deriv.
[relation] existing_complex_derivative_API
[status] proved
[scope] Substitutes the proved equation q=criticalRadius^2 into the actual second derivative. This fixes the affine complex coordinate convention; no logarithmic-coordinate Hessian is silently substituted.
-/
theorem positiveCriticalPoint_secondDeriv (L : ℝ) :
    deriv (deriv (laurentFunction L)) (positiveCriticalPoint L : ℂ) =
      2 / (criticalRadius L : ℂ) := by
  rw [laurentFunction_secondDeriv L _ (Units.ne_zero _), ← positiveCriticalPoint_equation L]
  change 2 * (criticalRadius L : ℂ) ^ 2 / (criticalRadius L : ℂ) ^ 3 = _
  field_simp

/-- The actual Hessian value at the negative critical point is -2/exp(-pi*L).

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] potential_formula_source_with_direct_derived_Hessian_calculation
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/Deriv/Basic.lean, HasDerivAt, HasDerivAt.deriv, HasDerivAt.differentiableAt and deriv.
[relation] existing_complex_derivative_API
[status] proved
[scope] Uses the same affine complex coordinate as the positive point. The sign comes from the odd power of the negative critical coordinate in the denominator.
-/
theorem negativeCriticalPoint_secondDeriv (L : ℝ) :
    deriv (deriv (laurentFunction L)) (negativeCriticalPoint L : ℂ) =
      -(2 / (criticalRadius L : ℂ)) := by
  rw [laurentFunction_secondDeriv L _ (Units.ne_zero _), ← positiveCriticalPoint_equation L]
  change 2 * (criticalRadius L : ℂ) ^ 2 / (-(criticalRadius L : ℂ)) ^ 3 = _
  field_simp

end Toric.ProjectiveLineMorseProofs
