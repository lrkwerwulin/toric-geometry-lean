module
public import Toric.ProjectiveLineFibrationStatements
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Checked projective-line coordinate laws

The two previously constructed projections retain their actual domains.
This module proves the eight fiber/potential targets and constructs the two
distinct critical units ±exp(-pi*L). Their critical values are
±2*exp(-pi*L); for L>0 both belong to the actual fixed-parameter mirror
annulus and project to L/2. Exhaustiveness follows from the quadratic equation
over C. The complex derivative is proved for exactly the existing target's
module structure; the conversion step only reconciles the definitionally
equal scalar-space paths, introducing no mathematical assumption.
No analytic-algebraic critical-locus comparison, Hessian nondegeneracy,
vanishing-cycle calculation or disc-counting theorem is asserted here.
-/

@[expose] public noncomputable section
open Complex Topology Toric.ProjectiveLineFibrationStatements Toric.SemiFlatTorusStatements
namespace Toric.ProjectiveLineFibrationProofs

/-- The primal projection fiber has the specified radius equation.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[source] Cannas2019
[locator] Section 3, example (1'), p.127.
[relation] homogeneous moment formula after coordinate interchange and scaling by 2L
[status] proved; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
theorem primalFiberEquation (L : ℝ) (hL : 0 < L) (b : MomentBase L) :
    primalFiberEquationStatement L hL b := by
  intro x
  constructor
  · intro h
    rw [← h]
    exact (primalRadius_momentProjection L hL x).symm
  · intro h
    apply Subtype.ext
    change momentValue L x = b.val
    rw [momentValue, h]
    simpa only [momentValue, norm_primalPoint] using momentValue_primalPoint L b 1

/-- The actual logarithmic radius reconstructs the norm of a complex unit.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[status] proved; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
theorem norm_eq_exp_logRadius (z : ℂˣ) :
    ‖(z : ℂ)‖ = Real.exp (-(2 * Real.pi) * logRadius z) := by
  calc
    ‖(z : ℂ)‖ = ‖(polarUnit (logRadius z) (phase z) : ℂ)‖ :=
      congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) (polarUnit_logRadius_phase z).symm
    _ = _ := norm_polarUnit _ _

/-- The mirror projection fiber has the specified exponential radius equation.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[status] proved; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
theorem mirrorFiberEquation (L : ℝ) (b : MomentBase L) :
    mirrorFiberEquationStatement L b := by
  intro z
  constructor
  · intro h
    have hh : logRadius z.val = b.val := congrArg Subtype.val h
    rw [norm_eq_exp_logRadius, hh]
  · intro h
    apply Subtype.ext
    change logRadius z.val = b.val
    rw [logRadius, h, Real.log_exp]
    field_simp

/-- The explicit derivative vanishes exactly when z squared equals q.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[status] proved; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
theorem criticalEquation (L : ℝ) : criticalEquationStatement L := by
  intro z
  have hz : (z : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Units.ne_zero z)
  rw [sub_eq_zero, eq_comm, div_eq_iff hz, one_mul, eq_comm]

/-- Every solution of the critical equation lies over L/2 and inside the mirror annulus for L positive.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[status] proved; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
theorem criticalPointsInAnnulus (L : ℝ) (hL : 0 < L) :
    criticalPointsInAnnulusStatement L hL := by
  intro z hz
  have hn := congrArg (fun w : ℂ => ‖w‖) hz
  simp only [norm_pow, mirrorParameter, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hn
  have hh := congrArg Real.log hn
  rw [Real.log_pow, Real.log_exp] at hh
  have hb : logRadius z = L / 2 := by
    unfold logRadius
    apply (div_eq_iff (by positivity : (2 : ℝ) * Real.pi ≠ 0)).mpr
    norm_num at hh
    nlinarith
  refine ⟨hb, ?_⟩
  rw [hb]
  constructor <;> linarith

/-- The complex derivative of the actual Laurent candidate is 1-q/z squared away from zero.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/Deriv/Basic.lean, HasDerivAt; Mathlib/Analysis/Calculus/Deriv/Add.lean, HasDerivAt.add; Mathlib/Analysis/Calculus/Deriv/Inv.lean, HasDerivAt.fun_div.
[relation] existing complex derivative definitions and checked sum/quotient calculation
[status] proved; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
theorem laurentFunction_hasDerivAt (L : ℝ) (z : ℂ) (hz : z ≠ 0) :
    HasDerivAt (laurentFunction L) (1 - (mirrorParameter L : ℂ) / z ^ 2) z := by
  have hi : HasDerivAt (fun y : ℂ => y) 1 z := hasDerivAt_id z
  have hq : HasDerivAt (fun y : ℂ => (mirrorParameter L : ℂ) / y)
      (-(mirrorParameter L : ℂ) / z ^ 2) z := by
    simpa using ((hasDerivAt_const z (mirrorParameter L : ℂ)).fun_div (hasDerivAt_id z) hz)
  have h := HasDerivAt.add hi hq
  convert! h using 1
  simp [sub_eq_add_neg, neg_div]

/-- The complex derivative target is proved with its original stated type.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/Deriv/Basic.lean, HasDerivAt; Mathlib/Analysis/Calculus/Deriv/Add.lean, HasDerivAt.add; Mathlib/Analysis/Calculus/Deriv/Inv.lean, HasDerivAt.fun_div.
[relation] existing complex derivative definitions and checked sum/quotient calculation
[status] proved; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
theorem derivativeFormula (L : ℝ) : derivativeFormulaStatement L :=
  laurentFunction_hasDerivAt L

/-- The actual candidate potential is complex differentiable on the punctured complex line.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/Deriv/Basic.lean, HasDerivAt; Mathlib/Analysis/Calculus/Deriv/Add.lean, HasDerivAt.add; Mathlib/Analysis/Calculus/Deriv/Inv.lean, HasDerivAt.fun_div.
[relation] existing complex derivative definitions and checked sum/quotient calculation
[status] proved; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
theorem holomorphicOnTorus (L : ℝ) : holomorphicOnTorusStatement L := by
  intro z hz
  exact (laurentFunction_hasDerivAt L z hz).differentiableAt.differentiableWithinAt

/-- The actual potential on a specified mirror fiber is the sum of the two exponential-weighted holonomy terms.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[status] proved; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
theorem potentialOnFiber (L : ℝ) (b : MomentBase L) : potentialOnFiberStatement L b := by
  intro θ
  have he : Real.exp (-(2 * Real.pi) * (L - b.val)) =
      mirrorParameter L / Real.exp (-(2 * Real.pi) * b.val) := by
    rw [mirrorParameter, ← Real.exp_sub]
    congr 1
    ring
  change (Real.exp (-(2 * Real.pi) * b.val) : ℂ) * (θ : ℂ) +
      (mirrorParameter L : ℂ) / ((Real.exp (-(2 * Real.pi) * b.val) : ℂ) * (θ : ℂ)) = _
  rw [he, Complex.ofReal_div]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The actual potential is invariant under z mapping to q/z.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[status] proved; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
theorem potentialSymmetry (L : ℝ) : potentialSymmetryStatement L := by
  intro z
  have hq : (mirrorParameter L : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  unfold laurentFunction algebraicSuperpotential
  field_simp
  ring

/-- The explicit positive square root exp(-pi*L) of the mirror parameter.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[status] definition; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
def criticalRadius (L : ℝ) : ℝ := Real.exp (-Real.pi * L)

/-- The critical radius is positive for every real parameter L.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[status] proved; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
theorem criticalRadius_pos (L : ℝ) : 0 < criticalRadius L := Real.exp_pos _

/-- The squared critical radius is the actual mirror parameter q.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[status] proved; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
theorem criticalRadius_sq (L : ℝ) : criticalRadius L ^ 2 = mirrorParameter L := by
  rw [criticalRadius, pow_two, ← Real.exp_add, mirrorParameter]
  congr 1
  ring

/-- The actual positive critical complex unit.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[status] definition; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
def positiveCriticalPoint (L : ℝ) : ℂˣ :=
  Units.mk0 (criticalRadius L : ℂ)
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (criticalRadius_pos L)))

/-- The actual negative critical complex unit.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[status] definition; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
def negativeCriticalPoint (L : ℝ) : ℂˣ :=
  Units.mk0 (-(criticalRadius L : ℂ))
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt (criticalRadius_pos L))))

/-- The positive critical unit satisfies z squared equals q.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[status] proved; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
theorem positiveCriticalPoint_equation (L : ℝ) :
    (positiveCriticalPoint L : ℂ) ^ 2 = (mirrorParameter L : ℂ) := by
  change (criticalRadius L : ℂ) ^ 2 = _
  exact_mod_cast criticalRadius_sq L

/-- The negative critical unit satisfies z squared equals q.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[status] proved; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
theorem negativeCriticalPoint_equation (L : ℝ) :
    (negativeCriticalPoint L : ℂ) ^ 2 = (mirrorParameter L : ℂ) := by
  change (-(criticalRadius L : ℂ)) ^ 2 = _
  rw [neg_sq]
  exact positiveCriticalPoint_equation L

/-- The two specified critical units exhaust the quadratic critical equation over C.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[status] proved; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
theorem criticalPoints_exhaustive (L : ℝ) (z : ℂˣ) :
    (z : ℂ) ^ 2 = (mirrorParameter L : ℂ) ↔
      z = positiveCriticalPoint L ∨ z = negativeCriticalPoint L := by
  rw [← positiveCriticalPoint_equation L, (Commute.all _ _).sq_eq_sq_iff_eq_or_eq_neg]
  change (z : ℂ) = (positiveCriticalPoint L : ℂ) ∨
    (z : ℂ) = (negativeCriticalPoint L : ℂ) ↔ _
  simp only [Units.val_inj]

/-- The two explicitly constructed critical units are distinct.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[status] proved; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
theorem criticalPoints_distinct (L : ℝ) : positiveCriticalPoint L ≠ negativeCriticalPoint L := by
  intro h
  have hh := congrArg (fun z : ℂˣ => (z : ℂ).re) h
  change criticalRadius L = -criticalRadius L at hh
  have hp := criticalRadius_pos L
  linarith

/-- For L positive, the positive critical unit is an actual point of the mirror annulus.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[status] definition; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
def positiveCriticalMirrorPoint (L : ℝ) (hL : 0 < L) : MirrorAnnulus L :=
  ⟨positiveCriticalPoint L,
    (criticalPointsInAnnulus L hL _ (positiveCriticalPoint_equation L)).2⟩

/-- For L positive, the negative critical unit is an actual point of the mirror annulus.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[status] definition; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
def negativeCriticalMirrorPoint (L : ℝ) (hL : 0 < L) : MirrorAnnulus L :=
  ⟨negativeCriticalPoint L,
    (criticalPointsInAnnulus L hL _ (negativeCriticalPoint_equation L)).2⟩

/-- The actual positive critical value is twice the critical radius.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[status] proved; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
theorem positiveCriticalValue (L : ℝ) :
    algebraicSuperpotential L (positiveCriticalPoint L) = 2 * (criticalRadius L : ℂ) := by
  change (criticalRadius L : ℂ) + (mirrorParameter L : ℂ) / (criticalRadius L : ℂ) = _
  rw [← positiveCriticalPoint_equation L]
  change (criticalRadius L : ℂ) + (criticalRadius L : ℂ) ^ 2 / (criticalRadius L : ℂ) = _
  have hn : (criticalRadius L : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (criticalRadius_pos L))
  field_simp
  ring

/-- The actual negative critical value is minus twice the critical radius.

[source] Auroux2007
[locator] Propositions 4.2 and 4.3, equations (4.1) and (4.2), pp.14-15; fixed-parameter domain and area normalization, p.17.
[relation] derived explicit rank-one calculation for the actual coordinate model
[status] proved; checked construction or support theorem.
[scope] The full complex-unit potential and its actual fixed-parameter annulus restriction remain distinct. Critical-point exhaustiveness is over C; it does not assert a characteristic-two analogue or a relative-differential/vanishing-cycle comparison. The formulas are derived calculations, not additional numbered claims quoted from Auroux.
-/
theorem negativeCriticalValue (L : ℝ) :
    algebraicSuperpotential L (negativeCriticalPoint L) = -(2 * (criticalRadius L : ℂ)) := by
  change -(criticalRadius L : ℂ) + (mirrorParameter L : ℂ) / (-(criticalRadius L : ℂ)) = _
  rw [← positiveCriticalPoint_equation L]
  change -(criticalRadius L : ℂ) + (criticalRadius L : ℂ) ^ 2 / (-(criticalRadius L : ℂ)) = _
  have hn : (criticalRadius L : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (criticalRadius_pos L))
  field_simp
  ring

end Toric.ProjectiveLineFibrationProofs
