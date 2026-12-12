module
public import Toric.ProjectiveLineSymplecticStatements
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Checked analytic laws for the explicit rank-one coordinate fibrations

This module proves all eleven analytic/tangent targets of
ProjectiveLineSymplecticStatements. The scalar fields and derivative domains
are explicit: the moment and log-radius maps have real Frechet derivatives;
the logarithmic form is complex-valued and real-linear. Its inverse-function
derivative is obtained by actual restriction of complex scalars to real ones.

The kernel statements identify the actual derivatives with the angular line.
The phase predicate includes ambient nondegeneracy, dimension one, isotropy,
vanishing real part of the logarithmic form and injectivity on the line.
Its phase is modulo pi without an orientation choice. Smoothness and exterior
closedness are separately checked, including d(dx/x)=0 away from zero.

These are statements on the actual real normed space C and its punctured
coordinate domain. No global manifold-form comparison, canonical bundle of
the Proj scheme, geometric H_1 calculation, flat-connection classification,
holomorphic mirror equivalence or disc-counting identity follows by naming.
The mirror cylindrical form is an explicitly chosen auxiliary form, not an
asserted identification with Auroux's moduli-space symplectic form.
-/

@[expose] public noncomputable section
open Complex Topology Toric.ProjectiveLineSymplecticStatements
namespace Toric.ProjectiveLineSymplecticProofs

/-- The coordinate radial covector is the actual real inner-product functional.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[source] Mathlib401d
[locator] Mathlib/Analysis/InnerProductSpace/Calculus.lean, hasStrictFDerivAt_norm_sq and contDiff_norm_sq; Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean, HasFDerivAt.log; Mathlib/Analysis/Calculus/Deriv/Inv.lean, HasDerivAt.fun_div.
[relation] existing derivative and smoothness API, with explicitly real scalar field
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem radialCovector_inner (x : ℂ) : radialCovector x = innerSL ℝ x := by
  ext v
  simp [radialCovector, Complex.inner, mul_comm]

/-- The actual real Frechet derivative of the displayed moment function.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[source] Mathlib401d
[locator] Mathlib/Analysis/InnerProductSpace/Calculus.lean, hasStrictFDerivAt_norm_sq and contDiff_norm_sq; Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean, HasFDerivAt.log; Mathlib/Analysis/Calculus/Deriv/Inv.lean, HasDerivAt.fun_div.
[relation] existing derivative and smoothness API, with explicitly real scalar field
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem moment_hasFDerivAt (L : ℝ) (x : ℂ) :
    HasFDerivAt (momentFunction L) (momentCovector L x) x := by
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hden : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have hg : HasDerivAt (fun t : ℝ => L * t / (1 + t))
      (L / (1 + ‖x‖ ^ 2) ^ 2) (‖x‖ ^ 2) := by
    convert ((hasDerivAt_id (‖x‖ ^ 2)).const_mul L).fun_div
      ((hasDerivAt_id (‖x‖ ^ 2)).const_add 1) hden using 1 <;> dsimp; ring
  have h := hg.comp_hasFDerivAt x hn
  convert h using 1
  · rfl
  · ext v
    simp only [momentCovector, fubiniStudyFactor, radialCovector_inner,
      smul_apply, smul_eq_mul]
    ring

/-- The moment-derivative target is proved with its exact stated type.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[source] Mathlib401d
[locator] Mathlib/Analysis/InnerProductSpace/Calculus.lean, hasStrictFDerivAt_norm_sq and contDiff_norm_sq; Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean, HasFDerivAt.log; Mathlib/Analysis/Calculus/Deriv/Inv.lean, HasDerivAt.fun_div.
[relation] existing derivative and smoothness API, with explicitly real scalar field
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem moment_derivative (L : ℝ) : momentDerivativeStatement L :=
  moment_hasFDerivAt L

/-- The logarithmic covector is injective away from zero.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem logCovector_injective (x : ℂ) (hx : x ≠ 0) : Function.Injective (logCovector x) := by
  intro u v h
  change x⁻¹ * u = x⁻¹ * v at h
  exact mul_left_cancel₀ (inv_ne_zero hx) h

/-- The angular line is precisely the zero-real-part locus of the logarithmic covector.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem angularLine_mem_iff (x : ℂ) (hx : x ≠ 0) (v : ℂ) :
    v ∈ angularLine x ↔ (logCovector x v).re = 0 := by
  constructor
  · intro hv
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact phasePiHalf x hx t
  · intro hv
    apply Submodule.mem_span_singleton.mpr
    refine ⟨(logCovector x v).im, ?_⟩
    apply logCovector_injective x hx
    rw [logCovector_angular x hx]
    apply Complex.ext
    · simpa using hv.symm
    · simp

/-- The radial covector is squared norm times the real part of dx/x.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem radialCovector_log (x : ℂ) (hx : x ≠ 0) (v : ℂ) :
    radialCovector x v = ‖x‖ ^ 2 * (logCovector x v).re := by
  have hn : Complex.normSq x ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr hx)
  simp [radialCovector, logCovector, Complex.mul_re, Complex.inv_re,
    Complex.inv_im, Complex.sq_norm]
  field_simp
  ring

/-- For L positive, the actual moment covector kernel is the angular line.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem moment_kernel (L : ℝ) (hL : 0 < L) (x : ℂ) (hx : x ≠ 0) :
    LinearMap.ker (momentCovector L x).toLinearMap = angularLine x := by
  ext v
  rw [angularLine_mem_iff x hx]
  change momentCovector L x v = 0 ↔ _
  change fubiniStudyFactor L x * radialCovector x v = 0 ↔ _
  rw [radialCovector_log x hx]
  simp only [mul_eq_zero, (ne_of_gt (fubiniStudyFactor_pos L hL x)), false_or,
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)]

/-- The actual differential kernel of the primal projection satisfies the phase-pi/2 line predicate.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem primalFiberTangent (L : ℝ) (hL : 0 < L) : primalFiberTangentStatement L hL := by
  intro x hx
  rw [(moment_hasFDerivAt L x).fderiv, moment_kernel L hL x hx]
  exact angularLine_special L hL x hx

/-- The log-radius function can be differentiated through logarithm of squared norm.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[source] Mathlib401d
[locator] Mathlib/Analysis/InnerProductSpace/Calculus.lean, hasStrictFDerivAt_norm_sq and contDiff_norm_sq; Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean, HasFDerivAt.log; Mathlib/Analysis/Calculus/Deriv/Inv.lean, HasDerivAt.fun_div.
[relation] existing derivative and smoothness API, with explicitly real scalar field
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem logProjection_eq_norm_sq (z : ℂ) :
    logProjectionFunction z = (-(4 * Real.pi)⁻¹) * Real.log (‖z‖ ^ 2) := by
  simp only [logProjectionFunction, Real.log_pow]
  push_cast
  ring

/-- The actual real Frechet derivative of the logarithmic mirror projection.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[source] Mathlib401d
[locator] Mathlib/Analysis/InnerProductSpace/Calculus.lean, hasStrictFDerivAt_norm_sq and contDiff_norm_sq; Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean, HasFDerivAt.log; Mathlib/Analysis/Calculus/Deriv/Inv.lean, HasDerivAt.fun_div.
[relation] existing derivative and smoothness API, with explicitly real scalar field
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem logProjection_hasFDerivAt (x : ℂ) (hx : x ≠ 0) :
    HasFDerivAt logProjectionFunction (logProjectionCovector x) x := by
  have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.log hn).const_mul
    (-(4 * Real.pi)⁻¹))
  have heq : logProjectionFunction =
      fun z : ℂ => (-(4 * Real.pi)⁻¹) * Real.log (‖z‖ ^ 2) :=
    funext logProjection_eq_norm_sq
  rw [heq]
  convert h using 1
  ext v
  simp only [logProjectionCovector, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, smul_eq_mul]
  rw [← radialCovector_inner, radialCovector_log x hx]
  field_simp
  ring

/-- The logarithmic projection covector has the angular line as its kernel.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem logProjection_kernel (x : ℂ) (hx : x ≠ 0) :
    LinearMap.ker (logProjectionCovector x).toLinearMap = angularLine x := by
  ext v
  rw [angularLine_mem_iff x hx]
  change (-(2 * Real.pi)⁻¹) * (logCovector x v).re = 0 ↔ _
  have hc : -(2 * Real.pi)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  simp only [mul_eq_zero, hc, false_or]

/-- The chosen cylindrical two-form is nondegenerate away from zero.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem cylindrical_nondegenerate (z u : ℂ) (hz : z ≠ 0)
    (hu : ∀ v : ℂ, cylindricalForm z ![u,v] = 0) : u = 0 := by
  have hc : (‖z‖ ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  have hf : ∀ v : ℂ, (‖z‖ ^ 2)⁻¹ * (u.re * v.im - v.re * u.im) = 0 := by
    intro v
    convert hu v using 1
    change _ = (‖z‖ ^ 2)⁻¹ * standardAreaAlgebra ![u,v]
    rw [standardAreaAlgebra_apply]
    rfl
  have h1 := hf 1
  have hi := hf I
  simp only [Complex.one_re, Complex.one_im, mul_zero, one_mul, zero_sub,
    mul_neg, neg_eq_zero] at h1
  simp only [Complex.I_re, Complex.I_im, mul_one, zero_mul, sub_zero] at hi
  apply Complex.ext
  · exact (mul_eq_zero.mp hi).resolve_left hc
  · exact (mul_eq_zero.mp h1).resolve_left hc

/-- The angular line is isotropic for the chosen cylindrical form.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem cylindrical_angular_isotropic (z u v : ℂ)
    (hu : u ∈ angularLine z) (hv : v ∈ angularLine z) :
    cylindricalForm z ![u,v] = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
  change (‖z‖ ^ 2)⁻¹ * standardAreaAlgebra ![a • angularVector z,b • angularVector z] = 0
  rw [standardAreaAlgebra_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- The angular line satisfies the precise phase-pi/2 predicate for the mirror coordinate forms.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem cylindrical_angular_special (z : ℂ) (hz : z ≠ 0) :
    IsPhasePiHalfLagrangianLine (angularLine z) (cylindricalForm z) (logCovector z) := by
  refine ⟨fun u hu => cylindrical_nondegenerate z u hz hu, angularLine_dimension z hz,
    fun u hu v hv => cylindrical_angular_isotropic z u v hu hv, ?_, ?_⟩
  · intro v hv
    exact (angularLine_mem_iff z hz v).mp hv
  · intro v _ hv
    apply logCovector_injective z hz
    simpa using hv

/-- The actual differential kernel of the mirror projection satisfies the phase-pi/2 line predicate.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem mirrorFiberTangent : mirrorFiberTangentStatement := by
  intro z hz
  rw [(logProjection_hasFDerivAt z hz).fderiv, logProjection_kernel z hz]
  exact cylindrical_angular_special z hz

/-- Every real alternating three-form on the real two-dimensional space C is zero.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Alternating/Basic.lean, AlternatingMap.map_linearDependent; Mathlib/LinearAlgebra/Complex/FiniteDimensional.lean, Complex.finrank_real_complex; Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean, extDeriv.
[relation] actual dimension and exterior-derivative proof
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem alternatingThree_zero (ω : ℂ [⋀^Fin 3]→L[ℝ] ℝ) : ω = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  exact ω.toAlternatingMap.map_linearDependent v (fun h => by
    have hc := h.fintype_card_le_finrank
    norm_num [Complex.finrank_real_complex] at hc)

/-- The exterior derivative of the actual Fubini-Study two-form is zero.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Alternating/Basic.lean, AlternatingMap.map_linearDependent; Mathlib/LinearAlgebra/Complex/FiniteDimensional.lean, Complex.finrank_real_complex; Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean, extDeriv.
[relation] actual dimension and exterior-derivative proof
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem form_closed (L : ℝ) : formClosedStatement L := by
  intro x
  exact alternatingThree_zero (extDeriv (fubiniStudyForm L) x)

/-- The exterior derivative of the actual cylindrical two-form is zero away from zero.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Alternating/Basic.lean, AlternatingMap.map_linearDependent; Mathlib/LinearAlgebra/Complex/FiniteDimensional.lean, Complex.finrank_real_complex; Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean, extDeriv.
[relation] actual dimension and exterior-derivative proof
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem cylindrical_closed : cylindricalClosedStatement := by
  intro z _
  exact alternatingThree_zero (extDeriv cylindricalForm z)

/-- The actual scaled Fubini-Study two-form is smooth on C.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[source] Mathlib401d
[locator] Mathlib/Analysis/InnerProductSpace/Calculus.lean, hasStrictFDerivAt_norm_sq and contDiff_norm_sq; Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean, HasFDerivAt.log; Mathlib/Analysis/Calculus/Deriv/Inv.lean, HasDerivAt.fun_div.
[relation] existing derivative and smoothness API, with explicitly real scalar field
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem form_smooth (L : ℝ) : formSmoothStatement L := by
  have hn : ContDiff ℝ ⊤ (fun x : ℂ => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  exact (contDiff_const.div ((contDiff_const.add hn).pow 2) (fun x => by positivity)).smul
    contDiff_const

/-- The actual cylindrical two-form is smooth on the punctured coordinate domain.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[source] Mathlib401d
[locator] Mathlib/Analysis/InnerProductSpace/Calculus.lean, hasStrictFDerivAt_norm_sq and contDiff_norm_sq; Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean, HasFDerivAt.log; Mathlib/Analysis/Calculus/Deriv/Inv.lean, HasDerivAt.fun_div.
[relation] existing derivative and smoothness API, with explicitly real scalar field
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem cylindrical_smooth : cylindricalSmoothStatement := by
  have hn : ContDiffOn ℝ ⊤ (fun z : ℂ => ‖z‖ ^ 2) {z : ℂ | z ≠ 0} :=
    (contDiff_norm_sq ℝ).contDiffOn
  exact (hn.inv (fun z hz => pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).smul
    contDiffOn_const

/-- The constant complex-valued real one-form associated to the identity map.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/FDeriv/RestrictScalars.lean, HasFDerivAt.restrictScalars; Mathlib/Analysis/Calculus/FDeriv/Mul.lean, HasFDerivAt.smul_const; Mathlib/Analysis/Normed/Module/Alternating/Uncurry/Fin.lean, alternatizeUncurryFin_apply.
[relation] complex-valued real one-form derivative and explicit alternating cancellation
[status] definition; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
def standardComplexOneForm : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ 0 (ContinuousLinearMap.id ℝ ℂ)

/-- The actual logarithmic one-form is inverse coordinate times the constant one-form.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/FDeriv/RestrictScalars.lean, HasFDerivAt.restrictScalars; Mathlib/Analysis/Calculus/FDeriv/Mul.lean, HasFDerivAt.smul_const; Mathlib/Analysis/Normed/Module/Alternating/Uncurry/Fin.lean, alternatizeUncurryFin_apply.
[relation] complex-valued real one-form derivative and explicit alternating cancellation
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem logOneForm_eq_smul (x : ℂ) : logOneForm x = x⁻¹ • standardComplexOneForm := by
  ext v
  rfl

/-- The derivative of the logarithmic one-form uses the real restriction of the complex inverse derivative.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/FDeriv/RestrictScalars.lean, HasFDerivAt.restrictScalars; Mathlib/Analysis/Calculus/FDeriv/Mul.lean, HasFDerivAt.smul_const; Mathlib/Analysis/Normed/Module/Alternating/Uncurry/Fin.lean, alternatizeUncurryFin_apply.
[relation] complex-valued real one-form derivative and explicit alternating cancellation
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem logOneForm_hasFDerivAt (x : ℂ) (hx : x ≠ 0) :
    HasFDerivAt logOneForm
      (((ContinuousLinearMap.toSpanSingleton ℂ (-(x ^ 2)⁻¹)).restrictScalars ℝ).smulRight
        standardComplexOneForm) x := by
  have h := ((hasFDerivAt_inv hx).restrictScalars ℝ).smul_const standardComplexOneForm
  have heq : logOneForm = fun y : ℂ => y⁻¹ • standardComplexOneForm := funext logOneForm_eq_smul
  rw [heq]
  exact h

/-- The actual logarithmic one-form dx/x is closed away from zero.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, and example (7), p.120.
[relation] scaled affine Fubini-Study and symplectic coordinate model
[source] Auroux2007
[locator] Definition 2.1, p.3; Lemma 4.1, p.14; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] phase condition and toric logarithmic coordinate model; normalization explicitly fixed
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/FDeriv/RestrictScalars.lean, HasFDerivAt.restrictScalars; Mathlib/Analysis/Calculus/FDeriv/Mul.lean, HasFDerivAt.smul_const; Mathlib/Analysis/Normed/Module/Alternating/Uncurry/Fin.lean, alternatizeUncurryFin_apply.
[relation] complex-valued real one-form derivative and explicit alternating cancellation
[status] proved; checked construction or support theorem.
[scope] The actual coordinate functions and normed-space differential forms are used. L>0 and x≠0 are retained precisely where required. The phase is modulo pi without an orientation choice; the mirror cylindrical form is auxiliary. Global manifold/sheaf comparisons, geometric SYZ existence and disc counts are not asserted.
-/
theorem logForm_closed : logFormClosedStatement := by
  intro x hx
  unfold extDeriv
  rw [(logOneForm_hasFDerivAt x hx).fderiv]
  apply ContinuousAlternatingMap.ext
  intro v
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
    standardComplexOneForm,
    Fin.removeNth, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

end Toric.ProjectiveLineSymplecticProofs
