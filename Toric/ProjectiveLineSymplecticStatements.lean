module
public import Toric.ProjectiveLineSYZStatements
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.Complex.Exponential

/-!
# Explicit differential-form and tangent interfaces for the projective-line example

On the affine complex coordinate, define
  omega_L = 2*L/(1+|x|^2)^2 * d(Re x) wedge d(Im x),
  Omega_x(v) = v/x,  xi(x)=i*x.
The first is 2*L times the Fubini--Study form in Cannas da Silva (2006),
Section 3.4 example (7), p.120. The convention for the Hamiltonian identity
is i_xi omega_L = -d(mu), with mu=L*|x|^2/(1+|x|^2), as used in the
calculation following Auroux equation (4.1), p.15.

All two-forms are actual continuous alternating maps. Their smoothness and
closedness targets use Mathlib ContDiff and extDeriv on normed spaces.
Their status is separate from the proved pointwise algebra. In particular,
nondegeneracy for L>0, the angular line's dimension one, isotropy, and the
phase-pi/2 identity Omega_x(t*i*x)=i*t are proved. The explicit phase-line
predicate requires ambient nondegeneracy, dimension one, isotropy, vanishing
real part of Omega on the line and nonvanishing of its restriction.

The actual derivative of mu, and identification of its derivative kernel
with the angular line, remain separately stated. Consequently the final
fiber-tangent assertions are target propositions, not a claim that the
whole special-Lagrangian fibration theorem has already been proved.

On the mirror coordinate we choose the explicit cylindrical positive form
|z|^(-2)*d(Re z) wedge d(Im z). This auxiliary Kähler candidate is specified
here, not asserted equal to the geometric moduli-space form of Auroux
Definition 2.8. Its closedness, smoothness and logarithmic-fiber tangent
properties are separate statements. No global manifold differential-form
API or analytic-to-Scheme comparison is assumed.
-/

@[expose] public noncomputable section
open Complex Topology
namespace Toric.ProjectiveLineSymplecticStatements

/-- The actual determinant alternating form relative to the real basis 1,i of C.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] explicit coordinate construction
[status] definition; actual construction or checked supporting law.
[scope] The source affine Fubini--Study form is dx wedge dy/(1+|x|^2)^2. The constructed form is scaled by 2*L. ContDiff and extDeriv are the actual normed-space calculus APIs, not uninterpreted predicates.
-/
def standardAreaAlgebra : ℂ [⋀^Fin 2]→ₗ[ℝ] ℝ := Complex.basisOneI.det

/-- The determinant form has the usual dx wedge dy coordinate formula.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] supporting pointwise law proved in Lean
[status] proved; actual construction or checked supporting law.
[scope] The source affine Fubini--Study form is dx wedge dy/(1+|x|^2)^2. The constructed form is scaled by 2*L. ContDiff and extDeriv are the actual normed-space calculus APIs, not uninterpreted predicates.
-/
theorem standardAreaAlgebra_apply (v : Fin 2 → ℂ) :
    standardAreaAlgebra v = (v 0).re * (v 1).im - (v 1).re * (v 0).im := by
  rw [standardAreaAlgebra, Module.Basis.det_apply, Matrix.det_fin_two]
  rfl

/-- The standard area form as an actual continuous alternating map.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] explicit coordinate construction
[status] definition; actual construction or checked supporting law.
[scope] The source affine Fubini--Study form is dx wedge dy/(1+|x|^2)^2. The constructed form is scaled by 2*L. ContDiff and extDeriv are the actual normed-space calculus APIs, not uninterpreted predicates.
-/
def standardAreaForm : ℂ [⋀^Fin 2]→L[ℝ] ℝ where
  __ := standardAreaAlgebra
  cont := by
    change Continuous (fun v : Fin 2 → ℂ => standardAreaAlgebra v)
    simp_rw [standardAreaAlgebra_apply]
    fun_prop

/-- The explicitly normalized Fubini--Study scalar coefficient.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] explicit coordinate construction
[status] definition; actual construction or checked supporting law.
[scope] The source affine Fubini--Study form is dx wedge dy/(1+|x|^2)^2. The constructed form is scaled by 2*L. ContDiff and extDeriv are the actual normed-space calculus APIs, not uninterpreted predicates.
-/
def fubiniStudyFactor (L : ℝ) (x : ℂ) : ℝ := 2 * L / (1 + ‖x‖ ^ 2) ^ 2

/-- The actual scaled Fubini--Study two-form on the complex affine coordinate.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] explicit coordinate construction
[status] definition; actual construction or checked supporting law.
[scope] The source affine Fubini--Study form is dx wedge dy/(1+|x|^2)^2. The constructed form is scaled by 2*L. ContDiff and extDeriv are the actual normed-space calculus APIs, not uninterpreted predicates.
-/
def fubiniStudyForm (L : ℝ) (x : ℂ) : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  fubiniStudyFactor L x • standardAreaForm

/-- The explicit infinitesimal angular vector i*x.

[source] Auroux2007
[locator] Definition 2.1, p.3; Section 4.1 and Lemma 4.1, p.14; equation (4.1) and following Hamiltonian calculation, p.15.
[relation] explicit coordinate construction
[status] definition; actual construction or checked supporting law.
[scope] The phase condition is Re(Omega)=0, equivalent to Im(exp(-i*pi/2)*Omega)=0. This is pointwise tangent geometry. A claim about an actual fibration also requires the separately stated derivative and kernel identifications.
-/
def angularVector (x : ℂ) : ℂ := I * x

/-- The actual real radial covector u*Re(x)+v*Im(x).

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] explicit coordinate construction
[status] definition; actual construction or checked supporting law.
[scope] The source affine Fubini--Study form is dx wedge dy/(1+|x|^2)^2. The constructed form is scaled by 2*L. ContDiff and extDeriv are the actual normed-space calculus APIs, not uninterpreted predicates.
-/
def radialCovector (x : ℂ) : ℂ →L[ℝ] ℝ :=
  x.re • Complex.reCLM + x.im • Complex.imCLM

/-- The specified candidate differential of the actual moment-coordinate function.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] explicit coordinate construction
[source] Cannas2019
[locator] Section 3, example (1'), p.127.
[relation] coordinate moment formula rescaled by 2*L; contraction sign is specified independently
[status] definition; actual construction or checked supporting law.
[scope] The source affine Fubini--Study form is dx wedge dy/(1+|x|^2)^2. The constructed form is scaled by 2*L. ContDiff and extDeriv are the actual normed-space calculus APIs, not uninterpreted predicates.
-/
def momentCovector (L : ℝ) (x : ℂ) : ℂ →L[ℝ] ℝ :=
  fubiniStudyFactor L x • radialCovector x

/-- The actual real line spanned by the angular vector at x.

[source] Auroux2007
[locator] Definition 2.1, p.3; Section 4.1 and Lemma 4.1, p.14; equation (4.1) and following Hamiltonian calculation, p.15.
[relation] explicit coordinate construction
[status] definition; actual construction or checked supporting law.
[scope] The phase condition is Re(Omega)=0, equivalent to Im(exp(-i*pi/2)*Omega)=0. This is pointwise tangent geometry. A claim about an actual fibration also requires the separately stated derivative and kernel identifications.
-/
def angularLine (x : ℂ) : Submodule ℝ ℂ := Submodule.span ℝ {angularVector x}

/-- The actual logarithmic covector v to v/x, viewed as a continuous real-linear map.

[source] Auroux2007
[locator] Definition 2.1, p.3; Section 4.1 and Lemma 4.1, p.14; equation (4.1) and following Hamiltonian calculation, p.15.
[relation] explicit coordinate construction
[status] definition; actual construction or checked supporting law.
[scope] The phase condition is Re(Omega)=0, equivalent to Im(exp(-i*pi/2)*Omega)=0. This is pointwise tangent geometry. A claim about an actual fibration also requires the separately stated derivative and kernel identifications.
-/
def logCovector (x : ℂ) : ℂ →L[ℝ] ℂ :=
  x⁻¹ • ContinuousLinearMap.id ℝ ℂ

/-- The logarithmic covector represented as an actual continuous alternating one-form.

[source] Auroux2007
[locator] Definition 2.1, p.3; Section 4.1 and Lemma 4.1, p.14; equation (4.1) and following Hamiltonian calculation, p.15.
[relation] explicit coordinate construction
[status] definition; actual construction or checked supporting law.
[scope] The phase condition is Re(Omega)=0, equivalent to Im(exp(-i*pi/2)*Omega)=0. This is pointwise tangent geometry. A claim about an actual fibration also requires the separately stated derivative and kernel identifications.
-/
def logOneForm (x : ℂ) : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ 0 (logCovector x)

/-- For L>0 the scaled Fubini--Study coefficient is positive.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] supporting pointwise law proved in Lean
[status] proved; actual construction or checked supporting law.
[scope] The source affine Fubini--Study form is dx wedge dy/(1+|x|^2)^2. The constructed form is scaled by 2*L. ContDiff and extDeriv are the actual normed-space calculus APIs, not uninterpreted predicates.
-/
theorem fubiniStudyFactor_pos (L : ℝ) (hL : 0 < L) (x : ℂ) :
    0 < fubiniStudyFactor L x := by
  unfold fubiniStudyFactor
  positivity

/-- The constructed two-form evaluates by the displayed determinant formula.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] supporting pointwise law proved in Lean
[status] proved; actual construction or checked supporting law.
[scope] The source affine Fubini--Study form is dx wedge dy/(1+|x|^2)^2. The constructed form is scaled by 2*L. ContDiff and extDeriv are the actual normed-space calculus APIs, not uninterpreted predicates.
-/
theorem fubiniStudyForm_apply (L : ℝ) (x u v : ℂ) :
    fubiniStudyForm L x ![u,v] =
      fubiniStudyFactor L x * (u.re * v.im - v.re * u.im) := by
  change fubiniStudyFactor L x * standardAreaAlgebra ![u,v] = _
  rw [standardAreaAlgebra_apply]
  rfl

/-- Contraction by the angular vector equals the negative specified moment covector.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] supporting pointwise law proved in Lean
[source] Cannas2019
[locator] Section 3, example (1'), p.127.
[relation] coordinate moment formula rescaled by 2*L; contraction sign is specified independently
[status] proved; actual construction or checked supporting law.
[scope] This proves the pointwise contraction identity with the specified candidate momentCovector. It becomes the Hamiltonian identity i_xi(omega)=-d(mu) after the separately stated derivative formula is supplied.
-/
theorem hamiltonianContraction (L : ℝ) (x v : ℂ) :
    fubiniStudyForm L x ![angularVector x,v] = -(momentCovector L x v) := by
  rw [fubiniStudyForm_apply]
  simp only [angularVector, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, Complex.mul_im, zero_add,
    momentCovector, radialCovector, smul_apply,
    add_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  ring

/-- The logarithmic covector evaluates to i*t on the real angular vector t*i*x.

[source] Auroux2007
[locator] Definition 2.1, p.3; Section 4.1 and Lemma 4.1, p.14; equation (4.1) and following Hamiltonian calculation, p.15.
[relation] supporting pointwise law proved in Lean
[status] proved; actual construction or checked supporting law.
[scope] The phase condition is Re(Omega)=0, equivalent to Im(exp(-i*pi/2)*Omega)=0. This is pointwise tangent geometry. A claim about an actual fibration also requires the separately stated derivative and kernel identifications.
-/
theorem logCovector_angular (x : ℂ) (hx : x ≠ 0) (t : ℝ) :
    logCovector x (t • angularVector x) = (t : ℂ) * I := by
  change x⁻¹ * ((t : ℂ) * (I * x)) = _
  field_simp

/-- The logarithmic covector has zero real part on every angular vector.

[source] Auroux2007
[locator] Definition 2.1, p.3; Section 4.1 and Lemma 4.1, p.14; equation (4.1) and following Hamiltonian calculation, p.15.
[relation] supporting pointwise law proved in Lean
[status] proved; actual construction or checked supporting law.
[scope] The phase condition is Re(Omega)=0, equivalent to Im(exp(-i*pi/2)*Omega)=0. This is pointwise tangent geometry. A claim about an actual fibration also requires the separately stated derivative and kernel identifications.
-/
theorem phasePiHalf (x : ℂ) (hx : x ≠ 0) (t : ℝ) :
    (logCovector x (t • angularVector x)).re = 0 := by
  rw [logCovector_angular x hx]
  simp

/-- The total smooth candidate moment function on the complex affine chart.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] explicit coordinate construction
[source] Cannas2019
[locator] Section 3, example (1'), p.127.
[relation] coordinate moment formula rescaled by 2*L; contraction sign is specified independently
[status] definition; actual construction or checked supporting law.
[scope] The source affine Fubini--Study form is dx wedge dy/(1+|x|^2)^2. The constructed form is scaled by 2*L. ContDiff and extDeriv are the actual normed-space calculus APIs, not uninterpreted predicates.
-/
def momentFunction (L : ℝ) (x : ℂ) : ℝ := L * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)

/-- The actual Frechet derivative of the moment function is the specified radial covector.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] derived differential-geometric target
[source] Cannas2019
[locator] Section 3, example (1'), p.127.
[relation] coordinate moment formula rescaled by 2*L; contraction sign is specified independently
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean, extDeriv; Mathlib/Analysis/Calculus/FDeriv/Defs.lean, HasFDerivAt; Mathlib/Analysis/Calculus/ContDiff/Defs.lean, ContDiff.
[relation] existing analytic definitions
[status] statement; target proposition defined, no proof supplied.
[scope] The source affine Fubini--Study form is dx wedge dy/(1+|x|^2)^2. The constructed form is scaled by 2*L. ContDiff and extDeriv are the actual normed-space calculus APIs, not uninterpreted predicates.
-/
def momentDerivativeStatement (L : ℝ) : Prop :=
  ∀ x : ℂ, HasFDerivAt (momentFunction L) (momentCovector L x) x

/-- The actual scaled Fubini--Study form is smooth as a function into continuous alternating maps.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] derived differential-geometric target
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean, extDeriv; Mathlib/Analysis/Calculus/FDeriv/Defs.lean, HasFDerivAt; Mathlib/Analysis/Calculus/ContDiff/Defs.lean, ContDiff.
[relation] existing analytic definitions
[status] statement; target proposition defined, no proof supplied.
[scope] The source affine Fubini--Study form is dx wedge dy/(1+|x|^2)^2. The constructed form is scaled by 2*L. ContDiff and extDeriv are the actual normed-space calculus APIs, not uninterpreted predicates.
-/
def formSmoothStatement (L : ℝ) : Prop := ContDiff ℝ ⊤ (fubiniStudyForm L)

/-- The actual exterior derivative of the scaled Fubini--Study form is zero.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] derived differential-geometric target
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean, extDeriv; Mathlib/Analysis/Calculus/FDeriv/Defs.lean, HasFDerivAt; Mathlib/Analysis/Calculus/ContDiff/Defs.lean, ContDiff.
[relation] existing analytic definitions
[status] statement; target proposition defined, no proof supplied.
[scope] The source affine Fubini--Study form is dx wedge dy/(1+|x|^2)^2. The constructed form is scaled by 2*L. ContDiff and extDeriv are the actual normed-space calculus APIs, not uninterpreted predicates.
-/
def formClosedStatement (L : ℝ) : Prop :=
  ∀ x : ℂ, extDeriv (fubiniStudyForm L) x = 0

/-- The constructed scaled Fubini--Study form is pointwise nondegenerate for L>0.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] supporting pointwise law proved in Lean
[status] proved; actual construction or checked supporting law.
[scope] The source affine Fubini--Study form is dx wedge dy/(1+|x|^2)^2. The constructed form is scaled by 2*L. ContDiff and extDeriv are the actual normed-space calculus APIs, not uninterpreted predicates.
-/
theorem form_nondegenerate (L : ℝ) (hL : 0 < L) (x u : ℂ)
    (hu : ∀ v : ℂ, fubiniStudyForm L x ![u,v] = 0) : u = 0 := by
  have hc : fubiniStudyFactor L x ≠ 0 := ne_of_gt (fubiniStudyFactor_pos L hL x)
  have h1 := hu 1
  have hi := hu I
  rw [fubiniStudyForm_apply] at h1 hi
  simp only [Complex.one_re, Complex.one_im, mul_zero, one_mul, zero_sub,
    mul_neg, neg_eq_zero] at h1
  simp only [Complex.I_re, Complex.I_im, mul_one, zero_mul, sub_zero] at hi
  apply Complex.ext
  · exact (mul_eq_zero.mp hi).resolve_left hc
  · exact (mul_eq_zero.mp h1).resolve_left hc

/-- The angular line has real dimension one at every nonzero complex point.

[source] Auroux2007
[locator] Definition 2.1, p.3; Section 4.1 and Lemma 4.1, p.14; equation (4.1) and following Hamiltonian calculation, p.15.
[relation] supporting pointwise law proved in Lean
[status] proved; actual construction or checked supporting law.
[scope] The phase condition is Re(Omega)=0, equivalent to Im(exp(-i*pi/2)*Omega)=0. This is pointwise tangent geometry. A claim about an actual fibration also requires the separately stated derivative and kernel identifications.
-/
theorem angularLine_dimension (x : ℂ) (hx : x ≠ 0) :
    Module.finrank ℝ (angularLine x) = 1 :=
  finrank_span_singleton (mul_ne_zero I_ne_zero hx)

/-- At a nonzero point and L>0 the specified moment covector has exactly the angular line as its kernel.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] derived differential-geometric target
[source] Cannas2019
[locator] Section 3, example (1'), p.127.
[relation] coordinate moment formula rescaled by 2*L; contraction sign is specified independently
[status] statement; target proposition defined, no proof supplied.
[scope] The source affine Fubini--Study form is dx wedge dy/(1+|x|^2)^2. The constructed form is scaled by 2*L. ContDiff and extDeriv are the actual normed-space calculus APIs, not uninterpreted predicates.
-/
def momentKernelStatement (L : ℝ) (_hL : 0 < L) : Prop :=
  ∀ x : ℂ, x ≠ 0 → LinearMap.ker (momentCovector L x).toLinearMap = angularLine x

/-- The actual two-form vanishes on pairs of vectors in the angular line.

[source] Auroux2007
[locator] Definition 2.1, p.3; Section 4.1 and Lemma 4.1, p.14; equation (4.1) and following Hamiltonian calculation, p.15.
[relation] supporting pointwise law proved in Lean
[status] proved; actual construction or checked supporting law.
[scope] The phase condition is Re(Omega)=0, equivalent to Im(exp(-i*pi/2)*Omega)=0. This is pointwise tangent geometry. A claim about an actual fibration also requires the separately stated derivative and kernel identifications.
-/
theorem angularLine_isotropic (L : ℝ) (x : ℂ) (u : ℂ) (hu : u ∈ angularLine x)
    (v : ℂ) (hv : v ∈ angularLine x) : fubiniStudyForm L x ![u,v] = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [fubiniStudyForm_apply]
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- The logarithmic one-form has zero exterior derivative away from zero.

[source] Auroux2007
[locator] Definition 2.1, p.3; Section 4.1 and Lemma 4.1, p.14; equation (4.1) and following Hamiltonian calculation, p.15.
[relation] derived differential-geometric target
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean, extDeriv; Mathlib/Analysis/Calculus/FDeriv/Defs.lean, HasFDerivAt; Mathlib/Analysis/Calculus/ContDiff/Defs.lean, ContDiff.
[relation] existing analytic definitions
[status] statement; target proposition defined, no proof supplied.
[scope] The phase condition is Re(Omega)=0, equivalent to Im(exp(-i*pi/2)*Omega)=0. This is pointwise tangent geometry. A claim about an actual fibration also requires the separately stated derivative and kernel identifications.
-/
def logFormClosedStatement : Prop :=
  ∀ x : ℂ, x ≠ 0 → extDeriv logOneForm x = 0

/-- The precise linear phase-pi/2 special-Lagrangian condition in the real plane C.

[source] Auroux2007
[locator] Definition 2.1, p.3; Section 4.1 and Lemma 4.1, p.14; equation (4.1) and following Hamiltonian calculation, p.15.
[relation] explicit coordinate construction
[status] definition; actual construction or checked supporting law.
[scope] Requires ambient nondegeneracy, real dimension one, isotropy, zero real part of the volume covector on the line, and injectivity of its restriction. An orientation making the imaginary volume positive is not chosen; the phase is understood modulo pi.
-/
def IsPhasePiHalfLagrangianLine (V : Submodule ℝ ℂ)
    (ω : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (Ω : ℂ →L[ℝ] ℂ) : Prop :=
  (∀ u : ℂ, (∀ v : ℂ, ω ![u,v] = 0) → u = 0) ∧
    Module.finrank ℝ V = 1 ∧
    (∀ u ∈ V, ∀ v ∈ V, ω ![u,v] = 0) ∧
    (∀ v ∈ V, (Ω v).re = 0) ∧ (∀ v ∈ V, Ω v = 0 → v = 0)

/-- For L>0 the actual angular line satisfies the stated phase-pi/2 Lagrangian-line predicate.

[source] Auroux2007
[locator] Definition 2.1, p.3; Section 4.1 and Lemma 4.1, p.14; equation (4.1) and following Hamiltonian calculation, p.15.
[relation] supporting pointwise law proved in Lean
[status] proved; actual construction or checked supporting law.
[scope] The phase condition is Re(Omega)=0, equivalent to Im(exp(-i*pi/2)*Omega)=0. This is pointwise tangent geometry. A claim about an actual fibration also requires the separately stated derivative and kernel identifications.
-/
theorem angularLine_special (L : ℝ) (hL : 0 < L) (x : ℂ) (hx : x ≠ 0) :
    IsPhasePiHalfLagrangianLine (angularLine x) (fubiniStudyForm L x) (logCovector x) := by
  refine ⟨form_nondegenerate L hL x, angularLine_dimension x hx, angularLine_isotropic L x, ?_, ?_⟩
  · intro v hv
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact phasePiHalf x hx t
  · intro v _ hv
    change x⁻¹ * v = 0 at hv
    exact (mul_eq_zero.mp hv).resolve_left (inv_ne_zero hx)

/-- The explicitly chosen cylindrical two-form on the nonzero complex coordinate.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] explicit coordinate construction
[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Definition 2.1, p.3.
[relation] chosen auxiliary differential model for the actual logarithmic projection; not an equality with the source moduli-space form
[status] definition; actual construction or checked supporting law.
[scope] This is a specified auxiliary cylindrical model on C^*. It is not asserted to equal Auroux Definition 2.8 geometric moduli-space form. Total functions at zero are used only for syntax; all cylindrical geometric and logarithmic-derivative assertions exclude zero.
-/
def cylindricalForm (z : ℂ) : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  (‖z‖ ^ 2)⁻¹ • standardAreaForm

/-- The actual scaled logarithmic projection, totalized on C for calculus syntax.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] explicit coordinate construction
[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Definition 2.1, p.3.
[relation] chosen auxiliary differential model for the actual logarithmic projection; not an equality with the source moduli-space form
[status] definition; actual construction or checked supporting law.
[scope] This is a specified auxiliary cylindrical model on C^*. It is not asserted to equal Auroux Definition 2.8 geometric moduli-space form. Total functions at zero are used only for syntax; all cylindrical geometric and logarithmic-derivative assertions exclude zero.
-/
def logProjectionFunction (z : ℂ) : ℝ := -Real.log ‖z‖ / (2 * Real.pi)

/-- The specified real differential of the scaled logarithmic projection.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] explicit coordinate construction
[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Definition 2.1, p.3.
[relation] chosen auxiliary differential model for the actual logarithmic projection; not an equality with the source moduli-space form
[status] definition; actual construction or checked supporting law.
[scope] This is a specified auxiliary cylindrical model on C^*. It is not asserted to equal Auroux Definition 2.8 geometric moduli-space form. Total functions at zero are used only for syntax; all cylindrical geometric and logarithmic-derivative assertions exclude zero.
-/
def logProjectionCovector (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (-(2 * Real.pi)⁻¹) • (Complex.reCLM.comp (logCovector z))

/-- The actual Frechet derivative of the logarithmic projection equals the specified covector away from zero.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] derived differential-geometric target
[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Definition 2.1, p.3.
[relation] chosen auxiliary differential model for the actual logarithmic projection; not an equality with the source moduli-space form
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean, extDeriv; Mathlib/Analysis/Calculus/FDeriv/Defs.lean, HasFDerivAt; Mathlib/Analysis/Calculus/ContDiff/Defs.lean, ContDiff.
[relation] existing analytic definitions
[status] statement; target proposition defined, no proof supplied.
[scope] This is a specified auxiliary cylindrical model on C^*. It is not asserted to equal Auroux Definition 2.8 geometric moduli-space form. Total functions at zero are used only for syntax; all cylindrical geometric and logarithmic-derivative assertions exclude zero.
-/
def logProjectionDerivativeStatement : Prop :=
  ∀ z : ℂ, z ≠ 0 → HasFDerivAt logProjectionFunction (logProjectionCovector z) z

/-- The chosen cylindrical form is smooth on the nonzero complex locus.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] derived differential-geometric target
[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Definition 2.1, p.3.
[relation] chosen auxiliary differential model for the actual logarithmic projection; not an equality with the source moduli-space form
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean, extDeriv; Mathlib/Analysis/Calculus/FDeriv/Defs.lean, HasFDerivAt; Mathlib/Analysis/Calculus/ContDiff/Defs.lean, ContDiff.
[relation] existing analytic definitions
[status] statement; target proposition defined, no proof supplied.
[scope] This is a specified auxiliary cylindrical model on C^*. It is not asserted to equal Auroux Definition 2.8 geometric moduli-space form. Total functions at zero are used only for syntax; all cylindrical geometric and logarithmic-derivative assertions exclude zero.
-/
def cylindricalSmoothStatement : Prop :=
  ContDiffOn ℝ ⊤ cylindricalForm {z : ℂ | z ≠ 0}

/-- The chosen cylindrical two-form is closed away from zero.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] derived differential-geometric target
[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Definition 2.1, p.3.
[relation] chosen auxiliary differential model for the actual logarithmic projection; not an equality with the source moduli-space form
[source] Mathlib401d
[locator] Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean, extDeriv; Mathlib/Analysis/Calculus/FDeriv/Defs.lean, HasFDerivAt; Mathlib/Analysis/Calculus/ContDiff/Defs.lean, ContDiff.
[relation] existing analytic definitions
[status] statement; target proposition defined, no proof supplied.
[scope] This is a specified auxiliary cylindrical model on C^*. It is not asserted to equal Auroux Definition 2.8 geometric moduli-space form. Total functions at zero are used only for syntax; all cylindrical geometric and logarithmic-derivative assertions exclude zero.
-/
def cylindricalClosedStatement : Prop :=
  ∀ z : ℂ, z ≠ 0 → extDeriv cylindricalForm z = 0

/-- The chosen cylindrical two-form is nondegenerate away from zero.

[source] Cannas2006
[locator] Section 1.1, pp.82-83; Section 3.4, Proposition 3.9, p.117, examples (3)-(4), p.119, and example (7), p.120.
[relation] derived differential-geometric target
[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Definition 2.1, p.3.
[relation] chosen auxiliary differential model for the actual logarithmic projection; not an equality with the source moduli-space form
[status] statement; target proposition defined, no proof supplied.
[scope] This is a specified auxiliary cylindrical model on C^*. It is not asserted to equal Auroux Definition 2.8 geometric moduli-space form. Total functions at zero are used only for syntax; all cylindrical geometric and logarithmic-derivative assertions exclude zero.
-/
def cylindricalNondegenerateStatement : Prop :=
  ∀ z u : ℂ, z ≠ 0 → (∀ v : ℂ, cylindricalForm z ![u,v] = 0) → u = 0

/-- The actual derivative kernel of the primal projection satisfies the phase-pi/2 Lagrangian-line condition.

[source] Auroux2007
[locator] Definition 2.1, p.3; Section 4.1 and Lemma 4.1, p.14; equation (4.1) and following Hamiltonian calculation, p.15.
[relation] derived differential-geometric target
[status] statement; target proposition defined, no proof supplied.
[scope] The phase condition is Re(Omega)=0, equivalent to Im(exp(-i*pi/2)*Omega)=0. This is pointwise tangent geometry. A claim about an actual fibration also requires the separately stated derivative and kernel identifications.
-/
def primalFiberTangentStatement (L : ℝ) (_hL : 0 < L) : Prop :=
  ∀ x : ℂ, x ≠ 0 →
    IsPhasePiHalfLagrangianLine (LinearMap.ker (fderiv ℝ (momentFunction L) x).toLinearMap)
      (fubiniStudyForm L x) (logCovector x)

/-- The actual derivative kernel of the mirror logarithmic projection satisfies the phase-pi/2 Lagrangian-line condition.

[source] Auroux2007
[locator] Definition 2.1, p.3; Section 4.1 and Lemma 4.1, p.14; equation (4.1) and following Hamiltonian calculation, p.15.
[relation] derived differential-geometric target
[status] statement; target proposition defined, no proof supplied.
[scope] The phase condition is Re(Omega)=0, equivalent to Im(exp(-i*pi/2)*Omega)=0. This is pointwise tangent geometry. A claim about an actual fibration also requires the separately stated derivative and kernel identifications.
-/
def mirrorFiberTangentStatement : Prop :=
  ∀ z : ℂ, z ≠ 0 →
    IsPhasePiHalfLagrangianLine (LinearMap.ker (fderiv ℝ logProjectionFunction z).toLinearMap)
      (cylindricalForm z) (logCovector z)

end Toric.ProjectiveLineSymplecticStatements
