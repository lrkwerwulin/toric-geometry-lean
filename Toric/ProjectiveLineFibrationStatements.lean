module
public import Toric.SemiFlatTorusStatements
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Two explicit circle fibrations for the projective-line coordinate model

For L>0 the primal projection on C^* is
  x |-> L*|x|^2/(1+|x|^2),
with inverse radius sqrt(b/(L-b)). The mirror domain is the actual annulus
  exp(-2*pi*L)<|z|<1,
with projection -log|z|/(2*pi) and inverse coordinate exp(-2*pi*b)*theta.
Both projections have actual global Mathlib bundle trivializations. All inverse
and continuity laws needed for these trivializations are proved. The mirror
fiber is identified with the rank-one unitary lattice-character space.

The source moment map in Cannas da Silva, Section 3 example (1'), p.127 is
|z_1|^2/(2*(|z_0|^2+|z_1|^2)). Our function rescales it by 2*L and uses an
affine coordinate x (homogeneous coordinates may be interchanged). L is the
length of the moment interval; with angular period 2*pi its area parameter
is 2*pi*L. The compatible form and its Hamiltonian identity are separate
geometric assertions, not part of the proved topological trivialization.

The candidate Laurent function is W=z+exp(-2*pi*L)/z, the specialization of
Auroux's facet formula to normals +1,-1 and offsets 0,L. Its restriction to
the annulus and its extension to all of C^* are separately defined.
No disc-counting theorem is built into these definitions. Scheme/analytic
comparison, the anti-canonical identification and special-Lagrangian
geometry must be supplied separately. This module does not identify the
analytic topology with the Zariski topology of a projective Scheme.
-/

@[expose] public noncomputable section
open Complex Topology
open Toric.SemiFlatTorusStatements
namespace Toric.ProjectiveLineFibrationStatements

/-- The actual open moment interval (0,L).

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127; moment formula H_1 on p.127.
[relation] explicit coordinate specialization; source formula rescaled by 2*L
[status] definition; constructed or verified in Lean.
[scope] A concrete function or topological coordinate fact on complex units. The symplectic form, Hamiltonian identity and identification with the projective analytic complement are separate geometric tasks. L is the interval length, not the total symplectic area.
-/
abbrev MomentBase (L : ℝ) := Set.Ioo (0 : ℝ) L

/-- The scaled projective-line moment-coordinate formula on nonzero complex points.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127; moment formula H_1 on p.127.
[relation] explicit coordinate specialization; source formula rescaled by 2*L
[status] definition; constructed or verified in Lean.
[scope] A concrete function or topological coordinate fact on complex units. The symplectic form, Hamiltonian identity and identification with the projective analytic complement are separate geometric tasks. L is the interval length, not the total symplectic area.
-/
def momentValue (L : ℝ) (x : ℂˣ) : ℝ :=
  L * ‖(x : ℂ)‖ ^ 2 / (1 + ‖(x : ℂ)‖ ^ 2)

/-- For L>0 the actual moment-coordinate value lies strictly between 0 and L.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127; moment formula H_1 on p.127.
[relation] supporting coordinate law proved in Lean; source formula rescaled by 2*L
[status] proved; constructed or verified in Lean.
[scope] A concrete function or topological coordinate fact on complex units. The symplectic form, Hamiltonian identity and identification with the projective analytic complement are separate geometric tasks. L is the interval length, not the total symplectic area.
-/
theorem momentValue_mem (L : ℝ) (hL : 0 < L) (x : ℂˣ) :
    momentValue L x ∈ Set.Ioo (0 : ℝ) L := by
  have hx : 0 < ‖(x : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (Units.ne_zero x))
  have hd : 0 < 1 + ‖(x : ℂ)‖ ^ 2 := by positivity
  constructor
  · exact div_pos (mul_pos hL hx) hd
  · change L * ‖(x : ℂ)‖ ^ 2 / (1 + ‖(x : ℂ)‖ ^ 2) < L
    apply (div_lt_iff₀ hd).mpr
    nlinarith

/-- The actual primal projection from the punctured affine coordinate to the open moment interval.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127; moment formula H_1 on p.127.
[relation] explicit coordinate specialization; source formula rescaled by 2*L
[status] definition; constructed or verified in Lean.
[scope] A concrete function or topological coordinate fact on complex units. The symplectic form, Hamiltonian identity and identification with the projective analytic complement are separate geometric tasks. L is the interval length, not the total symplectic area.
-/
def momentProjection (L : ℝ) (hL : 0 < L) (x : ℂˣ) : MomentBase L :=
  ⟨momentValue L x, momentValue_mem L hL x⟩

/-- The explicit positive radius solving the primal moment equation.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127; moment formula H_1 on p.127.
[relation] explicit coordinate specialization; source formula rescaled by 2*L
[status] definition; constructed or verified in Lean.
[scope] A concrete function or topological coordinate fact on complex units. The symplectic form, Hamiltonian identity and identification with the projective analytic complement are separate geometric tasks. L is the interval length, not the total symplectic area.
-/
def primalRadius (L : ℝ) (b : MomentBase L) : ℝ := Real.sqrt (b.val / (L - b.val))

/-- The reconstructed radius is strictly positive at every point of the open interval.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127; moment formula H_1 on p.127.
[relation] supporting coordinate law proved in Lean; source formula rescaled by 2*L
[status] proved; constructed or verified in Lean.
[scope] A concrete function or topological coordinate fact on complex units. The symplectic form, Hamiltonian identity and identification with the projective analytic complement are separate geometric tasks. L is the interval length, not the total symplectic area.
-/
theorem primalRadius_pos (L : ℝ) (b : MomentBase L) : 0 < primalRadius L b := by
  exact Real.sqrt_pos.2 (div_pos b.property.1 (sub_pos.2 b.property.2))

/-- The square of the reconstructed radius is the prescribed moment-coordinate quotient.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127; moment formula H_1 on p.127.
[relation] supporting coordinate law proved in Lean; source formula rescaled by 2*L
[status] proved; constructed or verified in Lean.
[scope] A concrete function or topological coordinate fact on complex units. The symplectic form, Hamiltonian identity and identification with the projective analytic complement are separate geometric tasks. L is the interval length, not the total symplectic area.
-/
theorem primalRadius_sq (L : ℝ) (b : MomentBase L) :
    primalRadius L b ^ 2 = b.val / (L - b.val) := by
  exact Real.sq_sqrt (le_of_lt (div_pos b.property.1 (sub_pos.2 b.property.2)))

/-- The actual nonzero complex point reconstructed from a moment value and a phase.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127; moment formula H_1 on p.127.
[relation] explicit coordinate specialization; source formula rescaled by 2*L
[status] definition; constructed or verified in Lean.
[scope] A concrete function or topological coordinate fact on complex units. The symplectic form, Hamiltonian identity and identification with the projective analytic complement are separate geometric tasks. L is the interval length, not the total symplectic area.
-/
def primalPoint (L : ℝ) (b : MomentBase L) (θ : Circle) : ℂˣ :=
  Units.mk0 (((primalRadius L b : ℝ) : ℂ) * (θ : ℂ))
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (primalRadius_pos L b))) θ.coe_ne_zero)

/-- The reconstructed primal point has the specified radius.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127; moment formula H_1 on p.127.
[relation] supporting coordinate law proved in Lean; source formula rescaled by 2*L
[status] proved; constructed or verified in Lean.
[scope] A concrete function or topological coordinate fact on complex units. The symplectic form, Hamiltonian identity and identification with the projective analytic complement are separate geometric tasks. L is the interval length, not the total symplectic area.
-/
theorem norm_primalPoint (L : ℝ) (b : MomentBase L) (θ : Circle) :
    ‖(primalPoint L b θ : ℂ)‖ = primalRadius L b := by
  change ‖(primalRadius L b : ℂ) * (θ : ℂ)‖ = _
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (primalRadius_pos L b)]

/-- The moment-coordinate formula recovers the prescribed base point.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127; moment formula H_1 on p.127.
[relation] supporting coordinate law proved in Lean; source formula rescaled by 2*L
[status] proved; constructed or verified in Lean.
[scope] A concrete function or topological coordinate fact on complex units. The symplectic form, Hamiltonian identity and identification with the projective analytic complement are separate geometric tasks. L is the interval length, not the total symplectic area.
-/
theorem momentValue_primalPoint (L : ℝ) (b : MomentBase L) (θ : Circle) :
    momentValue L (primalPoint L b θ) = b.val := by
  have hd : L - b.val ≠ 0 := ne_of_gt (sub_pos.2 b.property.2)
  have hL : L ≠ 0 := ne_of_gt (lt_trans b.property.1 b.property.2)
  rw [momentValue, norm_primalPoint, primalRadius_sq]
  apply (div_eq_iff (ne_of_gt (show 0 < 1 + b.val / (L - b.val) by
    have hp : 0 < b.val / (L - b.val) := div_pos b.property.1 (sub_pos.2 b.property.2)
    positivity))).2
  field_simp
  ring

/-- The phase of the reconstructed primal point is the prescribed unit-circle element.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127; moment formula H_1 on p.127.
[relation] supporting coordinate law proved in Lean; source formula rescaled by 2*L
[status] proved; constructed or verified in Lean.
[scope] A concrete function or topological coordinate fact on complex units. The symplectic form, Hamiltonian identity and identification with the projective analytic complement are separate geometric tasks. L is the interval length, not the total symplectic area.
-/
theorem phase_primalPoint (L : ℝ) (b : MomentBase L) (θ : Circle) :
    phase (primalPoint L b θ) = θ := by
  apply Circle.ext
  change ((primalRadius L b : ℂ) * (θ : ℂ)) /
    (‖(primalPoint L b θ : ℂ)‖ : ℂ) = (θ : ℂ)
  rw [norm_primalPoint]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (primalRadius_pos L b)))

/-- The inverse radius formula recovers the norm of an arbitrary nonzero complex point.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127; moment formula H_1 on p.127.
[relation] supporting coordinate law proved in Lean; source formula rescaled by 2*L
[status] proved; constructed or verified in Lean.
[scope] A concrete function or topological coordinate fact on complex units. The symplectic form, Hamiltonian identity and identification with the projective analytic complement are separate geometric tasks. L is the interval length, not the total symplectic area.
-/
theorem primalRadius_momentProjection (L : ℝ) (hL : 0 < L) (x : ℂˣ) :
    primalRadius L (momentProjection L hL x) = ‖(x : ℂ)‖ := by
  have hd : (1 + ‖(x : ℂ)‖ ^ 2) ≠ 0 := ne_of_gt (by positivity)
  have hL0 : L ≠ 0 := ne_of_gt hL
  have hv : momentValue L x / (L - momentValue L x) = ‖(x : ℂ)‖ ^ 2 := by
    unfold momentValue
    field_simp
    ring
  change Real.sqrt (momentValue L x / (L - momentValue L x)) = _
  rw [hv, Real.sqrt_sq (norm_nonneg _)]

/-- The moment value and phase reconstruct every nonzero complex point.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127; moment formula H_1 on p.127.
[relation] supporting coordinate law proved in Lean; source formula rescaled by 2*L
[status] proved; constructed or verified in Lean.
[scope] A concrete function or topological coordinate fact on complex units. The symplectic form, Hamiltonian identity and identification with the projective analytic complement are separate geometric tasks. L is the interval length, not the total symplectic area.
-/
theorem primalPoint_moment_phase (L : ℝ) (hL : 0 < L) (x : ℂˣ) :
    primalPoint L (momentProjection L hL x) (phase x) = x := by
  apply Units.ext
  change (primalRadius L (momentProjection L hL x) : ℂ) *
    ((x : ℂ) / (‖(x : ℂ)‖ : ℂ)) = (x : ℂ)
  rw [primalRadius_momentProjection]
  field_simp

/-- The actual moment-coordinate projection is continuous.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127; moment formula H_1 on p.127.
[relation] supporting coordinate law proved in Lean; source formula rescaled by 2*L
[status] proved; constructed or verified in Lean.
[scope] A concrete function or topological coordinate fact on complex units. The symplectic form, Hamiltonian identity and identification with the projective analytic complement are separate geometric tasks. L is the interval length, not the total symplectic area.
-/
theorem continuous_momentProjection (L : ℝ) (hL : 0 < L) :
    Continuous (momentProjection L hL) := by
  apply Continuous.subtype_mk
  unfold momentValue
  exact (continuous_const.mul (Units.continuous_val.norm.pow 2)).div
    (continuous_const.add (Units.continuous_val.norm.pow 2))
    (fun _ => ne_of_gt (by positivity))

/-- The inverse radius is continuous on the open interval.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127; moment formula H_1 on p.127.
[relation] supporting coordinate law proved in Lean; source formula rescaled by 2*L
[status] proved; constructed or verified in Lean.
[scope] A concrete function or topological coordinate fact on complex units. The symplectic form, Hamiltonian identity and identification with the projective analytic complement are separate geometric tasks. L is the interval length, not the total symplectic area.
-/
theorem continuous_primalRadius (L : ℝ) : Continuous (primalRadius L) := by
  exact (continuous_subtype_val.div (continuous_const.sub continuous_subtype_val)
    (fun b => ne_of_gt (sub_pos.2 b.property.2))).sqrt

/-- The primal reconstruction map is continuous.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127; moment formula H_1 on p.127.
[relation] supporting coordinate law proved in Lean; source formula rescaled by 2*L
[status] proved; constructed or verified in Lean.
[scope] A concrete function or topological coordinate fact on complex units. The symplectic form, Hamiltonian identity and identification with the projective analytic complement are separate geometric tasks. L is the interval length, not the total symplectic area.
-/
theorem continuous_primalPoint (L : ℝ) :
    Continuous (fun p : MomentBase L × Circle => primalPoint L p.1 p.2) := by
  apply Units.continuous_iff.mpr
  have hc : Continuous (fun p : MomentBase L × Circle =>
      (primalRadius L p.1 : ℂ) * (p.2 : ℂ)) :=
    (Complex.continuous_ofReal.comp ((continuous_primalRadius L).comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)
  constructor
  · exact hc
  · change Continuous (fun p : MomentBase L × Circle =>
      ((primalRadius L p.1 : ℂ) * (p.2 : ℂ))⁻¹)
    exact hc.inv₀ (fun p => mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (primalRadius_pos L p.1))) p.2.coe_ne_zero)

/-- The actual homeomorphism C^* to (0,L) times the unit circle.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127; moment formula H_1 on p.127.
[relation] explicit coordinate specialization; source formula rescaled by 2*L
[status] definition; constructed or verified in Lean.
[scope] A concrete function or topological coordinate fact on complex units. The symplectic form, Hamiltonian identity and identification with the projective analytic complement are separate geometric tasks. L is the interval length, not the total symplectic area.
-/
def primalTrivialization (L : ℝ) (hL : 0 < L) : ℂˣ ≃ₜ MomentBase L × Circle where
  toFun x := (momentProjection L hL x, phase x)
  invFun p := primalPoint L p.1 p.2
  left_inv := primalPoint_moment_phase L hL
  right_inv p := Prod.ext (Subtype.ext (momentValue_primalPoint L p.1 p.2))
    (phase_primalPoint L p.1 p.2)
  continuous_toFun := (continuous_momentProjection L hL).prodMk continuous_phase
  continuous_invFun := continuous_primalPoint L

/-- The actual logarithmic inverse image of the open moment interval.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, p.17.
[relation] explicit coordinate specialization
[status] definition; constructed or verified in Lean.
[scope] The fixed-parameter mirror domain is Log^{-1}((0,L)), whose exponential annulus description is proved. The maps are actual topological maps; the geometric complex moduli space and special-Lagrangian conditions are not supplied here.
-/
abbrev MirrorAnnulus (L : ℝ) := {z : ℂˣ // logRadius z ∈ Set.Ioo (0 : ℝ) L}

/-- The actual logarithmic mirror projection to the same open moment interval.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, p.17.
[relation] explicit coordinate specialization
[status] definition; constructed or verified in Lean.
[scope] The fixed-parameter mirror domain is Log^{-1}((0,L)), whose exponential annulus description is proved. The maps are actual topological maps; the geometric complex moduli space and special-Lagrangian conditions are not supplied here.
-/
def mirrorProjection (L : ℝ) (z : MirrorAnnulus L) : MomentBase L :=
  ⟨logRadius z.val, z.property⟩

/-- The actual mirror point reconstructed from a moment value and unitary phase.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, p.17.
[relation] explicit coordinate specialization
[status] definition; constructed or verified in Lean.
[scope] The fixed-parameter mirror domain is Log^{-1}((0,L)), whose exponential annulus description is proved. The maps are actual topological maps; the geometric complex moduli space and special-Lagrangian conditions are not supplied here.
-/
def mirrorPoint (L : ℝ) (b : MomentBase L) (θ : Circle) : MirrorAnnulus L :=
  ⟨polarUnit b.val θ, (logRadius_polarUnit b.val θ).symm ▸ b.property⟩

/-- The base and phase coordinates of an actual mirror point.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, p.17.
[relation] explicit coordinate specialization
[status] definition; constructed or verified in Lean.
[scope] The fixed-parameter mirror domain is Log^{-1}((0,L)), whose exponential annulus description is proved. The maps are actual topological maps; the geometric complex moduli space and special-Lagrangian conditions are not supplied here.
-/
def mirrorCoordinates (L : ℝ) (z : MirrorAnnulus L) : MomentBase L × Circle :=
  (mirrorProjection L z, phase z.val)

/-- The mirror coordinates recover the specified base and phase.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, p.17.
[relation] supporting coordinate law proved in Lean
[status] proved; constructed or verified in Lean.
[scope] The fixed-parameter mirror domain is Log^{-1}((0,L)), whose exponential annulus description is proved. The maps are actual topological maps; the geometric complex moduli space and special-Lagrangian conditions are not supplied here.
-/
theorem mirrorCoordinates_point (L : ℝ) (p : MomentBase L × Circle) :
    mirrorCoordinates L (mirrorPoint L p.1 p.2) = p := by
  exact Prod.ext (Subtype.ext (logRadius_polarUnit p.1.val p.2)) (phase_polarUnit p.1.val p.2)

/-- Reconstruction from mirror coordinates returns the same mirror point.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, p.17.
[relation] supporting coordinate law proved in Lean
[status] proved; constructed or verified in Lean.
[scope] The fixed-parameter mirror domain is Log^{-1}((0,L)), whose exponential annulus description is proved. The maps are actual topological maps; the geometric complex moduli space and special-Lagrangian conditions are not supplied here.
-/
theorem mirrorPoint_coordinates (L : ℝ) (z : MirrorAnnulus L) :
    mirrorPoint L (mirrorCoordinates L z).1 (mirrorCoordinates L z).2 = z :=
  Subtype.ext (polarUnit_logRadius_phase z.val)

/-- The mirror base and phase coordinates are continuous.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, p.17.
[relation] supporting coordinate law proved in Lean
[status] proved; constructed or verified in Lean.
[scope] The fixed-parameter mirror domain is Log^{-1}((0,L)), whose exponential annulus description is proved. The maps are actual topological maps; the geometric complex moduli space and special-Lagrangian conditions are not supplied here.
-/
theorem continuous_mirrorCoordinates (L : ℝ) : Continuous (mirrorCoordinates L) := by
  exact ((continuous_logRadius.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_phase.comp continuous_subtype_val)

/-- The inverse mirror coordinate map is continuous.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, p.17.
[relation] supporting coordinate law proved in Lean
[status] proved; constructed or verified in Lean.
[scope] The fixed-parameter mirror domain is Log^{-1}((0,L)), whose exponential annulus description is proved. The maps are actual topological maps; the geometric complex moduli space and special-Lagrangian conditions are not supplied here.
-/
theorem continuous_mirrorPoint (L : ℝ) :
    Continuous (fun p : MomentBase L × Circle => mirrorPoint L p.1 p.2) := by
  apply Continuous.subtype_mk
  change Continuous ((fun p : ℝ × Circle => polarUnit p.1 p.2) ∘
    fun p : MomentBase L × Circle => (p.1.val, p.2))
  exact continuous_polarUnit.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- The actual global homeomorphism of the mirror domain with interval times unit circle.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, p.17.
[relation] explicit coordinate specialization
[status] definition; constructed or verified in Lean.
[scope] The fixed-parameter mirror domain is Log^{-1}((0,L)), whose exponential annulus description is proved. The maps are actual topological maps; the geometric complex moduli space and special-Lagrangian conditions are not supplied here.
-/
def mirrorTrivialization (L : ℝ) : MirrorAnnulus L ≃ₜ MomentBase L × Circle where
  toFun := mirrorCoordinates L
  invFun p := mirrorPoint L p.1 p.2
  left_inv := mirrorPoint_coordinates L
  right_inv := mirrorCoordinates_point L
  continuous_toFun := continuous_mirrorCoordinates L
  continuous_invFun := continuous_mirrorPoint L

/-- The logarithmic domain is exactly the annulus with the displayed exponential inner radius.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, p.17.
[relation] supporting coordinate law proved in Lean
[status] proved; constructed or verified in Lean.
[scope] The fixed-parameter mirror domain is Log^{-1}((0,L)), whose exponential annulus description is proved. The maps are actual topological maps; the geometric complex moduli space and special-Lagrangian conditions are not supplied here.
-/
theorem mirrorAnnulus_mem_iff (L : ℝ) (z : ℂˣ) :
    logRadius z ∈ Set.Ioo (0 : ℝ) L ↔
      Real.exp (-(2 * Real.pi) * L) < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < 1 := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hz : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr (Units.ne_zero z)
  have hlow : logRadius z < L ↔ Real.exp (-(2 * Real.pi) * L) < ‖(z : ℂ)‖ := by
    rw [logRadius, div_lt_iff₀ hp, ← Real.lt_log_iff_exp_lt hz]
    constructor <;> intro h <;> nlinarith
  have hhigh : 0 < logRadius z ↔ ‖(z : ℂ)‖ < 1 := by
    rw [logRadius, lt_div_iff₀ hp]
    have hlog : Real.log ‖(z : ℂ)‖ < 0 ↔ ‖(z : ℂ)‖ < 1 := by
      simpa only [Real.log_one] using (Real.log_lt_log_iff hz zero_lt_one)
    constructor
    · intro h
      exact hlog.mp (by nlinarith)
    · intro h
      have hh := hlog.mpr h
      nlinarith
  exact and_comm.trans (and_congr hlow hhigh)

/-- The actual Mathlib bundle trivialization of the primal moment projection.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127; moment formula H_1 on p.127.
[relation] explicit coordinate specialization; source formula rescaled by 2*L
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Trivialization.lean, Bundle.Trivialization and Trivialization.preimageSingletonHomeomorph.
[relation] existing topology API
[status] definition; constructed or verified in Lean.
[scope] A concrete function or topological coordinate fact on complex units. The symplectic form, Hamiltonian identity and identification with the projective analytic complement are separate geometric tasks. L is the interval length, not the total symplectic area.
-/
def primalBundleTrivialization (L : ℝ) (hL : 0 < L) :
    Bundle.Trivialization Circle (momentProjection L hL) where
  toFun x := (momentProjection L hL x, phase x)
  invFun p := primalPoint L p.1 p.2
  source := Set.univ
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' _ _ := Set.mem_univ _
  left_inv' x _ := primalPoint_moment_phase L hL x
  right_inv' p _ := Prod.ext (Subtype.ext (momentValue_primalPoint L p.1 p.2))
    (phase_primalPoint L p.1 p.2)
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := ((continuous_momentProjection L hL).prodMk continuous_phase).continuousOn
  continuousOn_invFun := (continuous_primalPoint L).continuousOn
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := by ext p; simp
  proj_toFun _ _ := rfl

/-- The actual Mathlib bundle trivialization of the logarithmic mirror projection.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, p.17.
[relation] explicit coordinate specialization
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Trivialization.lean, Bundle.Trivialization and Trivialization.preimageSingletonHomeomorph.
[relation] existing topology API
[status] definition; constructed or verified in Lean.
[scope] The fixed-parameter mirror domain is Log^{-1}((0,L)), whose exponential annulus description is proved. The maps are actual topological maps; the geometric complex moduli space and special-Lagrangian conditions are not supplied here.
-/
def mirrorBundleTrivialization (L : ℝ) :
    Bundle.Trivialization Circle (mirrorProjection L) where
  toFun := mirrorCoordinates L
  invFun p := mirrorPoint L p.1 p.2
  source := Set.univ
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' _ _ := Set.mem_univ _
  left_inv' z _ := mirrorPoint_coordinates L z
  right_inv' p _ := mirrorCoordinates_point L p
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := (continuous_mirrorCoordinates L).continuousOn
  continuousOn_invFun := (continuous_mirrorPoint L).continuousOn
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := by ext p; simp
  proj_toFun _ _ := rfl

/-- Each actual primal fiber is homeomorphic to the unit circle.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127; moment formula H_1 on p.127.
[relation] explicit coordinate specialization; source formula rescaled by 2*L
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Trivialization.lean, Bundle.Trivialization and Trivialization.preimageSingletonHomeomorph.
[relation] existing topology API
[status] definition; constructed or verified in Lean.
[scope] A concrete function or topological coordinate fact on complex units. The symplectic form, Hamiltonian identity and identification with the projective analytic complement are separate geometric tasks. L is the interval length, not the total symplectic area.
-/
def primalFiberHomeomorph (L : ℝ) (hL : 0 < L) (b : MomentBase L) :
    (momentProjection L hL ⁻¹' {b}) ≃ₜ Circle :=
  (primalBundleTrivialization L hL).preimageSingletonHomeomorph (by trivial)

/-- Each actual mirror fiber is homeomorphic to the unit circle.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, p.17.
[relation] explicit coordinate specialization
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Trivialization.lean, Bundle.Trivialization and Trivialization.preimageSingletonHomeomorph.
[relation] existing topology API
[status] definition; constructed or verified in Lean.
[scope] The fixed-parameter mirror domain is Log^{-1}((0,L)), whose exponential annulus description is proved. The maps are actual topological maps; the geometric complex moduli space and special-Lagrangian conditions are not supplied here.
-/
def mirrorFiberHomeomorph (L : ℝ) (b : MomentBase L) :
    (mirrorProjection L ⁻¹' {b}) ≃ₜ Circle :=
  (mirrorBundleTrivialization L).preimageSingletonHomeomorph (by trivial)

/-- The positive exponential parameter q=exp(-2*pi*L).

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted domain, p.17.
[relation] rank-one specialization and elementary analytic consequence
[status] definition; constructed or verified in Lean.
[scope] The actual finite Laurent expression for normals +1,-1 and offsets 0,L. Analytic targets use standard complex differentiation; no enumerative count or mirror-equivalence theorem is assumed. The total function on C uses total division, but all geometric differentiation assertions exclude zero.
-/
def mirrorParameter (L : ℝ) : ℝ := Real.exp (-(2 * Real.pi) * L)

/-- The specified Laurent function z+q/z on the whole complex torus.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted domain, p.17.
[relation] rank-one specialization and elementary analytic consequence
[status] definition; constructed or verified in Lean.
[scope] The actual finite Laurent expression for normals +1,-1 and offsets 0,L. Analytic targets use standard complex differentiation; no enumerative count or mirror-equivalence theorem is assumed. The total function on C uses total division, but all geometric differentiation assertions exclude zero.
-/
def algebraicSuperpotential (L : ℝ) (z : ℂˣ) : ℂ :=
  (z : ℂ) + (mirrorParameter L : ℂ) / (z : ℂ)

/-- The restriction of the same Laurent function to the fixed-parameter mirror annulus.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted domain, p.17.
[relation] rank-one specialization and elementary analytic consequence
[status] definition; constructed or verified in Lean.
[scope] The actual finite Laurent expression for normals +1,-1 and offsets 0,L. Analytic targets use standard complex differentiation; no enumerative count or mirror-equivalence theorem is assumed. The total function on C uses total division, but all geometric differentiation assertions exclude zero.
-/
def annulusSuperpotential (L : ℝ) (z : MirrorAnnulus L) : ℂ :=
  algebraicSuperpotential L z.val

/-- A primal fiber is exactly the circle of radius sqrt(b/(L-b)).

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127; moment formula H_1 on p.127.
[relation] explicit coordinate specialization; source formula rescaled by 2*L
[status] statement; target proposition defined, no proof supplied.
[scope] A concrete function or topological coordinate fact on complex units. The symplectic form, Hamiltonian identity and identification with the projective analytic complement are separate geometric tasks. L is the interval length, not the total symplectic area.
-/
def primalFiberEquationStatement (L : ℝ) (hL : 0 < L) (b : MomentBase L) : Prop :=
  ∀ x : ℂˣ, momentProjection L hL x = b ↔ ‖(x : ℂ)‖ = primalRadius L b

/-- A mirror fiber is exactly the circle of radius exp(-2*pi*b).

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, p.17.
[relation] explicit coordinate specialization
[status] statement; target proposition defined, no proof supplied.
[scope] The fixed-parameter mirror domain is Log^{-1}((0,L)), whose exponential annulus description is proved. The maps are actual topological maps; the geometric complex moduli space and special-Lagrangian conditions are not supplied here.
-/
def mirrorFiberEquationStatement (L : ℝ) (b : MomentBase L) : Prop :=
  ∀ z : MirrorAnnulus L, mirrorProjection L z = b ↔
    ‖(z.val : ℂ)‖ = Real.exp (-(2 * Real.pi) * b.val)

/-- The displayed logarithmic-rational critical equation is equivalent to z^2=q on C^*.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted domain, p.17.
[relation] rank-one specialization and elementary analytic consequence
[status] statement; target proposition defined, no proof supplied.
[scope] This target is the explicit algebraic equation 1-q/z^2=0 iff z^2=q. Its interpretation as the critical-point equation uses the separately stated HasDerivAt derivative formula.
-/
def criticalEquationStatement (L : ℝ) : Prop :=
  ∀ z : ℂˣ, (1 : ℂ) - (mirrorParameter L : ℂ) / (z : ℂ) ^ 2 = 0 ↔
    (z : ℂ) ^ 2 = (mirrorParameter L : ℂ)

/-- The solutions of z^2=q lie in the mirror annulus over the midpoint L/2.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted domain, p.17.
[relation] rank-one specialization and elementary analytic consequence
[status] statement; target proposition defined, no proof supplied.
[scope] The actual finite Laurent expression for normals +1,-1 and offsets 0,L. Analytic targets use standard complex differentiation; no enumerative count or mirror-equivalence theorem is assumed. The total function on C uses total division, but all geometric differentiation assertions exclude zero.
-/
def criticalPointsInAnnulusStatement (L : ℝ) (_hL : 0 < L) : Prop :=
  ∀ z : ℂˣ, (z : ℂ) ^ 2 = (mirrorParameter L : ℂ) →
    logRadius z = L / 2 ∧ logRadius z ∈ Set.Ioo (0 : ℝ) L

/-- The unit circle is actually homeomorphic to the unitary character space of the rank-one coordinate lattice.

[source] Auroux2007
[locator] Section 2.2, unitary holonomy, pp.4-5; Remark 2.10 and following discussion, p.6.
[relation] rank-one coordinate specialization
[source] Mathlib401d
[locator] Mathlib/Topology/Homeomorph/Lemmas.lean, Homeomorph.piUnique.
[relation] existing finite-coordinate homeomorphism API
[status] definition; constructed or verified in Lean.
[scope] Uses the actual fixed lattice Z^1 and the basis-induced character topology. It does not assert the unformalized identification with singular homology or gauge-equivalence classes of flat connections.
-/
def circleCharacterHomeomorph : Circle ≃ₜ UnitaryCharacter 1 :=
  (Homeomorph.piUnique (fun _ : Fin 1 => Circle)).symm.trans (holonomyHomeomorph 1)

/-- Each actual mirror fiber is identified with the rank-one unitary lattice-character space.

[source] Auroux2007
[locator] Section 2.2, unitary holonomy, pp.4-5; Remark 2.10 and following discussion, p.6.
[relation] rank-one coordinate specialization
[status] definition; constructed or verified in Lean.
[scope] Uses the actual fixed lattice Z^1 and the basis-induced character topology. It does not assert the unformalized identification with singular homology or gauge-equivalence classes of flat connections.
-/
def mirrorFiberCharacterHomeomorph (L : ℝ) (b : MomentBase L) :
    (mirrorProjection L ⁻¹' {b}) ≃ₜ UnitaryCharacter 1 :=
  (mirrorFiberHomeomorph L b).trans circleCharacterHomeomorph

/-- The total complex function used for the analytic derivative interface, restricted to nonzero points in geometric assertions.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted domain, p.17.
[relation] rank-one specialization and elementary analytic consequence
[status] definition; constructed or verified in Lean.
[scope] The actual finite Laurent expression for normals +1,-1 and offsets 0,L. Analytic targets use standard complex differentiation; no enumerative count or mirror-equivalence theorem is assumed. The total function on C uses total division, but all geometric differentiation assertions exclude zero.
-/
def laurentFunction (L : ℝ) (z : ℂ) : ℂ := z + (mirrorParameter L : ℂ) / z

/-- The actual HasDerivAt derivative of the Laurent expression is 1-q/z^2 at each nonzero point.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted domain, p.17.
[relation] rank-one specialization and elementary analytic consequence
[status] statement; target proposition defined, no proof supplied.
[scope] The actual finite Laurent expression for normals +1,-1 and offsets 0,L. Analytic targets use standard complex differentiation; no enumerative count or mirror-equivalence theorem is assumed. The total function on C uses total division, but all geometric differentiation assertions exclude zero.
-/
def derivativeFormulaStatement (L : ℝ) : Prop :=
  ∀ z : ℂ, z ≠ 0 →
    HasDerivAt (laurentFunction L) (1 - (mirrorParameter L : ℂ) / z ^ 2) z

/-- The Laurent expression is complex differentiable on the nonzero complex locus.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted domain, p.17.
[relation] rank-one specialization and elementary analytic consequence
[status] statement; target proposition defined, no proof supplied.
[scope] The actual finite Laurent expression for normals +1,-1 and offsets 0,L. Analytic targets use standard complex differentiation; no enumerative count or mirror-equivalence theorem is assumed. The total function on C uses total division, but all geometric differentiation assertions exclude zero.
-/
def holomorphicOnTorusStatement (L : ℝ) : Prop :=
  DifferentiableOn ℂ (laurentFunction L) {z : ℂ | z ≠ 0}

/-- On a mirror fiber the two Laurent contributions have the two complementary exponential area weights.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted domain, p.17.
[relation] rank-one specialization and elementary analytic consequence
[status] statement; target proposition defined, no proof supplied.
[scope] The two coefficients are exp(-2*pi*b) and exp(-2*pi*(L-b)). This is an identity of the constructed functions; interpreting the exponents as holomorphic-disc areas requires geometric input.
-/
def potentialOnFiberStatement (L : ℝ) (b : MomentBase L) : Prop :=
  ∀ θ : Circle, annulusSuperpotential L (mirrorPoint L b θ) =
    (Real.exp (-(2 * Real.pi) * b.val) : ℂ) * (θ : ℂ) +
    (Real.exp (-(2 * Real.pi) * (L - b.val)) : ℂ) * ((θ : ℂ)⁻¹)

/-- The Laurent expression is invariant under the involution z to q/z.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted domain, p.17.
[relation] rank-one specialization and elementary analytic consequence
[status] statement; target proposition defined, no proof supplied.
[scope] The actual finite Laurent expression for normals +1,-1 and offsets 0,L. Analytic targets use standard complex differentiation; no enumerative count or mirror-equivalence theorem is assumed. The total function on C uses total division, but all geometric differentiation assertions exclude zero.
-/
def potentialSymmetryStatement (L : ℝ) : Prop :=
  ∀ z : ℂˣ, laurentFunction L ((mirrorParameter L : ℂ) / (z : ℂ)) =
    algebraicSuperpotential L z

end Toric.ProjectiveLineFibrationStatements
