module
public import Toric.FanoMirrorStatements
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Explicit regular torus-bundle coordinates for the SYZ construction

The actual maps below use Auroux's normalization
  Log(z)_j = -log |z_j|/(2*pi),  z_j = exp(-2*pi*b_j)*theta_j.
For any prescribed subset B of R^n, the mirror domain is Log^{-1}(B),
and the two specified projections are B x (S^1)^n -> B and
Log^{-1}(B) -> B. Their global topological trivializations and fiber
homeomorphisms are constructed and checked. The mirror fiber is further
identified with Hom(Z^n,U(1)) by the explicit basis-character homeomorphism.

This is the fixed-coordinate regular-bundle model. It does not identify the
first total space with a chosen Fano scheme or its analytic complement, does
not construct its moment map or a symplectic form, and does not assert a
special-Lagrangian condition. The source's biholomorphic moduli-space theorem
requires its geometric complex structure; this file proves the stated
coordinate homeomorphisms. Monodromy, singular fibers and disc counts are
separate tasks. The restricted Laurent function is actual, but its equality
to a disc-counting potential is not assumed.

Primary source: Auroux, arXiv:0706.3207v2, Section 2.2 pp.4-6,
Proposition 4.2 and equation (4.1), pp.14-15, Proposition 4.3 and equation
(4.2), p.15, and Section 4.2, p.17. B can be any subset in the topological
construction; interpreting it as a moment-polytope interior adds geometry.
-/

@[expose] public noncomputable section
open Complex Topology
namespace Toric.SemiFlatTorusStatements

/-- The scaled logarithmic modulus of a nonzero complex coordinate.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
def logRadius (z : ℂˣ) : ℝ := -Real.log ‖(z : ℂ)‖ / (2 * Real.pi)

/-- The actual unit-circle phase obtained by dividing a nonzero complex number by its norm.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
def phase (z : ℂˣ) : Circle :=
  ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr (Units.ne_zero z)))⟩

/-- The nonzero complex coordinate exp(-2*pi*b)*theta, constructed as an actual unit.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
def polarUnit (b : ℝ) (θ : Circle) : ℂˣ :=
  Units.mk0 (((Real.exp (-(2 * Real.pi) * b) : ℝ) : ℂ) * (θ : ℂ))
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) θ.coe_ne_zero)

/-- The norm of the constructed coordinate is the prescribed exponential radius.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] supporting construction law
[status] proved; supporting law checked in Lean.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
theorem norm_polarUnit (b : ℝ) (θ : Circle) :
    ‖(polarUnit b θ : ℂ)‖ = Real.exp (-(2 * Real.pi) * b) := by
  change ‖(Real.exp (-(2 * Real.pi) * b) : ℂ) * (θ : ℂ)‖ = _
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-- The logarithmic projection recovers the specified real coordinate.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] supporting construction law
[status] proved; supporting law checked in Lean.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
theorem logRadius_polarUnit (b : ℝ) (θ : Circle) : logRadius (polarUnit b θ) = b := by
  rw [logRadius, norm_polarUnit, Real.log_exp]
  have h : (2 * Real.pi) ≠ 0 := by positivity
  field_simp

/-- The phase projection recovers the specified unit-circle coordinate.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] supporting construction law
[status] proved; supporting law checked in Lean.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
theorem phase_polarUnit (b : ℝ) (θ : Circle) : phase (polarUnit b θ) = θ := by
  apply Circle.ext
  change ((Real.exp (-(2 * Real.pi) * b) : ℂ) * (θ : ℂ)) /
    (‖(polarUnit b θ : ℂ)‖ : ℂ) = (θ : ℂ)
  rw [norm_polarUnit]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))

/-- Logarithmic modulus and phase reconstruct every nonzero complex number.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] supporting construction law
[status] proved; supporting law checked in Lean.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
theorem polarUnit_logRadius_phase (z : ℂˣ) : polarUnit (logRadius z) (phase z) = z := by
  apply Units.ext
  have hscale : -(2 * Real.pi) * logRadius z = Real.log ‖(z : ℂ)‖ := by
    unfold logRadius
    field_simp
  change (Real.exp (-(2 * Real.pi) * logRadius z) : ℂ) *
    ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) = (z : ℂ)
  rw [hscale, Real.exp_log (norm_pos_iff.mpr (Units.ne_zero z))]
  field_simp

/-- Continuity of the scaled logarithmic modulus on complex units.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] supporting construction law
[source] Mathlib401d
[locator] Mathlib/Topology/Defs/Induced.lean, TopologicalSpace.induced; Mathlib/Topology/Order.lean, continuous_induced_rng; Mathlib/Topology/Constructions.lean, Continuous.subtype_mk; Mathlib/Analysis/SpecialFunctions/Log/Basic.lean, Continuous.log.
[relation] existing continuity and topology API
[status] proved; supporting law checked in Lean.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
theorem continuous_logRadius : Continuous logRadius := by
  unfold logRadius
  exact ((Units.continuous_val.norm.log (fun z => norm_ne_zero_iff.mpr (Units.ne_zero z))).neg).div_const _

/-- Continuity of phase as a unit-circle-valued function.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] supporting construction law
[source] Mathlib401d
[locator] Mathlib/Topology/Defs/Induced.lean, TopologicalSpace.induced; Mathlib/Topology/Order.lean, continuous_induced_rng; Mathlib/Topology/Constructions.lean, Continuous.subtype_mk; Mathlib/Analysis/SpecialFunctions/Log/Basic.lean, Continuous.log.
[relation] existing continuity and topology API
[status] proved; supporting law checked in Lean.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
theorem continuous_phase : Continuous phase := by
  apply Continuous.subtype_mk
  exact Units.continuous_val.div (Complex.continuous_ofReal.comp Units.continuous_val.norm)
    (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (Units.ne_zero z)))

/-- Continuity of the inverse polar coordinate map.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] supporting construction law
[source] Mathlib401d
[locator] Mathlib/Topology/Defs/Induced.lean, TopologicalSpace.induced; Mathlib/Topology/Order.lean, continuous_induced_rng; Mathlib/Topology/Constructions.lean, Continuous.subtype_mk; Mathlib/Analysis/SpecialFunctions/Log/Basic.lean, Continuous.log.
[relation] existing continuity and topology API
[status] proved; supporting law checked in Lean.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
theorem continuous_polarUnit : Continuous (fun p : ℝ × Circle => polarUnit p.1 p.2) := by
  apply Units.continuous_iff.mpr
  have hc : Continuous (fun p : ℝ × Circle =>
      (Real.exp (-(2 * Real.pi) * p.1) : ℂ) * (p.2 : ℂ)) := by fun_prop
  constructor
  · exact hc
  · change Continuous (fun p : ℝ × Circle =>
      ((Real.exp (-(2 * Real.pi) * p.1) : ℂ) * (p.2 : ℂ))⁻¹)
    exact hc.inv₀ (fun p => mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) p.2.coe_ne_zero)

/-- The actual homeomorphism between complex units and a real coordinate times the unit circle.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
def polarHomeomorph : ℂˣ ≃ₜ ℝ × Circle where
  toFun z := (logRadius z, phase z)
  invFun p := polarUnit p.1 p.2
  left_inv := polarUnit_logRadius_phase
  right_inv p := Prod.ext (logRadius_polarUnit p.1 p.2) (phase_polarUnit p.1 p.2)
  continuous_toFun := continuous_logRadius.prodMk continuous_phase
  continuous_invFun := continuous_polarUnit


open Toric
variable {n : ℕ}
/-- The coordinate compact torus with its existing product topology.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
abbrev AngularTorus (n : ℕ) := Fin n → Circle
/-- The coordinate complex torus as a product of actual complex-unit groups.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] A topological space of complex points; no comparison with the underlying topological space of an affine Scheme is asserted.
-/
abbrev ComplexTorus (n : ℕ) := Fin n → ℂˣ

/-- The componentwise scaled logarithmic projection.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
def logVector (z : ComplexTorus n) : RealSpace n := fun i => logRadius (z i)
/-- The componentwise unit-circle phase projection.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
def phaseVector (z : ComplexTorus n) : AngularTorus n := fun i => phase (z i)
/-- The componentwise exponential-radius and phase reconstruction.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
def polarVector (b : RealSpace n) (θ : AngularTorus n) : ComplexTorus n :=
  fun i => polarUnit (b i) (θ i)

/-- The real vector is recovered by the logarithmic projection.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] supporting construction law
[status] proved; supporting law checked in Lean.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
theorem logVector_polarVector (b : RealSpace n) (θ : AngularTorus n) :
    logVector (polarVector b θ) = b := funext fun i => logRadius_polarUnit (b i) (θ i)
/-- The angular vector is recovered by the phase projection.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] supporting construction law
[status] proved; supporting law checked in Lean.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
theorem phaseVector_polarVector (b : RealSpace n) (θ : AngularTorus n) :
    phaseVector (polarVector b θ) = θ := funext fun i => phase_polarUnit (b i) (θ i)
/-- Every complex-torus point is reconstructed from its real and angular vectors.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] supporting construction law
[status] proved; supporting law checked in Lean.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
theorem polarVector_logVector_phaseVector (z : ComplexTorus n) :
    polarVector (logVector z) (phaseVector z) = z :=
  funext fun i => polarUnit_logRadius_phase (z i)

/-- Continuity of the actual vector-valued logarithmic map.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] supporting construction law
[source] Mathlib401d
[locator] Mathlib/Topology/Defs/Induced.lean, TopologicalSpace.induced; Mathlib/Topology/Order.lean, continuous_induced_rng; Mathlib/Topology/Constructions.lean, Continuous.subtype_mk; Mathlib/Analysis/SpecialFunctions/Log/Basic.lean, Continuous.log.
[relation] existing continuity and topology API
[status] proved; supporting law checked in Lean.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
theorem continuous_logVector : Continuous (logVector (n := n)) :=
  continuous_pi fun i => continuous_logRadius.comp (continuous_apply i)
/-- Continuity of the actual angular projection.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] supporting construction law
[source] Mathlib401d
[locator] Mathlib/Topology/Defs/Induced.lean, TopologicalSpace.induced; Mathlib/Topology/Order.lean, continuous_induced_rng; Mathlib/Topology/Constructions.lean, Continuous.subtype_mk; Mathlib/Analysis/SpecialFunctions/Log/Basic.lean, Continuous.log.
[relation] existing continuity and topology API
[status] proved; supporting law checked in Lean.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
theorem continuous_phaseVector : Continuous (phaseVector (n := n)) :=
  continuous_pi fun i => continuous_phase.comp (continuous_apply i)
/-- Continuity of the vector-valued exponential reconstruction.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] supporting construction law
[source] Mathlib401d
[locator] Mathlib/Topology/Defs/Induced.lean, TopologicalSpace.induced; Mathlib/Topology/Order.lean, continuous_induced_rng; Mathlib/Topology/Constructions.lean, Continuous.subtype_mk; Mathlib/Analysis/SpecialFunctions/Log/Basic.lean, Continuous.log.
[relation] existing continuity and topology API
[status] proved; supporting law checked in Lean.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
theorem continuous_polarVector :
    Continuous (fun p : RealSpace n × AngularTorus n => polarVector p.1 p.2) := by
  apply continuous_pi
  intro i
  change Continuous ((fun q : ℝ × Circle => polarUnit q.1 q.2) ∘
    fun p : RealSpace n × AngularTorus n => (p.1 i, p.2 i))
  have hb : Continuous (fun p : RealSpace n × AngularTorus n => p.1 i) :=
    (continuous_apply i).comp continuous_fst
  have ht : Continuous (fun p : RealSpace n × AngularTorus n => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  exact continuous_polarUnit.comp (hb.prodMk ht)

/-- The actual n-dimensional polar-coordinate homeomorphism.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
def torusPolarHomeomorph (n : ℕ) : ComplexTorus n ≃ₜ RealSpace n × AngularTorus n where
  toFun z := (logVector z, phaseVector z)
  invFun p := polarVector p.1 p.2
  left_inv := polarVector_logVector_phaseVector
  right_inv p := Prod.ext (logVector_polarVector p.1 p.2) (phaseVector_polarVector p.1 p.2)
  continuous_toFun := continuous_logVector.prodMk continuous_phaseVector
  continuous_invFun := continuous_polarVector

/-- The actual inverse image of the prescribed base under the logarithmic map.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] Uses Log^{-1}(B), not the entire complex torus unless B is all of R^n. No boundedness or openness of B is needed to define the subset.
-/
abbrev MirrorDomain (B : Set (RealSpace n)) := {z : ComplexTorus n // logVector z ∈ B}
/-- The explicitly trivial regular torus bundle over a prescribed base.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] This is the coordinate model B times the compact torus. It is not an asserted identification with the complement of a divisor in a Fano manifold.
-/
abbrev PrimalBundle (B : Set (RealSpace n)) := B × AngularTorus n

/-- The actual map from the restricted complex domain to its base.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
def mirrorProjection (B : Set (RealSpace n)) (z : MirrorDomain B) : B :=
  ⟨logVector z.val, z.property⟩
/-- The projection of the explicit primal product bundle.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
def primalProjection (B : Set (RealSpace n)) : PrimalBundle B → B := Prod.fst

/-- Base and angular coordinates of an actual point in the mirror domain.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
def mirrorCoordinates (B : Set (RealSpace n)) (z : MirrorDomain B) : B × AngularTorus n :=
  (mirrorProjection B z, phaseVector z.val)

/-- The actual mirror point with a given base point and angular coordinates.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
def mirrorPoint (B : Set (RealSpace n)) (b : B) (θ : AngularTorus n) : MirrorDomain B :=
  ⟨polarVector b.val θ, (logVector_polarVector b.val θ).symm ▸ b.property⟩

/-- The prescribed base and angular coordinates are recovered after reconstruction.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] supporting construction law
[status] proved; supporting law checked in Lean.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
theorem mirrorCoordinates_point (B : Set (RealSpace n)) (p : B × AngularTorus n) :
    mirrorCoordinates B (mirrorPoint B p.1 p.2) = p := by
  apply Prod.ext
  · exact Subtype.ext (logVector_polarVector p.1.val p.2)
  · exact phaseVector_polarVector p.1.val p.2

/-- Reconstruction from mirror coordinates returns the same mirror point.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] supporting construction law
[status] proved; supporting law checked in Lean.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
theorem mirrorPoint_coordinates (B : Set (RealSpace n)) (z : MirrorDomain B) :
    mirrorPoint B (mirrorCoordinates B z).1 (mirrorCoordinates B z).2 = z :=
  Subtype.ext (polarVector_logVector_phaseVector z.val)

/-- Continuity of the restricted coordinate map.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] supporting construction law
[source] Mathlib401d
[locator] Mathlib/Topology/Defs/Induced.lean, TopologicalSpace.induced; Mathlib/Topology/Order.lean, continuous_induced_rng; Mathlib/Topology/Constructions.lean, Continuous.subtype_mk; Mathlib/Analysis/SpecialFunctions/Log/Basic.lean, Continuous.log.
[relation] existing continuity and topology API
[status] proved; supporting law checked in Lean.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
theorem continuous_mirrorCoordinates (B : Set (RealSpace n)) : Continuous (mirrorCoordinates B) := by
  have hb : Continuous (mirrorProjection B) :=
    (continuous_logVector.comp continuous_subtype_val).subtype_mk _
  exact hb.prodMk (continuous_phaseVector.comp continuous_subtype_val)

/-- Continuity of the restricted inverse coordinate map.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] supporting construction law
[source] Mathlib401d
[locator] Mathlib/Topology/Defs/Induced.lean, TopologicalSpace.induced; Mathlib/Topology/Order.lean, continuous_induced_rng; Mathlib/Topology/Constructions.lean, Continuous.subtype_mk; Mathlib/Analysis/SpecialFunctions/Log/Basic.lean, Continuous.log.
[relation] existing continuity and topology API
[status] proved; supporting law checked in Lean.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
theorem continuous_mirrorPoint (B : Set (RealSpace n)) :
    Continuous (fun p : B × AngularTorus n => mirrorPoint B p.1 p.2) := by
  apply Continuous.subtype_mk
  change Continuous ((fun p : RealSpace n × AngularTorus n => polarVector p.1 p.2) ∘
    fun p : B × AngularTorus n => (p.1.val, p.2))
  exact continuous_polarVector.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- The actual global homeomorphism of the mirror domain with base times compact torus.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
def mirrorTrivialization (B : Set (RealSpace n)) : MirrorDomain B ≃ₜ B × AngularTorus n where
  toFun := mirrorCoordinates B
  invFun p := mirrorPoint B p.1 p.2
  left_inv := mirrorPoint_coordinates B
  right_inv := mirrorCoordinates_point B
  continuous_toFun := continuous_mirrorCoordinates B
  continuous_invFun := continuous_mirrorPoint B

/-- The actual group of homomorphisms from the coordinate integral lattice to the unit circle.

[source] Auroux2007
[locator] Section 2.2, unitary holonomy Hom(H_1(L),U(1)), pp.4-5; Remark 2.10 and following dual-fibration discussion, p.6.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] The lattice is the explicit Z^n. Its identification with actual H_1 of a geometric torus fiber and the classification of flat connections are not formalized here.
-/
abbrev UnitaryCharacter (n : ℕ) := Multiplicative (Lattice n) →* Circle

/-- The character determined by its unitary values on the fixed coordinate basis.

[source] Auroux2007
[locator] Section 2.2, unitary holonomy Hom(H_1(L),U(1)), pp.4-5; Remark 2.10 and following dual-fibration discussion, p.6.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] Uses the chosen coordinate lattice and its fixed basis. The statement is about actual lattice homomorphisms, not an unconstructed moduli space of connections.
-/
def coordinateHolonomy (θ : AngularTorus n) : UnitaryCharacter n where
  toFun m := ∏ i, θ i ^ (m.toAdd i)
  map_one' := by simp
  map_mul' x y := by simp [zpow_add, Finset.prod_mul_distrib]

/-- The basis values of an actual unitary lattice character.

[source] Auroux2007
[locator] Section 2.2, unitary holonomy Hom(H_1(L),U(1)), pp.4-5; Remark 2.10 and following dual-fibration discussion, p.6.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] Uses the chosen coordinate lattice and its fixed basis. The statement is about actual lattice homomorphisms, not an unconstructed moduli space of connections.
-/
def holonomyCoordinates (φ : UnitaryCharacter n) : AngularTorus n :=
  fun i => φ (Multiplicative.ofAdd (Pi.single i 1))

/-- A specified tuple of basis holonomies is recovered from its character.

[source] Auroux2007
[locator] Section 2.2, unitary holonomy Hom(H_1(L),U(1)), pp.4-5; Remark 2.10 and following dual-fibration discussion, p.6.
[relation] supporting construction law
[status] proved; supporting law checked in Lean.
[scope] Uses the chosen coordinate lattice and its fixed basis. The statement is about actual lattice homomorphisms, not an unconstructed moduli space of connections.
-/
theorem holonomyCoordinates_coordinateHolonomy (θ : AngularTorus n) :
    holonomyCoordinates (coordinateHolonomy θ) = θ := by
  funext i
  simp [holonomyCoordinates, coordinateHolonomy, Pi.single_apply]

/-- Every character is reconstructed from its basis holonomies.

[source] Auroux2007
[locator] Section 2.2, unitary holonomy Hom(H_1(L),U(1)), pp.4-5; Remark 2.10 and following dual-fibration discussion, p.6.
[relation] supporting construction law
[status] proved; supporting law checked in Lean.
[scope] Uses the chosen coordinate lattice and its fixed basis. The statement is about actual lattice homomorphisms, not an unconstructed moduli space of connections.
-/
theorem coordinateHolonomy_holonomyCoordinates (φ : UnitaryCharacter n) :
    coordinateHolonomy (holonomyCoordinates φ) = φ := by
  apply MonoidHom.ext
  intro m
  change (∏ i, φ (Multiplicative.ofAdd (Pi.single i 1)) ^ m.toAdd i) = φ m
  simp_rw [← map_zpow]
  rw [← map_prod]
  congr 1
  change (∑ i, m.toAdd i • (Pi.single i (1 : ℤ))) = m.toAdd
  funext j
  simp [Pi.single_apply]

/-- The actual equivalence between unitary basis values and unitary lattice characters.

[source] Auroux2007
[locator] Section 2.2, unitary holonomy Hom(H_1(L),U(1)), pp.4-5; Remark 2.10 and following dual-fibration discussion, p.6.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] Uses the chosen coordinate lattice and its fixed basis. The statement is about actual lattice homomorphisms, not an unconstructed moduli space of connections.
-/
def holonomyEquiv (n : ℕ) : AngularTorus n ≃ UnitaryCharacter n where
  toFun := coordinateHolonomy
  invFun := holonomyCoordinates
  left_inv := holonomyCoordinates_coordinateHolonomy
  right_inv := coordinateHolonomy_holonomyCoordinates

/-- The topology on lattice characters induced by their values on the fixed finite basis.

[source] Auroux2007
[locator] Section 2.2, unitary holonomy Hom(H_1(L),U(1)), pp.4-5; Remark 2.10 and following dual-fibration discussion, p.6.
[relation] coordinate implementation
[source] Mathlib401d
[locator] Mathlib/Topology/Defs/Induced.lean, TopologicalSpace.induced; Mathlib/Topology/Order.lean, continuous_induced_rng; Mathlib/Topology/Constructions.lean, Continuous.subtype_mk; Mathlib/Analysis/SpecialFunctions/Log/Basic.lean, Continuous.log.
[relation] existing continuity and topology API
[status] definition; actual map, space, equivalence or topology.
[scope] The topology is specified by finite-basis evaluation. Continuity of evaluation at every lattice element is proved below; no implicit topological structure on a mapping space is assumed.
-/
instance unitaryCharacterTopology : TopologicalSpace (UnitaryCharacter n) :=
  TopologicalSpace.induced (holonomyCoordinates (n := n)) (inferInstanceAs (TopologicalSpace (AngularTorus n)))

/-- Continuity of basis evaluation on the unitary character group.

[source] Auroux2007
[locator] Section 2.2, unitary holonomy Hom(H_1(L),U(1)), pp.4-5; Remark 2.10 and following dual-fibration discussion, p.6.
[relation] supporting construction law
[source] Mathlib401d
[locator] Mathlib/Topology/Defs/Induced.lean, TopologicalSpace.induced; Mathlib/Topology/Order.lean, continuous_induced_rng; Mathlib/Topology/Constructions.lean, Continuous.subtype_mk; Mathlib/Analysis/SpecialFunctions/Log/Basic.lean, Continuous.log.
[relation] existing continuity and topology API
[status] proved; supporting law checked in Lean.
[scope] Uses the chosen coordinate lattice and its fixed basis. The statement is about actual lattice homomorphisms, not an unconstructed moduli space of connections.
-/
theorem continuous_holonomyCoordinates : Continuous (holonomyCoordinates (n := n)) :=
  continuous_induced_dom

/-- Continuity of reconstruction from basis holonomies.

[source] Auroux2007
[locator] Section 2.2, unitary holonomy Hom(H_1(L),U(1)), pp.4-5; Remark 2.10 and following dual-fibration discussion, p.6.
[relation] supporting construction law
[source] Mathlib401d
[locator] Mathlib/Topology/Defs/Induced.lean, TopologicalSpace.induced; Mathlib/Topology/Order.lean, continuous_induced_rng; Mathlib/Topology/Constructions.lean, Continuous.subtype_mk; Mathlib/Analysis/SpecialFunctions/Log/Basic.lean, Continuous.log.
[relation] existing continuity and topology API
[status] proved; supporting law checked in Lean.
[scope] Uses the chosen coordinate lattice and its fixed basis. The statement is about actual lattice homomorphisms, not an unconstructed moduli space of connections.
-/
theorem continuous_coordinateHolonomy : Continuous (coordinateHolonomy (n := n)) := by
  change @Continuous _ _ _ (TopologicalSpace.induced (holonomyCoordinates (n := n))
    (inferInstanceAs (TopologicalSpace (AngularTorus n)))) coordinateHolonomy
  apply continuous_induced_rng.mpr
  have heq : (holonomyCoordinates (n := n) ∘ coordinateHolonomy) = id := by
    funext θ
    exact holonomyCoordinates_coordinateHolonomy θ
  rw [heq]
  exact continuous_id

/-- The actual homeomorphism identifying the compact coordinate torus with unitary lattice characters.

[source] Auroux2007
[locator] Section 2.2, unitary holonomy Hom(H_1(L),U(1)), pp.4-5; Remark 2.10 and following dual-fibration discussion, p.6.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] Uses the chosen coordinate lattice and its fixed basis. The statement is about actual lattice homomorphisms, not an unconstructed moduli space of connections.
-/
def holonomyHomeomorph (n : ℕ) : AngularTorus n ≃ₜ UnitaryCharacter n where
  toEquiv := holonomyEquiv n
  continuous_toFun := continuous_coordinateHolonomy
  continuous_invFun := continuous_holonomyCoordinates

/-- Evaluation on every lattice element is continuous in the defined character topology.

[source] Auroux2007
[locator] Section 2.2, unitary holonomy Hom(H_1(L),U(1)), pp.4-5; Remark 2.10 and following dual-fibration discussion, p.6.
[relation] supporting construction law
[status] proved; supporting law checked in Lean.
[scope] Uses the chosen coordinate lattice and its fixed basis. The statement is about actual lattice homomorphisms, not an unconstructed moduli space of connections.
-/
theorem unitaryCharacter_evaluation_continuous (m : Multiplicative (Lattice n)) :
    Continuous (fun φ : UnitaryCharacter n => φ m) := by
  have heq : (fun φ : UnitaryCharacter n => φ m) =
      (fun φ => ∏ i, holonomyCoordinates φ i ^ m.toAdd i) := by
    funext φ
    exact (DFunLike.congr_fun (coordinateHolonomy_holonomyCoordinates φ) m).symm
  rw [heq]
  apply continuous_finsetProd
  intro i hi
  exact ((continuous_apply i).comp continuous_holonomyCoordinates).zpow _

/-- The logarithmic projection has an actual Mathlib bundle trivialization over the whole base.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] coordinate implementation
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Trivialization.lean, Bundle.Trivialization and Trivialization.preimageSingletonHomeomorph.
[relation] existing topological bundle and fiber API
[status] definition; actual map, space, equivalence or topology.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
def mirrorBundleTrivialization (B : Set (RealSpace n)) :
    Bundle.Trivialization (AngularTorus n) (mirrorProjection B) where
  toOpenPartialHomeomorph := (mirrorTrivialization B).toOpenPartialHomeomorph
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := by simp
  target_eq := by simp
  proj_toFun _ _ := rfl

/-- The primal product projection has an actual Mathlib bundle trivialization over the whole base.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] coordinate implementation
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Trivialization.lean, Bundle.Trivialization and Trivialization.preimageSingletonHomeomorph.
[relation] existing topological bundle and fiber API
[status] definition; actual map, space, equivalence or topology.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
def primalBundleTrivialization (B : Set (RealSpace n)) :
    Bundle.Trivialization (AngularTorus n) (primalProjection B) where
  toOpenPartialHomeomorph := (Homeomorph.refl (PrimalBundle B)).toOpenPartialHomeomorph
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := by simp
  target_eq := by simp
  proj_toFun _ _ := rfl

/-- Every actual mirror fiber is homeomorphic to the compact coordinate torus.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] coordinate implementation
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Trivialization.lean, Bundle.Trivialization and Trivialization.preimageSingletonHomeomorph.
[relation] existing topological bundle and fiber API
[status] definition; actual map, space, equivalence or topology.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
def mirrorFiberHomeomorph (B : Set (RealSpace n)) (b : B) :
    (mirrorProjection B) ⁻¹' {b} ≃ₜ AngularTorus n :=
  (mirrorBundleTrivialization B).preimageSingletonHomeomorph (by change b ∈ (Set.univ : Set B); trivial)

/-- Every actual primal product fiber is homeomorphic to the compact coordinate torus.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] coordinate implementation
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Trivialization.lean, Bundle.Trivialization and Trivialization.preimageSingletonHomeomorph.
[relation] existing topological bundle and fiber API
[status] definition; actual map, space, equivalence or topology.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
def primalFiberHomeomorph (B : Set (RealSpace n)) (b : B) :
    (primalProjection B) ⁻¹' {b} ≃ₜ AngularTorus n :=
  (primalBundleTrivialization B).preimageSingletonHomeomorph (by trivial)

/-- Every actual mirror fiber is homeomorphic to the unitary character group of the fixed lattice.

[source] Auroux2007
[locator] Section 2.2, unitary holonomy Hom(H_1(L),U(1)), pp.4-5; Remark 2.10 and following dual-fibration discussion, p.6.
[relation] coordinate implementation
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Trivialization.lean, Bundle.Trivialization and Trivialization.preimageSingletonHomeomorph.
[relation] existing topological bundle and fiber API
[status] definition; actual map, space, equivalence or topology.
[scope] The fiber and character space are actual topological spaces. This fixes the lattice-coordinate duality; the geometric H_1 identification remains outside this module.
-/
def mirrorFiberCharacterHomeomorph (B : Set (RealSpace n)) (b : B) :
    (mirrorProjection B) ⁻¹' {b} ≃ₜ UnitaryCharacter n :=
  (mirrorFiberHomeomorph B b).trans (holonomyHomeomorph n)

/-- The affine facet expression pairing a prescribed integral normal with a real base coordinate.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; area calculation and restricted-domain discussion, p.17.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] This is an affine linear expression. Calling 2*pi times this expression a symplectic disc area would require a separate geometric comparison.
-/
def facetDistance (v : Lattice n) (α : ℝ) (b : RealSpace n) : ℝ :=
  realPairing (realize v) b + α

/-- The actual open-inequality candidate for a moment-polytope interior.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; area calculation and restricted-domain discussion, p.17.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] Arbitrary prescribed integral normals and real offsets are allowed. Delzant, compactness, nonemptiness and realization by a symplectic toric manifold are not inferred from this definition.
-/
def strictMomentRegion {r : ℕ} (v : Fin r → Lattice n) (α : Fin r → ℝ) : Set (RealSpace n) :=
  {b | ∀ i, 0 < facetDistance (v i) (α i) b}

/-- The actual complex-valued Laurent contribution associated with one prescribed normal and offset.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; area calculation and restricted-domain discussion, p.17.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] Finite Laurent-coordinate construction from prescribed normals and offsets. No toric-manifold realization or holomorphic-disc count is assumed.
-/
def facetMirrorTerm (v : Lattice n) (α : ℝ) (z : ComplexTorus n) : ℂ :=
  (Real.exp (-(2 * Real.pi) * α) : ℂ) * (character v z : ℂ)

/-- The actual finite Laurent polynomial with the prescribed exponential offset coefficients.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; area calculation and restricted-domain discussion, p.17.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] This is an algebraic finite sum over complex coefficients. The exponent-offset formula is specified; its identification with holomorphic-disc counts is not asserted.
-/
def areaWeightedLaurentPotential {r : ℕ} (v : Fin r → Lattice n) (α : Fin r → ℝ) :
    AddMonoidAlgebra ℂ (Lattice n) :=
  FanoMirrorStatements.laurentPotential v (fun i => (Real.exp (-(2 * Real.pi) * α i) : ℂ))

/-- The restriction of the actual Laurent polynomial to the specified logarithmic domain.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; area calculation and restricted-domain discussion, p.17.
[relation] coordinate implementation
[status] definition; actual map, space, equivalence or topology.
[scope] The function is actually evaluated on the restricted domain. The name refers to the candidate Laurent model, with no disc-counting or mirror-equivalence theorem built in.
-/
def mirrorSuperpotential {r : ℕ} (v : Fin r → Lattice n) (α : Fin r → ℝ) :
    MirrorDomain (strictMomentRegion v α) → ℂ :=
  fun z => evaluateLaurent z.val (areaWeightedLaurentPotential v α)

/-- The actual restricted Laurent function equals the displayed finite sum of facet terms.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; area calculation and restricted-domain discussion, p.17.
[relation] supporting construction law
[status] proved; supporting law checked in Lean.
[scope] Finite Laurent-coordinate construction from prescribed normals and offsets. No toric-manifold realization or holomorphic-disc count is assumed.
-/
theorem mirrorSuperpotential_eq_sum {r : ℕ} (v : Fin r → Lattice n) (α : Fin r → ℝ)
    (z : MirrorDomain (strictMomentRegion v α)) :
    mirrorSuperpotential v α z = ∑ i, facetMirrorTerm (v i) (α i) z.val := by
  simp [mirrorSuperpotential, areaWeightedLaurentPotential,
    FanoMirrorStatements.laurentPotential, facetMirrorTerm]

/-- The norm of each Laurent term equals the exponential of the corresponding affine facet expression.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; area calculation and restricted-domain discussion, p.17.
[relation] derived coordinate target
[status] statement; target proposition defined, no proof supplied.
[scope] An elementary analytic identity for the constructed coordinate functions; the right side is not by definition a holomorphic-disc area.
-/
def facetMirrorNormStatement (v : Lattice n) (α : ℝ) (b : RealSpace n) (θ : AngularTorus n) : Prop :=
  ‖facetMirrorTerm v α (polarVector b θ)‖ = Real.exp (-(2 * Real.pi) * facetDistance v α b)

/-- The absolute value of the restricted Laurent sum is bounded by the number of prescribed terms.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; area calculation and restricted-domain discussion, p.17.
[relation] derived coordinate target
[status] statement; target proposition defined, no proof supplied.
[scope] Positivity of all facet expressions implies that every term has norm at most one. Repeated normals and noncompact inequality regions are allowed; no enumerative interpretation is required.
-/
def mirrorPotentialBoundStatement {r : ℕ} (v : Fin r → Lattice n) (α : Fin r → ℝ)
    (z : MirrorDomain (strictMomentRegion v α)) : Prop :=
  ‖mirrorSuperpotential v α z‖ ≤ (r : ℝ)

/-- The finite family of strict affine inequalities defines an open base region.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; area calculation and restricted-domain discussion, p.17.
[relation] derived coordinate target
[status] statement; target proposition defined, no proof supplied.
[scope] Only openness of the finite affine inequality set is asserted, without polytope compactness or toric realization.
-/
def momentRegionOpenStatement {r : ℕ} (v : Fin r → Lattice n) (α : Fin r → ℝ) : Prop :=
  IsOpen (strictMomentRegion v α)

/-- An open base region gives an open logarithmic domain in the complex torus.

[source] Auroux2007
[locator] Proposition 4.2 and equation (4.1), pp.14-15; Section 4.2, restricted mirror-domain discussion, p.17.
[relation] derived coordinate target
[status] statement; target proposition defined, no proof supplied.
[scope] A proved or constructed coordinate-topological object with the 2*pi normalization. This does not supply a symplectic form, special-Lagrangian property or the complex structure of the geometric moduli space.
-/
def mirrorDomainOpenStatement (B : Set (RealSpace n)) : Prop :=
  IsOpen B → IsOpen {z : ComplexTorus n | logVector z ∈ B}

end Toric.SemiFlatTorusStatements
