module
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.Algebra.Group.Units

/-!
# The complex projective line, its boundary complement, and a separate Proj scheme

The complex-point space is the actual quotient `Projectivization ℂ (Fin 2 → ℂ)`
with Mathlib's quotient topology. The two points [0:1] and [1:0] and the
inclusion z ↦ [z:1] are explicit. A genuine homeomorphism from complex units
to their complement is constructed; inverse continuity uses the open quotient
map on nonzero vectors and the coordinate ratio, not an assumed topology on
projective points. The two affine coordinate formulas agree by inversion.

The polynomial X0*X1 is an actual homogeneous degree-two polynomial, and its
zero locus on complex projective points is proved to be exactly the two points.
This supplies the equation underlying the expected anticanonical example.
It does not yet construct a global section of an O(2) sheaf, identify O(2)
with the anticanonical bundle, or assert a Fano predicate.

Separately, `projectiveLineScheme` is the actual scheme Proj ℂ[X0,X1] with
the usual degree grading. Its standard opens and their homogeneous-localization
scheme isomorphisms are constructed. Identification of those rings with ℂ[t]
and of their intersection with the Laurent scheme remains as three explicit
propositions. No comparison between the analytic quotient topology and the
Zariski topology of this scheme is asserted.

Sources: pinned Mathlib declarations; Stacks Project 01ND, 01NG and 01JE;
Cox--Little--Schenck, Toric Varieties (2011), Examples 3.1.10--3.1.11, p.110.
The anticanonical motivation is Theorem 8.2.3, pp.366--367, and is not used
as a proof of a sheaf comparison in this file.
-/

@[expose] public noncomputable section
open scoped LinearAlgebra.Projectivization
open Topology AlgebraicGeometry CategoryTheory

namespace Toric.ProjectiveLineGeometryStatements

/-- The actual space of complex one-dimensional subspaces, with its inherited quotient topology.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[source] Mathlib401d
[locator] Mathlib/Topology/Algebra/Projectivization.lean, Projectivization.instTopologicalSpace, continuous_mk and isOpenQuotientMap_mk'; Mathlib/Topology/LocalAtTarget.lean, Topology.IsOpenQuotientMap.restrictPreimage.
[relation] existing quotient topology and restriction API
[status] definition; actual constructed object, map or equivalence.
[scope] Continuity is checked for the inherited quotient/subtype topologies. The OnePoint equivalence is used only as a set-equivalence; no unproved homeomorphism of OnePoint is assumed.
-/
abbrev ComplexProjectiveLine := Projectivization ℂ (Fin 2 → ℂ)

/-- The distinguished projective point [0:1].

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[status] definition; actual constructed object, map or equivalence.
[scope] Uses the complex-point quotient, with no Scheme or Fano identification. Homogeneous representatives are related by nonzero scalar multiplication.
-/
def zeroPoint : ComplexProjectiveLine := Projectivization.mk ℂ ![0,1] (by simp)
/-- The distinguished projective point [1:0].

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[status] definition; actual constructed object, map or equivalence.
[scope] Uses the complex-point quotient, with no Scheme or Fano identification. Homogeneous representatives are related by nonzero scalar multiplication.
-/
def infinityPoint : ComplexProjectiveLine := Projectivization.mk ℂ ![1,0] (by simp)
/-- The actual affine-coordinate inclusion z ↦ [z:1].

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[status] definition; actual constructed object, map or equivalence.
[scope] Uses the complex-point quotient, with no Scheme or Fano identification. Homogeneous representatives are related by nonzero scalar multiplication.
-/
def affineInclusion (z : ℂ) : ComplexProjectiveLine := Projectivization.mk ℂ ![z,1] (by simp)
/-- The affine-coordinate ratio, extended by zero at infinity.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[source] Mathlib401d
[locator] Mathlib/Topology/Compactification/OnePoint/ProjectiveLine.lean, OnePoint.equivProjectivization and OnePoint.equivProjectivization_symm_apply_mk.
[relation] existing explicit set-equivalence API; no topological equivalence assumed
[status] definition; actual constructed object, map or equivalence.
[scope] This total coordinate function takes the harmless value zero at infinity. Every inverse/continuity use is explicitly restricted to the finite chart; it is not asserted continuous on all projective points.
-/
def affineCoordinate (p : ComplexProjectiveLine) : ℂ :=
  ((OnePoint.equivProjectivization ℂ).symm p).elim 0 id

/-- The ratio recovers the affine parameter.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[source] Mathlib401d
[locator] Mathlib/Topology/Compactification/OnePoint/ProjectiveLine.lean, OnePoint.equivProjectivization and OnePoint.equivProjectivization_symm_apply_mk.
[relation] existing explicit set-equivalence API; no topological equivalence assumed
[status] proved; supporting law checked in Lean.
[scope] Uses the complex-point quotient, with no Scheme or Fano identification. Homogeneous representatives are related by nonzero scalar multiplication.
-/
@[simp] theorem affineCoordinate_affineInclusion (z : ℂ) :
    affineCoordinate (affineInclusion z) = z := by
  change (((OnePoint.equivProjectivization ℂ).symm
    ((OnePoint.equivProjectivization ℂ) (z : OnePoint ℂ))).elim 0 id) = z
  simp

/-- Distinct affine parameters give distinct projective points.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[status] proved; supporting law checked in Lean.
[scope] Uses the complex-point quotient, with no Scheme or Fano identification. Homogeneous representatives are related by nonzero scalar multiplication.
-/
theorem affineInclusion_injective : Function.Injective affineInclusion := by
  intro x y h
  simpa using congrArg affineCoordinate h

/-- Every finite affine point differs from infinity.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[source] Mathlib401d
[locator] Mathlib/Topology/Compactification/OnePoint/ProjectiveLine.lean, OnePoint.equivProjectivization and OnePoint.equivProjectivization_symm_apply_mk.
[relation] existing explicit set-equivalence API; no topological equivalence assumed
[status] proved; supporting law checked in Lean.
[scope] Uses the complex-point quotient, with no Scheme or Fano identification. Homogeneous representatives are related by nonzero scalar multiplication.
-/
theorem affineInclusion_ne_infinity (z : ℂ) : affineInclusion z ≠ infinityPoint := by
  change (OnePoint.equivProjectivization ℂ) (z : OnePoint ℂ) ≠
    (OnePoint.equivProjectivization ℂ) OnePoint.infty
  exact (OnePoint.equivProjectivization ℂ).injective.ne (OnePoint.coe_ne_infty z)

/-- The affine ratio reconstructs every point away from infinity.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[source] Mathlib401d
[locator] Mathlib/Topology/Compactification/OnePoint/ProjectiveLine.lean, OnePoint.equivProjectivization and OnePoint.equivProjectivization_symm_apply_mk.
[relation] existing explicit set-equivalence API; no topological equivalence assumed
[status] proved; supporting law checked in Lean.
[scope] Uses the complex-point quotient, with no Scheme or Fano identification. Homogeneous representatives are related by nonzero scalar multiplication.
-/
theorem affineInclusion_affineCoordinate (p : ComplexProjectiveLine) (hp : p ≠ infinityPoint) :
    affineInclusion (affineCoordinate p) = p := by
  have h : (OnePoint.equivProjectivization ℂ).symm p ≠ OnePoint.infty := by
    intro h
    apply hp
    have := congrArg (OnePoint.equivProjectivization ℂ) h
    simpa [infinityPoint] using this
  obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp h
  have hpz : p = affineInclusion z := by
    have := congrArg (OnePoint.equivProjectivization ℂ) hz
    simpa [affineInclusion] using this.symm
  subst p
  simp

/-- The actual projective-point subtype excluding infinity.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[status] definition; actual constructed object, map or equivalence.
[scope] Uses the complex-point quotient, with no Scheme or Fano identification. Homogeneous representatives are related by nonzero scalar multiplication.
-/
abbrev FiniteChart := {p : ComplexProjectiveLine // p ≠ infinityPoint}

/-- The actual bijection between complex affine coordinates and the finite chart.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[source] Mathlib401d
[locator] Mathlib/Topology/Compactification/OnePoint/ProjectiveLine.lean, OnePoint.equivProjectivization and OnePoint.equivProjectivization_symm_apply_mk.
[relation] existing explicit set-equivalence API; no topological equivalence assumed
[status] definition; actual constructed object, map or equivalence.
[scope] Uses the complex-point quotient, with no Scheme or Fano identification. Homogeneous representatives are related by nonzero scalar multiplication.
-/
def affineChartEquiv : ℂ ≃ FiniteChart where
  toFun z := ⟨affineInclusion z, affineInclusion_ne_infinity z⟩
  invFun p := affineCoordinate p.val
  left_inv := affineCoordinate_affineInclusion
  right_inv p := Subtype.ext (affineInclusion_affineCoordinate p.val p.property)

/-- The homogeneous-coordinate criterion for the point [0:1].

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[status] proved; supporting law checked in Lean.
[scope] Uses the complex-point quotient, with no Scheme or Fano identification. Homogeneous representatives are related by nonzero scalar multiplication.
-/
theorem mk_eq_zero_iff (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv = zeroPoint ↔ v 0 = 0 := by
  rw [zeroPoint, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a,ha⟩
    have := congrFun ha 0
    simpa using this.symm
  · intro h
    refine ⟨v 1, ?_⟩
    ext i
    fin_cases i <;> simp [h]

/-- The homogeneous-coordinate criterion for the point [1:0].

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[status] proved; supporting law checked in Lean.
[scope] Uses the complex-point quotient, with no Scheme or Fano identification. Homogeneous representatives are related by nonzero scalar multiplication.
-/
theorem mk_eq_infinity_iff (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv = infinityPoint ↔ v 1 = 0 := by
  rw [infinityPoint, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a,ha⟩
    have := congrFun ha 1
    simpa using this.symm
  · intro h
    refine ⟨v 0, ?_⟩
    ext i
    fin_cases i <;> simp [h]

/-- The two specified boundary points are distinct.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[status] proved; supporting law checked in Lean.
[scope] Uses the complex-point quotient, with no Scheme or Fano identification. Homogeneous representatives are related by nonzero scalar multiplication.
-/
theorem zeroPoint_ne_infinityPoint : zeroPoint ≠ infinityPoint := by
  simp [zeroPoint, mk_eq_infinity_iff]

/-- The affine coordinate on a homogeneous representative is v0/v1.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[source] Mathlib401d
[locator] Mathlib/Topology/Compactification/OnePoint/ProjectiveLine.lean, OnePoint.equivProjectivization and OnePoint.equivProjectivization_symm_apply_mk.
[relation] existing explicit set-equivalence API; no topological equivalence assumed
[status] proved; supporting law checked in Lean.
[scope] This total coordinate function takes the harmless value zero at infinity. Every inverse/continuity use is explicitly restricted to the finite chart; it is not asserted continuous on all projective points.
-/
theorem affineCoordinate_mk (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    affineCoordinate (Projectivization.mk ℂ v hv) = v 0 / v 1 := by
  simp only [affineCoordinate, OnePoint.equivProjectivization_symm_apply_mk]
  split_ifs with h
  · simp [h]
  · simp [div_eq_inv_mul]

/-- The affine coordinate is nonzero away from both boundary points.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[status] proved; supporting law checked in Lean.
[scope] Uses the complex-point quotient, with no Scheme or Fano identification. Homogeneous representatives are related by nonzero scalar multiplication.
-/
theorem affineCoordinate_ne_zero (p : ComplexProjectiveLine)
    (h0 : p ≠ zeroPoint) (hi : p ≠ infinityPoint) : affineCoordinate p ≠ 0 := by
  intro heq
  apply h0
  rw [← affineInclusion_affineCoordinate p hi, heq]
  rfl

/-- The actual complement of the two specified projective points.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[source] CLS2011
[locator] Examples 3.1.10--3.1.11, p.110; Exercise 3.1.3, p.114.
[relation] complex-point coordinate specialization of the projective-line charts
[status] definition; actual constructed object, map or equivalence.
[scope] Uses the complex-point quotient, with no Scheme or Fano identification. Homogeneous representatives are related by nonzero scalar multiplication. The two-point boundary and the chart comparison are explicit. No special Lagrangian or disc-counting condition is encoded.
-/
abbrev BoundaryComplement := {p : ComplexProjectiveLine // p ≠ zeroPoint ∧ p ≠ infinityPoint}

/-- The specified map from complex units into the projective boundary complement.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[source] CLS2011
[locator] Examples 3.1.10--3.1.11, p.110; Exercise 3.1.3, p.114.
[relation] complex-point coordinate specialization of the projective-line charts
[status] definition; actual constructed object, map or equivalence.
[scope] Uses the complex-point quotient, with no Scheme or Fano identification. Homogeneous representatives are related by nonzero scalar multiplication. The two-point boundary and the chart comparison are explicit. No special Lagrangian or disc-counting condition is encoded.
-/
def torusInclusion (z : ℂˣ) : BoundaryComplement :=
  ⟨affineInclusion z, by
    constructor
    · intro hz
      have := congrArg affineCoordinate hz
      simp [zeroPoint, affineCoordinate_mk] at this
    · exact affineInclusion_ne_infinity z⟩

/-- The nonzero affine ratio as an actual complex unit.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[source] CLS2011
[locator] Examples 3.1.10--3.1.11, p.110; Exercise 3.1.3, p.114.
[relation] complex-point coordinate specialization of the projective-line charts
[status] definition; actual constructed object, map or equivalence.
[scope] Uses the complex-point quotient, with no Scheme or Fano identification. Homogeneous representatives are related by nonzero scalar multiplication. The two-point boundary and the chart comparison are explicit. No special Lagrangian or disc-counting condition is encoded.
-/
def torusCoordinate (p : BoundaryComplement) : ℂˣ :=
  Units.mk0 (affineCoordinate p.val) (affineCoordinate_ne_zero p.val p.property.1 p.property.2)

/-- The actual equivalence between complex units and the projective boundary complement.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[source] CLS2011
[locator] Examples 3.1.10--3.1.11, p.110; Exercise 3.1.3, p.114.
[relation] complex-point coordinate specialization of the projective-line charts
[status] definition; actual constructed object, map or equivalence.
[scope] Uses the complex-point quotient, with no Scheme or Fano identification. Homogeneous representatives are related by nonzero scalar multiplication. The two-point boundary and the chart comparison are explicit. No special Lagrangian or disc-counting condition is encoded.
-/
def torusComplementEquiv : ℂˣ ≃ BoundaryComplement where
  toFun := torusInclusion
  invFun := torusCoordinate
  left_inv z := by
    apply Units.ext
    exact affineCoordinate_affineInclusion z
  right_inv p := Subtype.ext (affineInclusion_affineCoordinate p.val p.property.2)

/-- Continuity of the finite affine-coordinate inclusion.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[source] Mathlib401d
[locator] Mathlib/Topology/Algebra/Projectivization.lean, Projectivization.instTopologicalSpace, continuous_mk and isOpenQuotientMap_mk'; Mathlib/Topology/LocalAtTarget.lean, Topology.IsOpenQuotientMap.restrictPreimage.
[relation] existing quotient topology and restriction API
[status] proved; supporting law checked in Lean.
[scope] Continuity is checked for the inherited quotient/subtype topologies. The OnePoint equivalence is used only as a set-equivalence; no unproved homeomorphism of OnePoint is assumed.
-/
theorem continuous_affineInclusion : Continuous affineInclusion := by
  apply Projectivization.continuous_mk
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_id
  · exact continuous_const

/-- Continuity of the coordinate ratio on the finite chart.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[source] Mathlib401d
[locator] Mathlib/Topology/Algebra/Projectivization.lean, Projectivization.instTopologicalSpace, continuous_mk and isOpenQuotientMap_mk'; Mathlib/Topology/LocalAtTarget.lean, Topology.IsOpenQuotientMap.restrictPreimage.
[relation] existing quotient topology and restriction API
[status] proved; supporting law checked in Lean.
[scope] Continuity is checked for the inherited quotient/subtype topologies. The OnePoint equivalence is used only as a set-equivalence; no unproved homeomorphism of OnePoint is assumed.
-/
theorem continuous_affineCoordinate :
    Continuous (fun p : FiniteChart => affineCoordinate p.val) := by
  let U : Set ComplexProjectiveLine := {p | p ≠ infinityPoint}
  have hq := (Projectivization.isOpenQuotientMap_mk'
    (K := ℂ) (V := Fin 2 → ℂ)).restrictPreimage U
  apply hq.isQuotientMap.continuous_iff.mpr
  change Continuous (fun u : {v : {w : Fin 2 → ℂ // w ≠ 0} //
    Projectivization.mk' ℂ v ∈ U} => affineCoordinate (Projectivization.mk' ℂ u.val))
  simp_rw [Projectivization.mk'_eq_mk, affineCoordinate_mk]
  have hc (i : Fin 2) : Continuous (fun u : {v : {w : Fin 2 → ℂ // w ≠ 0} //
      Projectivization.mk' ℂ v ∈ U} => u.val.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
  apply (hc 0).div (hc 1)
  intro u
  exact (not_congr (mk_eq_infinity_iff u.val.val u.val.property)).mp u.property

/-- The actual homeomorphism from the complex line to the finite projective chart.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[source] Mathlib401d
[locator] Mathlib/Topology/Algebra/Projectivization.lean, Projectivization.instTopologicalSpace, continuous_mk and isOpenQuotientMap_mk'; Mathlib/Topology/LocalAtTarget.lean, Topology.IsOpenQuotientMap.restrictPreimage.
[relation] existing quotient topology and restriction API
[status] definition; actual constructed object, map or equivalence.
[scope] Continuity is checked for the inherited quotient/subtype topologies. The OnePoint equivalence is used only as a set-equivalence; no unproved homeomorphism of OnePoint is assumed.
-/
def affineChartHomeomorph : ℂ ≃ₜ FiniteChart where
  toEquiv := affineChartEquiv
  continuous_toFun := continuous_affineInclusion.subtype_mk _
  continuous_invFun := continuous_affineCoordinate

/-- Continuity of the map from complex units into the boundary complement.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[source] Mathlib401d
[locator] Mathlib/Topology/Algebra/Projectivization.lean, Projectivization.instTopologicalSpace, continuous_mk and isOpenQuotientMap_mk'; Mathlib/Topology/LocalAtTarget.lean, Topology.IsOpenQuotientMap.restrictPreimage.
[relation] existing quotient topology and restriction API
[source] Mathlib401d
[locator] Mathlib/Topology/Algebra/Constructions.lean, Units.continuous_val and Units.continuous_iff.
[relation] existing topology on complex units
[status] proved; supporting law checked in Lean.
[scope] Continuity is checked for the inherited quotient/subtype topologies. The OnePoint equivalence is used only as a set-equivalence; no unproved homeomorphism of OnePoint is assumed.
-/
theorem continuous_torusInclusion : Continuous torusInclusion :=
  (continuous_affineInclusion.comp Units.continuous_val).subtype_mk _

/-- Continuity of the inverse nonzero coordinate ratio.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[source] Mathlib401d
[locator] Mathlib/Topology/Algebra/Projectivization.lean, Projectivization.instTopologicalSpace, continuous_mk and isOpenQuotientMap_mk'; Mathlib/Topology/LocalAtTarget.lean, Topology.IsOpenQuotientMap.restrictPreimage.
[relation] existing quotient topology and restriction API
[source] Mathlib401d
[locator] Mathlib/Topology/Algebra/Constructions.lean, Units.continuous_val and Units.continuous_iff.
[relation] existing topology on complex units
[status] proved; supporting law checked in Lean.
[scope] Continuity is checked for the inherited quotient/subtype topologies. The OnePoint equivalence is used only as a set-equivalence; no unproved homeomorphism of OnePoint is assumed.
-/
theorem continuous_torusCoordinate : Continuous torusCoordinate := by
  have hc : Continuous (fun p : BoundaryComplement => affineCoordinate p.val) :=
    continuous_affineCoordinate.comp (continuous_subtype_val.subtype_mk
      (fun p : BoundaryComplement => p.property.2))
  apply Units.continuous_iff.mpr
  constructor
  · exact hc
  · exact hc.inv₀ (fun p => affineCoordinate_ne_zero p.val p.property.1 p.property.2)

/-- The actual homeomorphism from complex units to the projective boundary complement.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[source] Mathlib401d
[locator] Mathlib/Topology/Algebra/Projectivization.lean, Projectivization.instTopologicalSpace, continuous_mk and isOpenQuotientMap_mk'; Mathlib/Topology/LocalAtTarget.lean, Topology.IsOpenQuotientMap.restrictPreimage.
[relation] existing quotient topology and restriction API
[source] Mathlib401d
[locator] Mathlib/Topology/Algebra/Constructions.lean, Units.continuous_val and Units.continuous_iff.
[relation] existing topology on complex units
[source] CLS2011
[locator] Examples 3.1.10--3.1.11, p.110; Exercise 3.1.3, p.114.
[relation] complex-point coordinate specialization of the projective-line charts
[status] definition; actual constructed object, map or equivalence.
[scope] Continuity is checked for the inherited quotient/subtype topologies. The OnePoint equivalence is used only as a set-equivalence; no unproved homeomorphism of OnePoint is assumed. The two-point boundary and the chart comparison are explicit. No special Lagrangian or disc-counting condition is encoded.
-/
def torusComplementHomeomorph : ℂˣ ≃ₜ BoundaryComplement where
  toEquiv := torusComplementEquiv
  continuous_toFun := continuous_torusInclusion
  continuous_invFun := continuous_torusCoordinate

/-- The second affine-coordinate map w ↦ [1:w].

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[source] CLS2011
[locator] Examples 3.1.10--3.1.11, p.110; Exercise 3.1.3, p.114.
[relation] complex-point coordinate specialization of the projective-line charts
[status] definition; actual constructed object, map or equivalence.
[scope] Uses the complex-point quotient, with no Scheme or Fano identification. Homogeneous representatives are related by nonzero scalar multiplication. The two-point boundary and the chart comparison are explicit. No special Lagrangian or disc-counting condition is encoded.
-/
def infinityChartInclusion (w : ℂ) : ComplexProjectiveLine :=
  Projectivization.mk ℂ ![1,w] (by simp)

/-- The two affine-coordinate maps agree under z ↦ 1/z on the overlap.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] existing quotient construction and equality API
[source] CLS2011
[locator] Examples 3.1.10--3.1.11, p.110; Exercise 3.1.3, p.114.
[relation] complex-point coordinate specialization of the projective-line charts
[status] proved; supporting law checked in Lean.
[scope] Uses the complex-point quotient, with no Scheme or Fano identification. Homogeneous representatives are related by nonzero scalar multiplication. The two-point boundary and the chart comparison are explicit. No special Lagrangian or disc-counting condition is encoded.
-/
theorem chartTransition (z : ℂ) (hz : z ≠ 0) :
    affineInclusion z = infinityChartInclusion z⁻¹ := by
  rw [affineInclusion, infinityChartInclusion, Projectivization.mk_eq_mk_iff']
  refine ⟨z, ?_⟩
  ext i
  fin_cases i <;> simp [hz]

/-- The actual polynomial X0*X1 in two complex homogeneous variables.

[source] Mathlib401d
[locator] Mathlib/RingTheory/MvPolynomial/Homogeneous.lean, MvPolynomial.isHomogeneous_X, MvPolynomial.IsHomogeneous.mul and MvPolynomial.gradedAlgebra; Mathlib/Algebra/MvPolynomial/Eval.lean, MvPolynomial.eval.
[relation] polynomial implementation and direct verification
[status] definition; actual constructed object, map or equivalence.
[scope] An actual degree-two homogeneous polynomial and its complex-point zero set. It is not yet a constructed section of an O(2) sheaf or an identified anticanonical bundle. The zero-set equality verifies independence of the chosen projective representative.
-/
def boundaryQuadratic : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 1

/-- The boundary polynomial is homogeneous of degree two.

[source] Mathlib401d
[locator] Mathlib/RingTheory/MvPolynomial/Homogeneous.lean, MvPolynomial.isHomogeneous_X, MvPolynomial.IsHomogeneous.mul and MvPolynomial.gradedAlgebra; Mathlib/Algebra/MvPolynomial/Eval.lean, MvPolynomial.eval.
[relation] polynomial implementation and direct verification
[status] proved; supporting law checked in Lean.
[scope] An actual degree-two homogeneous polynomial and its complex-point zero set. It is not yet a constructed section of an O(2) sheaf or an identified anticanonical bundle. The zero-set equality verifies independence of the chosen projective representative.
-/
theorem boundaryQuadratic_homogeneous : boundaryQuadratic.IsHomogeneous 2 := by
  exact (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).mul
    (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2))

/-- The zero set of the quadratic evaluated on a projective representative.

[source] Mathlib401d
[locator] Mathlib/RingTheory/MvPolynomial/Homogeneous.lean, MvPolynomial.isHomogeneous_X, MvPolynomial.IsHomogeneous.mul and MvPolynomial.gradedAlgebra; Mathlib/Algebra/MvPolynomial/Eval.lean, MvPolynomial.eval.
[relation] polynomial implementation and direct verification
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] representative equality and nonzero-vector API
[status] definition; actual constructed object, map or equivalence.
[scope] An actual degree-two homogeneous polynomial and its complex-point zero set. It is not yet a constructed section of an O(2) sheaf or an identified anticanonical bundle. The zero-set equality verifies independence of the chosen projective representative.
-/
def boundaryZeroSet : Set ComplexProjectiveLine :=
  {p | MvPolynomial.eval p.rep boundaryQuadratic = 0}

/-- The quadratic zero locus is exactly the two specified boundary points.

[source] Mathlib401d
[locator] Mathlib/RingTheory/MvPolynomial/Homogeneous.lean, MvPolynomial.isHomogeneous_X, MvPolynomial.IsHomogeneous.mul and MvPolynomial.gradedAlgebra; Mathlib/Algebra/MvPolynomial/Eval.lean, MvPolynomial.eval.
[relation] polynomial implementation and direct verification
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, Projectivization.mk, Projectivization.mk_eq_mk_iff', Projectivization.mk_rep.
[relation] representative equality and nonzero-vector API
[status] proved; supporting law checked in Lean.
[scope] An actual degree-two homogeneous polynomial and its complex-point zero set. It is not yet a constructed section of an O(2) sheaf or an identified anticanonical bundle. The zero-set equality verifies independence of the chosen projective representative.
-/
theorem boundaryZeroSet_eq : boundaryZeroSet = {zeroPoint, infinityPoint} := by
  ext p
  change MvPolynomial.eval p.rep boundaryQuadratic = 0 ↔ p = zeroPoint ∨ p = infinityPoint
  rw [← Projectivization.mk_rep p]
  have h0 := mk_eq_zero_iff p.rep p.rep_ne_zero
  have hi := mk_eq_infinity_iff p.rep p.rep_ne_zero
  rw [Projectivization.mk_rep] at h0 hi
  rw [Projectivization.mk_rep, h0, hi]
  simp [boundaryQuadratic]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The standard degree grading on the two-variable complex polynomial ring.

[source] Mathlib401d
[locator] Mathlib/RingTheory/MvPolynomial/Homogeneous.lean, MvPolynomial.isHomogeneous_X, MvPolynomial.IsHomogeneous.mul and MvPolynomial.gradedAlgebra; Mathlib/Algebra/MvPolynomial/Eval.lean, MvPolynomial.eval.
[relation] existing homogeneous grading construction
[status] definition; actual constructed object, map or equivalence.
[scope] A genuine Scheme or statement about that Scheme. The analytic quotient is a separate object, and no map between its classical topology and the scheme Zariski topology is asserted.
-/
abbrev projectiveLineGrading := MvPolynomial.homogeneousSubmodule (Fin 2) ℂ

/-- The actual scheme Proj of the standard graded complex polynomial ring.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Scheme.lean, AlgebraicGeometry.Proj; Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean, Proj.basicOpen and Proj.basicOpenIsoSpec.
[relation] existing Proj scheme and standard-open API
[source] Stacks01ND
[locator] Definition 27.13.2 and the relative-Proj comparison paragraph following it.
[relation] specialization to n=1 and base Spec(C)
[status] definition; actual constructed object, map or equivalence.
[scope] A genuine Scheme or statement about that Scheme. The analytic quotient is a separate object, and no map between its classical topology and the scheme Zariski topology is asserted.
-/
def projectiveLineScheme : Scheme := Proj projectiveLineGrading

/-- A specified standard open D_+(Xi) in the Proj scheme.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Scheme.lean, AlgebraicGeometry.Proj; Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean, Proj.basicOpen and Proj.basicOpenIsoSpec.
[relation] existing Proj scheme and standard-open API
[source] Stacks01ND
[locator] Definition 27.13.2 and the relative-Proj comparison paragraph following it.
[relation] specialization to n=1 and base Spec(C)
[status] definition; actual constructed object, map or equivalence.
[scope] A genuine Scheme or statement about that Scheme. The analytic quotient is a separate object, and no map between its classical topology and the scheme Zariski topology is asserted.
-/
def standardSchemeChart (i : Fin 2) : projectiveLineScheme.Opens :=
  Proj.basicOpen projectiveLineGrading (MvPolynomial.X i)

/-- The actual standard-open isomorphism with the spectrum of a homogeneous localization.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Scheme.lean, AlgebraicGeometry.Proj; Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean, Proj.basicOpen and Proj.basicOpenIsoSpec.
[relation] existing Proj scheme and standard-open API
[source] Stacks01ND
[locator] Definition 27.13.2 and the relative-Proj comparison paragraph following it.
[relation] specialization to n=1 and base Spec(C)
[status] definition; actual constructed object, map or equivalence.
[scope] A genuine Scheme or statement about that Scheme. The analytic quotient is a separate object, and no map between its classical topology and the scheme Zariski topology is asserted.
-/
def standardSchemeChartIsoSpec (i : Fin 2) :
    (standardSchemeChart i).toScheme ≅ Spec (CommRingCat.of
      (HomogeneousLocalization.Away projectiveLineGrading (MvPolynomial.X i))) :=
  Proj.basicOpenIsoSpec projectiveLineGrading (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X ℂ i) (by decide)

/-- The actual standard open D_+(X0*X1) in the Proj scheme.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Scheme.lean, AlgebraicGeometry.Proj; Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean, Proj.basicOpen and Proj.basicOpenIsoSpec.
[relation] existing Proj scheme and standard-open API
[source] Stacks01ND
[locator] Definition 27.13.2 and the relative-Proj comparison paragraph following it.
[relation] specialization to n=1 and base Spec(C)
[status] definition; actual constructed object, map or equivalence.
[scope] A genuine Scheme or statement about that Scheme. The analytic quotient is a separate object, and no map between its classical topology and the scheme Zariski topology is asserted.
-/
def schemeTorusOpen : projectiveLineScheme.Opens :=
  Proj.basicOpen projectiveLineGrading boundaryQuadratic

/-- The specified open is the intersection of the two standard scheme charts.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean, Proj.basicOpen_mul.
[relation] existing Proj scheme and standard-open API
[source] Stacks01ND
[locator] Definition 27.13.2 and the relative-Proj comparison paragraph following it.
[relation] specialization to n=1 and base Spec(C)
[status] proved; supporting law checked in Lean.
[scope] A genuine Scheme or statement about that Scheme. The analytic quotient is a separate object, and no map between its classical topology and the scheme Zariski topology is asserted.
-/
theorem schemeTorusOpen_eq :
    schemeTorusOpen = standardSchemeChart 0 ⊓ standardSchemeChart 1 :=
  Proj.basicOpen_mul projectiveLineGrading (MvPolynomial.X 0) (MvPolynomial.X 1)

/-- The closed complement of the specified torus open in the Proj scheme.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Scheme.lean, AlgebraicGeometry.Proj; Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean, Proj.basicOpen and Proj.basicOpenIsoSpec.
[relation] existing Proj scheme and standard-open API
[source] Stacks01ND
[locator] Definition 27.13.2 and the relative-Proj comparison paragraph following it.
[relation] specialization to n=1 and base Spec(C)
[status] definition; actual constructed object, map or equivalence.
[scope] A genuine Scheme or statement about that Scheme. The analytic quotient is a separate object, and no map between its classical topology and the scheme Zariski topology is asserted.
-/
def schemeBoundary : Set projectiveLineScheme := (schemeTorusOpen : Set projectiveLineScheme)ᶜ

/-- The specified scheme boundary is a closed subset.

[source] Mathlib401d
[locator] Mathlib/Topology/Sets/Opens.lean, TopologicalSpace.Opens.isOpen; Mathlib/Topology/Basic.lean, IsOpen.isClosed_compl.
[relation] existing Proj scheme and standard-open API
[source] Stacks01ND
[locator] Definition 27.13.2 and the relative-Proj comparison paragraph following it.
[relation] specialization to n=1 and base Spec(C)
[status] proved; supporting law checked in Lean.
[scope] A genuine Scheme or statement about that Scheme. The analytic quotient is a separate object, and no map between its classical topology and the scheme Zariski topology is asserted.
-/
theorem schemeBoundary_isClosed : IsClosed schemeBoundary := schemeTorusOpen.isOpen.isClosed_compl

/-- Each specified standard scheme chart is isomorphic to the affine line.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Scheme.lean, AlgebraicGeometry.Proj; Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean, Proj.basicOpen and Proj.basicOpenIsoSpec.
[relation] existing Proj scheme and standard-open API
[source] Stacks01ND
[locator] Definition 27.13.2 and the relative-Proj comparison paragraph following it.
[relation] specialization to n=1 and base Spec(C)
[source] Stacks01NG
[locator] Lemma 27.13.3, statement and proof; base change to C.
[relation] n=1 base-change specialization
[status] statement; target proposition defined, no proof supplied.
[scope] A genuine Scheme or statement about that Scheme. The analytic quotient is a separate object, and no map between its classical topology and the scheme Zariski topology is asserted. The homogeneous-localization chart isomorphism is already constructed; the polynomial-ring identification and two-open cover are not assumed.
-/
def standardSchemeAffineStatement : Prop :=
  ∀ i : Fin 2, Nonempty ((standardSchemeChart i).toScheme ≅
    Spec (CommRingCat.of (Polynomial ℂ)))

/-- The two specified standard scheme charts cover the Proj scheme.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Scheme.lean, AlgebraicGeometry.Proj; Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean, Proj.basicOpen and Proj.basicOpenIsoSpec.
[relation] existing Proj scheme and standard-open API
[source] Stacks01ND
[locator] Definition 27.13.2 and the relative-Proj comparison paragraph following it.
[relation] specialization to n=1 and base Spec(C)
[source] Stacks01NG
[locator] Lemma 27.13.3, statement and proof; base change to C.
[relation] n=1 base-change specialization
[status] statement; target proposition defined, no proof supplied.
[scope] A genuine Scheme or statement about that Scheme. The analytic quotient is a separate object, and no map between its classical topology and the scheme Zariski topology is asserted. The homogeneous-localization chart isomorphism is already constructed; the polynomial-ring identification and two-open cover are not assumed.
-/
def standardSchemeCoverStatement : Prop :=
  standardSchemeChart 0 ⊔ standardSchemeChart 1 = ⊤

/-- The specified boundary-complement scheme is isomorphic to the Laurent scheme.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Scheme.lean, AlgebraicGeometry.Proj; Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean, Proj.basicOpen and Proj.basicOpenIsoSpec.
[relation] existing Proj scheme and standard-open API
[source] Stacks01ND
[locator] Definition 27.13.2 and the relative-Proj comparison paragraph following it.
[relation] specialization to n=1 and base Spec(C)
[source] Stacks01JE
[locator] Example 26.14.4, the two punctured affine charts and inversion gluing.
[relation] comparison with the homogeneous-coordinate construction
[status] statement; target proposition defined, no proof supplied.
[scope] A genuine Scheme or statement about that Scheme. The analytic quotient is a separate object, and no map between its classical topology and the scheme Zariski topology is asserted. This is an existence proposition for a Scheme isomorphism with Spec(C[Z]); it is not a restatement of the proved complex-point homeomorphism.
-/
def schemeBoundaryTorusStatement : Prop :=
  Nonempty (schemeTorusOpen.toScheme ≅
    Spec (CommRingCat.of (AddMonoidAlgebra ℂ ℤ)))

end Toric.ProjectiveLineGeometryStatements
