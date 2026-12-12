module

public import Toric.FullBook.ProjectiveBundleCones
public import Toric.FullBook.FanAffineMorphisms
public import Mathlib.LinearAlgebra.Pi

/-! # The explicit O(-1) fan in CLS Example 7.3.2 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements
open scoped Classical

namespace Toric.FullBook.TautologicalFan

variable (n : ℕ)

/-- [source] CLS2011 [locator] Example 7.3.2, the lifted base rays of O(-D_0).
[relation] the exceptional ray is (-1,...,-1,1); the other base rays have height zero.
[status] construction [scope] includes n=0, where repeated displayed vectors are not counted twice. -/
def baseRay (j : Fin (n + 1)) : Lattice (n + 1) :=
  ExtendedLattice.pack (ProjectiveFiberLattice.ray n j) (if j = 0 then 1 else 0)

/-- [source] CLS2011 [locator] Example 7.3.2, e_(n+1).
[relation] the positive last-coordinate ray.
[status] construction [scope] the base block is zero. -/
def vertical : Lattice (n + 1) := ExtendedLattice.pack 0 1

/-- [source] CLS2011 [locator] Example 7.3.2, exceptional lifted ray.
[relation] the actual coordinate formula for the lift of u_0.
[status] proved [scope] positive height comes from the negative divisor -D_0. -/
theorem baseRay_zero : baseRay n 0 = ExtendedLattice.pack (fun _ => -1) 1 := by
  simp [baseRay, ProjectiveFiberLattice.ray_zero]

/-- [source] CLS2011 [locator] Example 7.3.2, e_1,...,e_n.
[relation] all remaining lifted rays are the original standard base vectors.
[status] proved [scope] the last coordinate is zero. -/
theorem baseRay_succ (j : Fin n) :
    baseRay n j.succ = ExtendedLattice.pack (Pi.single j 1) 0 := by
  simp [baseRay, ProjectiveFiberLattice.ray_succ]

/-- [source] CLS2011 [locator] the maximal cones of O(-1), Example 7.3.2.
[relation] omit the jth base ray and include the positive vertical ray.
[status] construction [scope] the index n=0 gives the single positive ray cone. -/
def maximalCone (j : Fin (n + 1)) : Cone (n + 1) :=
  coneOf (Sum.elim (fun k : {k : Fin (n + 1) // k ≠ j} => baseRay n k.val)
    (fun _ : Unit => vertical n))

/-- [source] CLS2011 [locator] the smooth full-dimensional support in Example 7.3.2.
[relation] its basis-coordinate map is (u,h) |-> (u+h(1,...,1),h).
[status] construction [scope] integral and real versions share the same formula and inverse. -/
def supportCoordinates (R : Type*) [CommRing R] :
    (Fin (n + 1) → R) ≃ₗ[R] (Fin (n + 1) → R) where
  toFun x := ExtendedLattice.pack (fun j => ExtendedLattice.base x j + ExtendedLattice.height x)
    (ExtendedLattice.height x)
  invFun x := ExtendedLattice.pack (fun j => ExtendedLattice.base x j - ExtendedLattice.height x)
    (ExtendedLattice.height x)
  left_inv x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [ExtendedLattice.pack, ExtendedLattice.base, ExtendedLattice.height]
  right_inv x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [ExtendedLattice.pack, ExtendedLattice.base, ExtendedLattice.height]
  map_add' x y := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [ExtendedLattice.pack, ExtendedLattice.base, ExtendedLattice.height]; ring
  map_smul' c x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [ExtendedLattice.pack, ExtendedLattice.base, ExtendedLattice.height, mul_add]

/-- [source] CLS2011 [locator] the smooth support cone in Example 7.3.2.
[relation] the actual integral basis whose final vector is (-1,...,-1,1).
[status] construction [scope] equality with the cone support is a separate target. -/
def supportBasis : Module.Basis (Fin (n + 1)) ℤ (Lattice (n + 1)) :=
  (Pi.basisFun ℤ (Fin (n + 1))).map (supportCoordinates n ℤ).symm

/-- [source] CLS2011 [locator] |Sigma| in Example 7.3.2.
[relation] the closed cone h>=0 and u_i+h>=0 in the original fixed coordinates.
[status] construction [scope] these are the nonnegative coordinates in the explicitly constructed integral basis. -/
def supportCone : Cone (n + 1) where
  carrier := {x | 0 ≤ ExtendedLattice.height x ∧
    ∀ j, 0 ≤ ExtendedLattice.base x j + ExtendedLattice.height x}
  zero_mem' := by simp [ExtendedLattice.height, ExtendedLattice.base]
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨add_nonneg hx hy, fun j => ?_⟩
    change 0 ≤ (ExtendedLattice.base x j + ExtendedLattice.base y j) +
      (ExtendedLattice.height x + ExtendedLattice.height y)
    linarith [hx' j, hy' j]
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    refine ⟨mul_nonneg c.property hx, fun j => ?_⟩
    change 0 ≤ (c : ℝ) * ExtendedLattice.base x j + (c : ℝ) * ExtendedLattice.height x
    rw [← mul_add]
    exact mul_nonneg c.property (hx' j)

/-- [source] CLS2011 [locator] strong convexity of |Sigma| in Example 7.3.2.
[relation] the displayed support cone contains no nonzero line.
[status] proved [scope] the explicit inequalities are used, not an assumed fan theorem. -/
theorem support_stronglyConvex : StronglyConvex (supportCone n) := by
  intro x hx hn
  have hh : ExtendedLattice.height x = 0 := by
    have hh' := hn.1
    change 0 ≤ -ExtendedLattice.height x at hh'
    linarith [hx.1]
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact hh
  · have hp := hx.2 j
    have hm := hn.2 j
    change 0 ≤ -ExtendedLattice.base x j + -ExtendedLattice.height x at hm
    change ExtendedLattice.base x j = 0
    linarith

/-- [source] CLS2011 [locator] support of the tautological fan, Example 7.3.2.
[relation] each displayed lifted base ray lies in the specified support cone.
[status] proved [scope] this includes the exceptional ray and the rank-zero boundary case. -/
theorem baseRay_mem_support (j : Fin (n + 1)) : realize (baseRay n j) ∈ supportCone n := by
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [supportCone, baseRay_zero, ExtendedLattice.realize_pack]
  · simp [supportCone, baseRay_succ, ExtendedLattice.realize_pack, Pi.single_apply]
    intro j
    split_ifs <;> norm_num

/-- [source] CLS2011 [locator] positive fiber ray in Example 7.3.2.
[relation] the vertical ray belongs to the support cone.
[status] proved [scope] fixed integral ray. -/
theorem vertical_mem_support : realize (vertical n) ∈ supportCone n := by
  simp [supportCone, vertical, ExtendedLattice.realize_pack]

/-- [source] CLS2011 [locator] all maximal cones lie in |Sigma|, Example 7.3.2.
[relation] containment of the entire generated cone in the displayed support.
[status] proved [scope] generator containment is extended by the actual nonnegative hull. -/
theorem maximal_le_support (j : Fin (n + 1)) : maximalCone n j ≤ supportCone n := by
  change Submodule.span (Nonneg ℝ) (Set.range _) ≤ _
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  cases k with
  | inl k => exact baseRay_mem_support n k.val
  | inr k => exact vertical_mem_support n

/-- [source] CLS2011 [locator] Example 7.3.2 and Exercise 7.3.2(a).
[relation] the exact face fan and the exact set of primitive rays.
[status] structure definition [scope] set equality avoids counting the repeated ray twice when n=0. -/
structure Data where
  fan : FiniteRationalFan (n + 1)
  cones_iff : ∀ C, C ∈ fan.cones ↔ ∃ j, C.IsFaceOf (maximalCone n j)
  rays : RayEnumeration fan
  ray_set : Set.range rays.vector = insert (vertical n) (Set.range (baseRay n))

/-- [source] CLS2011 [locator] the tautological fan in Example 7.3.2.
[relation] the concrete fan and its primitive-ray enumeration exist.
[status] statement; unproved [scope] includes all natural n, without a hidden positive-dimensional hypothesis. -/
def existenceStatement : Prop := Nonempty (Data n)

/-- [source] CLS2011 [locator] the support is smooth and of dimension n+1, Example 7.3.2.
[relation] exact support equality, smoothness and full linear span of the constructed cone.
[status] statement; unproved [scope] strong convexity has already been proved from its inequalities. -/
def supportStatement (A : Data n) : Prop :=
  Toric.PolytopeSupportStatements.fanSupport A.fan = (supportCone n : Set (RealSpace (n + 1))) ∧
  Toric.ConeFaceStatements.SmoothLatticeCone (supportCone n) ∧
  Submodule.span ℝ (supportCone n : Set (RealSpace (n + 1))) = ⊤

/-- [source] CLS2011 [locator] the original affine toric map to U_P in Example 7.3.2.
[relation] every fan cone is contained in the explicit affine support cone.
[status] proved [scope] gives the actual identity-lattice map its required cone compatibility. -/
theorem cone_le_support (A : Data n) (σ : ConeIndex A.fan) : σ.val ≤ supportCone n := by
  obtain ⟨j, hj⟩ := (A.cones_iff σ.val).mp σ.property
  exact hj.le.trans (maximal_le_support n j)

end Toric.FullBook.TautologicalFan
