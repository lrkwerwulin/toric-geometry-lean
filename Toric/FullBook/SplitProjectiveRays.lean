module

public import Toric.FullBook.ProjectiveBundleCones
public import Mathlib.LinearAlgebra.Pi

/-! # The integral rays of the split projective bundles in CLS 7.3.5 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric
open scoped BigOperators

namespace Toric.FullBook.SplitProjectiveRays

variable (s r : ℕ) (a : Fin r → ℤ)

/-- [source] CLS2011 [locator] Example 7.3.5, the sequence of twisting integers.
[relation] the displayed hypotheses 0 <= a_1 <= ... <= a_r.
[status] definition [scope] indices in Lean start at zero, corresponding to a_1 in the book. -/
def Admissible : Prop := 0 < s ∧ 0 < r ∧ (∀ i, 0 ≤ a i) ∧ Monotone a

/-- [source] CLS2011 [locator] Example 7.3.5, v_0 and v_j.
[relation] lift u_0 by the twisting vector and lift every other base ray by zero.
[status] construction [scope] uses the actual quotient-lattice projective rays. -/
def baseRay (j : Fin (s + 1)) : Lattice (s + r) :=
  BlockLattice.pack (ProjectiveFiberLattice.ray s j) (if j = 0 then a else 0)

/-- [source] CLS2011 [locator] Example 7.3.5, e_0,...,e_r.
[relation] the original rank-r quotient rays included in the fiber block.
[status] construction [scope] e_0 sums r basis vectors; the raw TeX upper bound s is recorded separately as a contextual index error. -/
def fiberRay (i : Fin (r + 1)) : Lattice (s + r) :=
  BlockLattice.pack 0 (ProjectiveFiberLattice.ray r i)

/-- [source] CLS2011 [locator] Example 7.3.5, all s+r+2 rays.
[relation] the single indexed family retaining base/fiber labels.
[status] construction [scope] no assertion of primitivity or distinctness is assumed here. -/
def ray : Fin (s + 1) ⊕ Fin (r + 1) → Lattice (s + r) :=
  Sum.elim (baseRay s r a) (fiberRay s r)

/-- [source] CLS2011 [locator] Example 7.3.5, v_0=u_0+sum a_i e_i.
[relation] the exceptional base ray has the stated two coordinate blocks.
[status] proved [scope] all twisting integers are permitted in this identity. -/
theorem baseRay_zero : baseRay s r a 0 = BlockLattice.pack (fun _ => -1) a := by
  simp [baseRay, ProjectiveFiberLattice.ray_zero]

/-- [source] CLS2011 [locator] Example 7.3.5, v_j=u_j for j>0.
[relation] the nonexceptional base rays are standard base vectors.
[status] proved [scope] successor indexing matches the book's j=1,...,s. -/
theorem baseRay_succ (j : Fin s) :
    baseRay s r a j.succ = BlockLattice.pack (Pi.single j 1) 0 := by
  simp [baseRay, ProjectiveFiberLattice.ray_succ]

/-- [source] CLS2011 [locator] Example 7.3.5, e_0=-sum e_i.
[relation] every fiber coordinate of e_0 is -1, and every base coordinate is zero.
[status] proved [scope] the fiber dimension is r independently of s. -/
theorem fiberRay_zero : fiberRay s r 0 = BlockLattice.pack 0 (fun _ => -1) := by
  simp [fiberRay, ProjectiveFiberLattice.ray_zero]

/-- [source] CLS2011 [locator] Example 7.3.5, the positive-index fiber rays.
[relation] e_(i+1) is the ith standard fiber vector.
[status] proved [scope] retains the base-first coordinate ordering. -/
theorem fiberRay_succ (i : Fin r) :
    fiberRay s r i.succ = BlockLattice.pack 0 (Pi.single i 1) := by
  simp [fiberRay, ProjectiveFiberLattice.ray_succ]

/-- [source] CLS2011 [locator] the second bullet in Example 7.3.5.
[relation] the sum of all projective fiber rays is zero.
[status] proved [scope] equality in the actual integral lattice. -/
theorem sum_fiberRay : ∑ i, fiberRay s r i = 0 := by
  ext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp [fiberRay, BlockLattice.pack]
  · simp [Fin.sum_univ_succ, fiberRay_zero, fiberRay_succ, BlockLattice.pack,
      Pi.single_apply]

/-- [source] CLS2011 [locator] the third bullet in Example 7.3.5.
[relation] the sum of the lifted base rays is exactly the twisting vector in the fiber.
[status] proved [scope] no positivity or ordering assumption is needed for this identity. -/
theorem sum_baseRay : ∑ j, baseRay s r a j = BlockLattice.pack 0 a := by
  ext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp [Fin.sum_univ_succ, baseRay_zero, baseRay_succ, BlockLattice.pack,
      Pi.single_apply]
  · simp [Fin.sum_univ_succ, baseRay_zero, baseRay_succ, BlockLattice.pack]

/-- [source] CLS2011 [locator] the right-hand side of the third bullet in Example 7.3.5.
[relation] the twisting vector is the stated integral linear combination of fiber basis rays.
[status] proved [scope] scalar multiplication and equality are in the actual product lattice. -/
theorem weighted_fiber_sum :
    ∑ i : Fin r, a i • fiberRay s r i.succ = BlockLattice.pack 0 a := by
  ext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp [fiberRay_succ, BlockLattice.pack]
  · simp [fiberRay_succ, BlockLattice.pack, Pi.single_apply]

/-- [source] CLS2011 [locator] the third displayed ray relation in Example 7.3.5.
[relation] v_0+...+v_s equals a_1 e_1+...+a_r e_r.
[status] proved [scope] combines the original ray families, without replacing them by unrelated coordinates. -/
theorem base_relation :
    ∑ j, baseRay s r a j = ∑ i : Fin r, a i • fiberRay s r i.succ := by
  rw [sum_baseRay, weighted_fiber_sum]

/-- [source] CLS2011 [locator] the first bullet in Example 7.3.5.
[relation] the actual standard integral basis reindexed by the two coordinate blocks.
[status] construction [scope] the following comparison fixes its relation with the specified rays. -/
def coordinateBasis : Module.Basis (Fin s ⊕ Fin r) ℤ (Lattice (s + r)) :=
  (Pi.basisFun ℤ (Fin (s + r))).reindex finSumFinEquiv.symm

/-- [source] CLS2011 [locator] the first bullet in Example 7.3.5.
[relation] this basis is precisely v_1,...,v_s,e_1,...,e_r in their displayed order.
[status] statement; unproved [scope] not a bare assertion that an unrelated basis exists. -/
def basisFormulaStatement : Prop := ∀ k,
  coordinateBasis s r k = Sum.elim (fun j : Fin s => baseRay s r a j.succ)
    (fun i : Fin r => fiberRay s r i.succ) k

/-- [source] CLS2011 [locator] Example 7.3.5, the displayed maximal cones.
[relation] the nonnegative hull of every ray except one base ray and one fiber ray.
[status] construction [scope] uses the sum of the two displayed generator families in the fixed product lattice. -/
def maximalCone (j : Fin (s + 1)) (i : Fin (r + 1)) : Cone (s + r) :=
  coneOf (Sum.elim (fun k : {k : Fin (s + 1) // k ≠ j} => baseRay s r a k.val)
    (fun k : {k : Fin (r + 1) // k ≠ i} => fiberRay s r k.val))

/-- [source] CLS2011 [locator] rationality of the displayed split projective-bundle cones.
[relation] every maximal generator cone is rational polyhedral.
[status] proved [scope] follows from the finite integral generator family. -/
theorem maximalCone_rational (j : Fin (s + 1)) (i : Fin (r + 1)) :
    RationalPolyhedral (maximalCone s r a j i) :=
  ProjectiveBundleCones.rational_coneOf _

end Toric.FullBook.SplitProjectiveRays
