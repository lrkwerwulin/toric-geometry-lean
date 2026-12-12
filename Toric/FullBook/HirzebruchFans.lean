module

public import Toric.FullBook.HirzebruchBundles
public import Toric.FullBook.SmoothWallIntersections

/-! # Original Hirzebruch labels, integral relations and wall geometry -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ConeFaceStatements
open scoped BigOperators Classical

namespace Toric.FullBook.HirzebruchFans

variable (r : ℕ)

/-- [source] CLS2011 [locator] original rays in Examples 4.1.8, 6.1.16 and 6.4.6.
[relation] ORIGINAL ordered rays u_1=(-1,r),u_2=(0,1),u_3=(1,0),u_4=(0,-1), with Lean labels 0,1,2,3.
[status] construction [scope] includes r=0, explicitly present as H_0 in Example 3.1.16. -/
def ray : Fin 4 → Lattice 2 := ![![-1, (r : ℤ)], ![0, 1], ![1, 0], ![0, -1]]

/-- [source] CLS2011 [locator] the four original rays versus the split-bundle labels in Examples 6.4.6 and 7.3.4--5.
[relation] ORIGINAL labels are base0,fiber1,base1,fiber0 in the already constructed split projective fan.
[status] proved construction [scope] a genuine exhaustive bijection, not a choice of four unrelated rays. -/
def labelEquiv : Fin 4 ≃ (Fin 2 ⊕ Fin 2) where
  toFun := ![Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0]
  invFun := Sum.elim (fun i => if i = 0 then 0 else 2) (fun i => if i = 0 then 3 else 1)
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by rcases i with i | i <;> fin_cases i <;> rfl

/-- [source] CLS2011 [locator] the ORIGINAL fan of H_r, Examples 3.1.16, 6.1.16 and 7.3.4.
[relation] the SAME native exact split fan with base and fiber rank one and twist r.
[status] construction [scope] all faces and actual primitive rays are fixed by the original native fan data; no abstract surface replaces the fan scheme. -/
abbrev Data := SplitProjectiveFans.Data 1 1 (HirzebruchBundles.twists (r : ℤ))

/-- [source] CLS2011 [locator] the nonnegative twist domain of the original H_r family.
[relation] EVERY original natural r satisfies the exact native rank-one split-bundle admissibility predicate.
[status] proved [scope] retains r=0 without silently switching to positive naturals. -/
theorem admissible : SplitProjectiveRays.Admissible 1 1 (HirzebruchBundles.twists (r : ℤ)) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro i
    exact Nat.cast_nonneg r
  · intro i j hij
    exact le_refl (r : ℤ)

/-- [source] CLS2011 [locator] existence of the original H_r fan, Examples 3.1.16 and 7.3.4--5.
[relation] every original natural r gives the exact native rank-one split fan.
[status] statement; unproved [scope] actual fan/ray existence remains a conclusion, not a parameter certificate. -/
def existenceStatement : Prop := Nonempty (Data r)

variable (A : Data r)

/-- [source] CLS2011 [locator] original u_i labels in Examples 6.1.16, 6.3.23 and 6.4.6.
[relation] the exact ORIGINAL enumerated index for each book ray label.
[status] construction [scope] uses BOTH original exhaustive bijections. -/
def rayIndex (i : Fin 4) : Fin A.rays.count := A.index.symm (labelEquiv i)

/-- [source] CLS2011 [locator] original u_i versus the native split-fan rays of Example 7.3.4.
[relation] the original label map identifies EVERY original enumerated ray with the EXACT displayed integer vector.
[status] proved [scope] no unspecified lattice automorphism or ray permutation is used. -/
theorem rayIndex_vector (i : Fin 4) : A.rays.vector (rayIndex r A i) = ray r i := by
  rw [A.ray_formula]
  simp only [rayIndex, A.index.apply_symm_apply]
  fin_cases i <;> ext k <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  all_goals
    fin_cases j; norm_num [labelEquiv, ray, SplitProjectiveRays.ray, SplitProjectiveRays.baseRay,
        SplitProjectiveRays.fiberRay, HirzebruchBundles.twists, ProjectiveFiberLattice.ray,
        ProjectiveFiberLattice.projection, ProjectiveFiberLattice.difference, BlockLattice.pack,
        Fin.addCases, Pi.single_apply, Fin.succ]

/-- [source] CLS2011 [locator] cyclic wall order of the original four rays in Example 6.4.6.
[relation] the previous original ray in the original clockwise four-cycle.
[status] construction [scope] finite labels are explicit even at the wrap-around wall. -/
def previous : Fin 4 → Fin 4 := ![3, 0, 1, 2]

/-- [source] CLS2011 [locator] cyclic wall order of the original four rays in Example 6.4.6.
[relation] the next original ray in the original clockwise four-cycle.
[status] construction [scope] no ray is lost at the wrap-around wall. -/
def next : Fin 4 → Fin 4 := ![1, 2, 3, 0]

/-- [source] CLS2011 [locator] the original adjacent maximal cones of H_r.
[relation] the ACTUAL original nonnegative hull of two adjacent displayed primitive vectors.
[status] construction [scope] no cone geometry or smoothness is defined through intersection values. -/
def adjacentCone (i j : Fin 4) : Cone 2 :=
  coneOf (fun k : Fin 2 => if k = 0 then ray r i else ray r j)

/-- [source] CLS2011 [locator] tau_i=Cone(u_i) and its two adjacent ORIGINAL full cones, Examples 6.3.23 and 6.4.6.
[relation] FOUR actual original fan walls with exactly the displayed ORIGINAL face/left/right cones.
[status] structure definition [scope] wall existence is a conclusion, and no curve, numerical class or intersection coefficient is a field. -/
structure Walls where
  wall : Fin 4 → ToricWalls.Wall A.fan
  faceEq : ∀ i, (wall i).face.val = rayOf (ray r i)
  leftEq : ∀ i, (wall i).left.val = adjacentCone r (previous i) i
  rightEq : ∀ i, (wall i).right.val = adjacentCone r i (next i)

/-- [source] CLS2011 [locator] the original smooth complete H_r fan and its four walls.
[relation] the EXACT original native fan is smooth, complete, and has the four prescribed actual walls.
[status] statement; unproved [scope] all original wall existence and geometry are conclusions for every natural r including zero. -/
def geometryStatement : Prop := IsSmooth A.fan ∧ IsComplete A.fan ∧ Nonempty (Walls r A)

/-- [source] CLS2011 [locator] original smooth wall coefficients in Example 6.4.6.
[relation] the ORIGINAL shared-ray coefficients (0,-r,0,r) with opposite coefficients ONE.
[status] construction [scope] equality with actual self-intersection is a separate geometric target. -/
def diagonal : Fin 4 → ℤ := ![0, -(r : ℤ), 0, (r : ℤ)]

/-- [source] CLS2011 [locator] the four exact integral wall relations of Example 6.4.6.
[relation] original previous ray plus ORIGINAL shared coefficient times original wall ray plus original next ray is ZERO.
[status] proved [scope] the source harmless zero coefficient on u_3 in the u_1 wall is represented on its actual shared u_1 ray; both zero terms are identical. -/
theorem wall_relation (i : Fin 4) :
    ray r (previous i) + diagonal r i • ray r i + ray r (next i) = 0 := by
  fin_cases i <;> ext k <;> fin_cases k <;> simp [ray, previous, next, diagonal]

end Toric.FullBook.HirzebruchFans
