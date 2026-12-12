module
public import Toric.ProjectiveLineSYZStatements

/-!
# Checked projective-line coordinate laws

The homogeneous moment formula is evaluated on the actual complex
projective quotient. Its invariance under nonzero scalar multiplication is
proved, then used to remove all dependence on the chosen representative.
The formula agrees with the previously constructed boundary-complement
projection, extends continuously to P^1(C), takes values 0 and L at the two
specified boundary points, and has image exactly [0,L] for L>0.
Continuity is proved through the actual quotient-map criterion. The projective
point topology is not identified here with a Proj scheme or its analytification;
no anticanonical-bundle comparison is inferred from the boundary names.
-/

@[expose] public noncomputable section
open Complex Topology Toric.ProjectiveLineGeometryStatements
open Toric.ProjectiveLineFibrationStatements Toric.ProjectiveLineSYZStatements
open scoped LinearAlgebra.Projectivization
namespace Toric.ProjectiveLineCompactificationProofs

/-- The sum of coordinate squared norms is positive on every nonzero homogeneous vector.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2L
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, exists_smul_eq_mk_rep and mk_rep; Mathlib/Topology/Algebra/Projectivization.lean, Projectivization.continuous_iff.
[relation] actual quotient representatives and quotient-topology continuity criterion
[status] proved; checked construction or support theorem.
[scope] This is the actual complex projective point quotient and its existing boundary complement. The formula uses [x:1], so X0 is in the numerator. The separate Proj scheme, its analytification and its anticanonical sheaf are not identified by this proof.
-/
theorem homogeneousDenominator_pos (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    0 < ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  have h : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! hh
    apply hv
    ext i
    fin_cases i <;> simp_all
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h))

/-- The homogeneous moment expression is invariant under nonzero scalar rescaling.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2L
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, exists_smul_eq_mk_rep and mk_rep; Mathlib/Topology/Algebra/Projectivization.lean, Projectivization.continuous_iff.
[relation] actual quotient representatives and quotient-topology continuity criterion
[status] proved; checked construction or support theorem.
[scope] This is the actual complex projective point quotient and its existing boundary complement. The formula uses [x:1], so X0 is in the numerator. The separate Proj scheme, its analytification and its anticanonical sheaf are not identified by this proof.
-/
theorem homogeneousMomentScaling (L : ℝ) : homogeneousMomentScalingStatement L := by
  intro a v _
  have ha : ‖(a : ℂ)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (Units.ne_zero a))
  simp only [norm_mul, mul_pow]
  rw [← mul_add, mul_left_comm L, mul_div_mul_left _ _ ha]

/-- The actual projective representative choice gives the displayed expression on any nonzero vector.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2L
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, exists_smul_eq_mk_rep and mk_rep; Mathlib/Topology/Algebra/Projectivization.lean, Projectivization.continuous_iff.
[relation] actual quotient representatives and quotient-topology continuity criterion
[status] proved; checked construction or support theorem.
[scope] This is the actual complex projective point quotient and its existing boundary complement. The formula uses [x:1], so X0 is in the numerator. The separate Proj scheme, its analytification and its anticanonical sheaf are not identified by this proof.
-/
theorem homogeneousMoment_mk (L : ℝ) (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    homogeneousMoment L (Projectivization.mk ℂ v hv) =
      L * ‖v 0‖ ^ 2 / (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  unfold homogeneousMoment
  rw [← ha]
  exact homogeneousMomentScaling L a v hv

/-- The two specified projective boundary points have moment values 0 and L.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2L
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, exists_smul_eq_mk_rep and mk_rep; Mathlib/Topology/Algebra/Projectivization.lean, Projectivization.continuous_iff.
[relation] actual quotient representatives and quotient-topology continuity criterion
[status] proved; checked construction or support theorem.
[scope] This is the actual complex projective point quotient and its existing boundary complement. The formula uses [x:1], so X0 is in the numerator. The separate Proj scheme, its analytification and its anticanonical sheaf are not identified by this proof.
-/
theorem boundaryMomentValues (L : ℝ) : boundaryMomentValuesStatement L := by
  constructor
  · simp [zeroPoint, homogeneousMoment_mk]
  · simp [infinityPoint, homogeneousMoment_mk]

/-- The homogeneous moment formula restricts to the actual affine-coordinate moment function.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2L
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, exists_smul_eq_mk_rep and mk_rep; Mathlib/Topology/Algebra/Projectivization.lean, Projectivization.continuous_iff.
[relation] actual quotient representatives and quotient-topology continuity criterion
[status] proved; checked construction or support theorem.
[scope] This is the actual complex projective point quotient and its existing boundary complement. The formula uses [x:1], so X0 is in the numerator. The separate Proj scheme, its analytification and its anticanonical sheaf are not identified by this proof.
-/
theorem homogeneousMoment_affineInclusion (L : ℝ) (x : ℂ) :
    homogeneousMoment L (affineInclusion x) = L * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) := by
  simp [affineInclusion, homogeneousMoment_mk, add_comm]

/-- The constructed boundary-complement projection agrees with the homogeneous formula.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2L
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, exists_smul_eq_mk_rep and mk_rep; Mathlib/Topology/Algebra/Projectivization.lean, Projectivization.continuous_iff.
[relation] actual quotient representatives and quotient-topology continuity criterion
[status] proved; checked construction or support theorem.
[scope] This is the actual complex projective point quotient and its existing boundary complement. The formula uses [x:1], so X0 is in the numerator. The separate Proj scheme, its analytification and its anticanonical sheaf are not identified by this proof.
-/
theorem projectionHomogeneousFormula (L : ℝ) (hL : 0 < L) :
    projectionHomogeneousFormulaStatement L hL := by
  intro p
  obtain ⟨x, rfl⟩ := torusComplementHomeomorph.surjective p
  unfold projectiveProjection
  rw [torusComplementHomeomorph.symm_apply_apply]
  change momentValue L x = homogeneousMoment L (affineInclusion (x : ℂ))
  rw [homogeneousMoment_affineInclusion]
  rfl

/-- The homogeneous moment map is continuous for the actual projective quotient topology.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2L
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, exists_smul_eq_mk_rep and mk_rep; Mathlib/Topology/Algebra/Projectivization.lean, Projectivization.continuous_iff.
[relation] actual quotient representatives and quotient-topology continuity criterion
[status] proved; checked construction or support theorem.
[scope] This is the actual complex projective point quotient and its existing boundary complement. The formula uses [x:1], so X0 is in the numerator. The separate Proj scheme, its analytification and its anticanonical sheaf are not identified by this proof.
-/
theorem homogeneousMomentContinuous (L : ℝ) : homogeneousMomentContinuousStatement L := by
  apply Projectivization.continuous_iff.mpr
  change Continuous (fun v : {v : Fin 2 → ℂ // v ≠ 0} =>
    homogeneousMoment L (Projectivization.mk ℂ v.val v.property))
  simp_rw [homogeneousMoment_mk]
  have h0 : Continuous (fun v : {v : Fin 2 → ℂ // v ≠ 0} => ‖v.val 0‖ ^ 2) :=
    ((continuous_apply 0).comp continuous_subtype_val).norm.pow 2
  have h1 : Continuous (fun v : {v : Fin 2 → ℂ // v ≠ 0} => ‖v.val 1‖ ^ 2) :=
    ((continuous_apply 1).comp continuous_subtype_val).norm.pow 2
  exact (continuous_const.mul h0).div (h0.add h1)
    (fun v => ne_of_gt (homogeneousDenominator_pos v.val v.property))

/-- For L positive every projective moment value lies in the closed interval [0,L].

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2L
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, exists_smul_eq_mk_rep and mk_rep; Mathlib/Topology/Algebra/Projectivization.lean, Projectivization.continuous_iff.
[relation] actual quotient representatives and quotient-topology continuity criterion
[status] proved; checked construction or support theorem.
[scope] This is the actual complex projective point quotient and its existing boundary complement. The formula uses [x:1], so X0 is in the numerator. The separate Proj scheme, its analytification and its anticanonical sheaf are not identified by this proof.
-/
theorem homogeneousMoment_mem (L : ℝ) (hL : 0 < L) (p : ComplexProjectiveLine) :
    homogeneousMoment L p ∈ Set.Icc 0 L := by
  have hd := homogeneousDenominator_pos p.rep p.rep_ne_zero
  constructor
  · exact div_nonneg (mul_nonneg (le_of_lt hL) (sq_nonneg _)) (le_of_lt hd)
  · change L * ‖p.rep 0‖ ^ 2 / (‖p.rep 0‖ ^ 2 + ‖p.rep 1‖ ^ 2) ≤ L
    apply (div_le_iff₀ hd).mpr
    nlinarith [sq_nonneg ‖p.rep 1‖]

/-- For L positive the image of the actual projective moment map is exactly [0,L].

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2L
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Projectivization/Basic.lean, exists_smul_eq_mk_rep and mk_rep; Mathlib/Topology/Algebra/Projectivization.lean, Projectivization.continuous_iff.
[relation] actual quotient representatives and quotient-topology continuity criterion
[status] proved; checked construction or support theorem.
[scope] This is the actual complex projective point quotient and its existing boundary complement. The formula uses [x:1], so X0 is in the numerator. The separate Proj scheme, its analytification and its anticanonical sheaf are not identified by this proof.
-/
theorem compactifiedMomentRange (L : ℝ) (hL : 0 < L) :
    compactifiedMomentRangeStatement L hL := by
  apply Set.Subset.antisymm
  · rintro t ⟨p,rfl⟩
    exact homogeneousMoment_mem L hL p
  · intro t ht
    by_cases h0 : t = 0
    · exact ⟨zeroPoint, (boundaryMomentValues L).1.trans h0.symm⟩
    by_cases h1 : t = L
    · exact ⟨infinityPoint, (boundaryMomentValues L).2.trans h1.symm⟩
    let b : MomentBase L := ⟨t, lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩
    refine ⟨(projectivePoint L b 1).val, ?_⟩
    rw [← projectionHomogeneousFormula L hL]
    exact congrArg Subtype.val (projectiveProjection_point L hL b 1)

end Toric.ProjectiveLineCompactificationProofs
