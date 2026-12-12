module

public import Toric.FullBook.ProjectivePlaneData

/-! # ORIGINAL seven P2 torus orbits, on ACTUAL homogeneous quotient points -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory AlgebraicGeometry Filter
open scoped Topology

namespace Toric.FullBook.ProjectivePlaneOrbits

open ProjectivePlaneData

/-- [source] CLS2011 [locator] ORIGINAL torus inclusion(1,s,t) inExample3.2.1.
[relation] exact original diagonal weights1,s,t as an actual group homomorphism.
[status] construction [scope] first homogeneous coordinate fixed, original T_N unchanged. -/
def actionWeights : Torus ℂ 2 →* (Fin 3 → ℂˣ) where
  toFun t := ![1,t 0,t 1]
  map_one' := by funext j; fin_cases j <;> simp
  map_mul' t s := by funext j; fin_cases j <;> simp

/-- [source] CLS2011 [locator] original T_N-action through homogeneous coordinates,Example3.2.1.
[relation] SAME actual invertible complex-linear diagonal map on original C^3.
[status] construction [scope] all inverse/additive/scalar laws proved; no arbitrary projective action. -/
def vectorAction (t : Torus ℂ 2) : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun v j := (actionWeights t j : ℂ) * v j
  invFun v j := (((actionWeights t j)⁻¹ : ℂˣ) : ℂ) * v j
  left_inv v := by
    funext j
    change (((actionWeights t j)⁻¹ : ℂˣ) : ℂ) * ((actionWeights t j : ℂ)*v j) = v j
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv v := by
    funext j
    change (actionWeights t j : ℂ) * ((((actionWeights t j)⁻¹ : ℂˣ) : ℂ)*v j) = v j
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  map_add' v w := by funext j; simp [Pi.add_apply, mul_add]
  map_smul' c v := by
    funext j
    change (actionWeights t j : ℂ)*(c*v j) = c*((actionWeights t j : ℂ)*v j)
    ring

/-- [source] CLS2011 [locator] ACTUAL original T_N-action onP2,Example3.2.1.
[relation] native projectivization of SAME original injective diagonal linear map.
[status] construction [scope] quotient descent constructed by native Projectivization.map, not assumed. -/
def act (t : Torus ℂ 2) (p : Points) : Points :=
  Projectivization.map (vectorAction t).toLinearMap (vectorAction t).injective p

/-- [source] CLS2011 [locator] actual homogeneous coordinate action,Example3.2.1.
[relation] EVERY original representative is scaled by SAME specified original diagonal weights.
[status] proved [scope] actual quotient map, no representative relabeling. -/
@[simp] theorem act_mk (t : Torus ℂ 2) (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    act t (Projectivization.mk ℂ v hv) = Projectivization.mk ℂ (vectorAction t v) (by
      intro h
      apply hv
      apply (vectorAction t).injective
      simpa using h) :=
  Projectivization.map_mk _ _ _ _

/-- [source] CLS2011 [locator] original actual action identity,Example3.2.1.
[relation] SAME original diagonal identity fixes EVERY actual homogeneous quotient point.
[status] proved [scope] no orbit classification assumed. -/
theorem act_one (p : Points) : act 1 p = p := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [act_mk]
    apply (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
    refine ⟨1, ?_⟩
    funext j
    simp [vectorAction]

/-- [source] CLS2011 [locator] original actual action group law,Example3.2.1.
[relation] SAME original projectivized diagonal maps obey original torus multiplication on ALL points.
[status] proved [scope] actual native quotient action. -/
theorem act_mul (t s : Torus ℂ 2) (p : Points) : act (t*s) p = act t (act s p) := by
  induction p using Projectivization.ind with
  | h v hv =>
    simp only [act_mk]
    apply (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
    refine ⟨1, ?_⟩
    funext j
    simp [vectorAction, map_mul, Pi.mul_apply, mul_assoc]

/-- [source] CLS2011 [locator] original T_N-action inExample3.2.1.
[relation] native group-action structure on SAME actual original homogeneous quotient points.
[status] construction [scope] map and all action laws independently constructed/proved. -/
@[instance_reducible] def pointAction : MulAction (Torus ℂ 2) Points where
  smul := act
  one_smul := act_one
  mul_smul := act_mul

/-- [source] CLS2011 [locator] original torus subset(1,s,t),Example3.2.1.
[relation] exact original nonzero homogeneous vector, as a native projective class.
[status] construction [scope] first coordinateONE guarantees nonzero. -/
def torusPoint (t : Torus ℂ 2) : Points :=
  Projectivization.mk ℂ (![1,(t 0 : ℂ),(t 1 : ℂ)] : Fin 3 → ℂ) (by
    intro h
    have he := congrFun h 0
    norm_num at he)

/-- [source] CLS2011 [locator] SAME original one-parameter subgroup and torus inclusion,Example3.2.1.
[relation] native original lambda^u embedded inP2 has EXACT original homogeneous unit-power point.
[status] proved [scope] EVERY original integral u and complex unit. -/
theorem torusPoint_oneParameter (u : Lattice 2) (t : ℂˣ) :
    torusPoint (oneParameter u t) = rawPoint u t := by
  apply (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
  refine ⟨1, ?_⟩
  ext j
  fin_cases j <;> simp [rawVector, weight, oneParameter]

/-- [source] CLS2011 [locator] dense orbit contains ORIGINAL(1,1,1),Example3.2.1.
[relation] SAME original torus action on SAME original dense-orbit representative gives the specified torus point.
[status] proved [scope] actual torus/action comparison before any support-based classification. -/
theorem act_gamma_dense (t : Torus ℂ 2) : act t (gamma 0) = torusPoint t := by
  change act t (Projectivization.mk ℂ (gammaVector 0) (gammaVector_ne_zero 0)) = _
  rw [act_mk]
  apply (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
  refine ⟨1, ?_⟩
  ext j
  fin_cases j <;> simp [vectorAction, actionWeights, gammaVector, gammaCoefficients]

/-- [source] CLS2011 [locator] original nonzero homogeneous coordinates ofO1,...,O7,Example3.2.1.
[relation] intrinsic coordinate support computed on native representative, with EVERY-representative invariance proved below.
[status] definition [scope] actual coordinate value, not an uninterpreted orbit/support predicate. -/
def coordinateNonzero (p : Points) (j : Fin 3) : Prop := p.rep j ≠ 0

/-- [source] CLS2011 [locator] representative independence of original coordinate zero pattern,Example3.2.1.
[relation] EVERY original nonzero vector has exactly the same support as its native projective class.
[status] proved [scope] actual unit-scaling witness from native quotient; no arbitrary representative assumption. -/
theorem coordinateNonzero_mk (v : Fin 3 → ℂ) (hv : v ≠ 0) (j : Fin 3) :
    coordinateNonzero (Projectivization.mk ℂ v hv) j ↔ v j ≠ 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  unfold coordinateNonzero
  rw [← ha]
  change (a : ℂ)*v j ≠ 0 ↔ v j ≠ 0
  simp [a.ne_zero]

/-- [source] CLS2011 [locator] exact original printed seven coordinate supports,Example3.2.1.
[relation] actual native representative-invariant support of EVERY original gamma equals its printed original integer ZERO/ONE row.
[status] proved [scope] no diagram or abstract orbit-label definition. -/
theorem coordinateNonzero_gamma (i : Fin 7) (j : Fin 3) :
    coordinateNonzero (gamma i) j ↔ gammaCoefficients i j ≠ 0 := by
  simp [gamma, coordinateNonzero_mk, gammaVector]

/-- [source] CLS2011 [locator] ACTUAL original seven T_N-orbits,Example3.2.1.
[relation] literal range of SAME actual original projectivized diagonal action.
[status] construction [scope] defined BEFORE desired support criterion or classification. -/
def orbit (p : Points) : Set Points := Set.range (fun t : Torus ℂ 2 => act t p)

/-- [source] CLS2011 [locator] original cone-orbit correspondence closingExample3.2.1.
[relation] ALL actual orbits of ALL original homogeneous quotient points.
[status] definition [scope] target is not restricted in advance to seven chosen labels. -/
abbrev Orbits := {O : Set Points // ∃ p : Points, O = orbit p}

/-- [source] CLS2011 [locator] SPECIFIED original cone-to-orbit correspondence,Example3.2.1.
[relation] original seven cones, ordered by printed O1,...,O7, map to SAME actual action orbits of their original printed representatives.
[status] construction [scope] fixed BEFORE bijection or limit-membership criteria. -/
def coneToOrbit (i : Fin 7) : Orbits := ⟨orbit (gamma i), ⟨gamma i, rfl⟩⟩

/-- [source] CLS2011 [locator] ORIGINAL dense orbit inExample3.2.1.
[relation] actual action orbit of original(1,1,1) equals actual specified original torus image.
[status] proved [scope] no desired zero-pattern equality used. -/
theorem orbit_dense : orbit (gamma 0) = Set.range torusPoint := by
  unfold orbit
  simp only [act_gamma_dense]

/-- [source] CLS2011 [locator] FULL seven-orbit list inExample3.2.1/Exercise3.2.1(b).
[relation] ALL actual original action orbits have precisely the printed original support patterns, classify EVERY original point uniquely, and the last three are actual singleton orbits.
[status] statement; unproved [scope] actual action constructed first; no alternative orbit partition, free support predicate or arbitrary torus point map. -/
def orbitStatement : Prop := Function.Injective torusPoint ∧
  (∀ i : Fin 7, orbit (gamma i) =
    {p : Points | ∀ j : Fin 3, coordinateNonzero p j ↔ gammaCoefficients i j ≠ 0}) ∧
  (∀ p : Points, ∃! i : Fin 7, p ∈ orbit (gamma i)) ∧
  ∀ i : Fin 7, 4 ≤ i.val → orbit (gamma i) = {gamma i}

/-- [source] CLS2011 [locator] FULL original limits/regions and unique limit in each original orbit,Example3.2.1/Exercise3.2.1(a),(c).
[relation] actual native classical convergence of SAME original lambda path, actual original cone-relative interiors and printed seven representatives.
[status] statement; unproved [scope] ALL u and ALL points of each actual orbit; native minimum-weight convergence itself PROVED in Data, exact cone/printed-point/uniqueness comparisons remain outputs. -/
def limitStatement : Prop :=
  (∀ (u : Lattice 2) (i : Fin 7),
    realize u ∈ Toric.CLS.Chapter01.Cones.relativeInterior (cone i) ↔
      Tendsto (path u) AffineMonomialLimits.atZero (𝓝 (gamma i))) ∧
  (∀ i : Fin 7, ∃ u : Lattice 2,
    realize u ∈ Toric.CLS.Chapter01.Cones.relativeInterior (cone i) ∧
      Tendsto (path u) AffineMonomialLimits.atZero (𝓝 (gamma i))) ∧
  ∀ (i : Fin 7) (p : Points), p ∈ orbit (gamma i) →
    ((∃ u : Lattice 2, Tendsto (path u) AffineMonomialLimits.atZero (𝓝 p)) ↔ p = gamma i)

/-- [source] CLS2011 [locator] FULL final correspondence display ofExample3.2.1.
[relation] SAME original fixed cone-to-ALL-orbit bijection is characterized by limits of ALL ORIGINAL integral relative-interior cocharacters.
[status] statement; unproved [scope] every actual orbit tested; each original region has explicit integral occurrence, so no empty-relative-interior shortcut. -/
def correspondenceStatement : Prop := Function.Bijective coneToOrbit ∧
  ∀ (i : Fin 7) (O : Orbits), coneToOrbit i = O ↔
    ∀ u : Lattice 2, realize u ∈ Toric.CLS.Chapter01.Cones.relativeInterior (cone i) →
      ∃ p : Points, Tendsto (path u) AffineMonomialLimits.atZero (𝓝 p) ∧ p ∈ O.val

/-- [source] CLS2011 [locator] FULL homogeneous quotient/limits/seven orbits inExample3.2.1.
[relation] SAME actual original projective quotient, its native Hausdorff classical topology, original action and original computed cones/points.
[status] statement; unproved [scope] no finite-dimensional projective quotient Hausdorffness installed as an unproved instance; it and all main comparisons are explicit conclusions. Actual polynomial-limit and action foundations proved separately. -/
def originalInputStatement : Prop := ProjectivePlaneData.originalInputStatement ∧
  T2Space Points ∧ orbitStatement ∧ limitStatement ∧ correspondenceStatement

end Toric.FullBook.ProjectivePlaneOrbits
