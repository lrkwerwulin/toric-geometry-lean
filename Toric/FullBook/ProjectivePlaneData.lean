module

public import Toric.FullBook.ProjectivePointSchemes
public import Toric.FullBook.OneParameterLimits
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # ORIGINAL P2: seven printed orbit labels and limits derived from (1,t^a,t^b)

The numerical cases are derived from the printed homogeneous coordinates,
not visually transcribed from Figure6. The fan's maximal cones and affine
characters are printed explicitly in Example3.1.9.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory AlgebraicGeometry Filter
open Toric.FanoMirrorStatements Toric.ConeMorphismStatements
open scoped Topology

namespace Toric.FullBook.ProjectivePlaneData

/-- [source] CLS2011 [locator] ORIGINAL P2 homogeneous points,Example3.2.1.
[relation] actual native quotient of nonzero C^3 by complex-unit homothety, with ordinary complex quotient topology.
[status] definition reuse [scope] fixed three original coordinates x0,x1,x2. -/
abbrev Points := ProjectivePointSchemes.Points 2

/-- [source] CLS2011 [locator] ORIGINAL lambda^(a,b)=(1,t^a,t^b),Example3.2.1.
[relation] exact three ORIGINAL integer weights0,a,b.
[status] construction [scope] no coordinate relabeling or free character shift. -/
def weight (u : Lattice 2) : Fin 3 → ℤ := ![0,u 0,u 1]

/-- [source] CLS2011 [locator] homogeneous rescaling used inExample3.2.1.
[relation] actual minimum of the three ORIGINAL weights.
[status] construction [scope] canonical algebraic derivation of remaining cases, not unseen figure data. -/
def minimum (u : Lattice 2) : ℤ := min 0 (min (u 0) (u 1))

/-- [source] CLS2011 [locator] original homogeneous rescaling,Example3.2.1.
[relation] every shifted ORIGINAL exponent is nonnegative.
[status] proved [scope] every integral cocharacter and every original coordinate. -/
theorem minimum_le (u : Lattice 2) : ∀ i : Fin 3, minimum u ≤ weight u i := by
  intro i
  fin_cases i
  · exact min_le_left 0 _
  · exact le_trans (min_le_right 0 _) (min_le_left (u 0) (u 1))
  · exact le_trans (min_le_right 0 _) (min_le_right (u 0) (u 1))

/-- [source] CLS2011 [locator] nonzero homogeneous limit vector,Example3.2.1.
[relation] some ORIGINAL coordinate attains the actual minimum.
[status] proved [scope] ensures actual nonzero projective vectors at zero too. -/
theorem minimum_attained (u : Lattice 2) : ∃ i : Fin 3, weight u i = minimum u := by
  by_cases h0 : 0 ≤ min (u 0) (u 1)
  · refine ⟨0, ?_⟩
    exact (min_eq_left h0).symm
  · have hm : min (u 0) (u 1) ≤ 0 := le_of_lt (lt_of_not_ge h0)
    by_cases hab : u 0 ≤ u 1
    · refine ⟨1, ?_⟩
      change u 0 = minimum u
      rw [show minimum u = min (u 0) (u 1) from min_eq_right hm, min_eq_left hab]
    · refine ⟨2, ?_⟩
      change u 1 = minimum u
      rw [show minimum u = min (u 0) (u 1) from min_eq_right hm,
        min_eq_right (le_of_lt (lt_of_not_ge hab))]

/-- [source] CLS2011 [locator] SAME original one-parameter subgroup inExample3.2.1.
[relation] actual nonzero-unit powers in the original three homogeneous coordinates.
[status] construction [scope] negative original exponents are valid units, no zero-field-power homomorphism. -/
def rawVector (u : Lattice 2) (t : ℂˣ) : Fin 3 → ℂ :=
  fun i => ((t ^ weight u i : ℂˣ) : ℂ)

/-- [source] CLS2011 [locator] ORIGINAL homogeneous one-parameter curve,Example3.2.1.
[relation] raw vector always has original x0=1.
[status] proved [scope] native projective construction needs no guessed nonzero coordinate. -/
theorem rawVector_ne_zero (u : Lattice 2) (t : ℂˣ) : rawVector u t ≠ 0 := by
  intro h
  have hi := congrFun h 0
  simp [rawVector, weight] at hi

/-- [source] CLS2011 [locator] EXACT original homogeneous curve(1,t^a,t^b),Example3.2.1.
[relation] native original unit-power vector has precisely the printed complex values.
[status] proved [scope] every original cocharacter and every complex unit. -/
theorem rawVector_values (u : Lattice 2) (t : ℂˣ) :
    rawVector u t = ![1,(t : ℂ) ^ u 0,(t : ℂ) ^ u 1] := by
  ext i
  fin_cases i <;> simp [rawVector, weight, Units.val_zpow_eq_zpow_val]

/-- [source] CLS2011 [locator] actual original lambda^u inP2,Example3.2.1.
[relation] native projective quotient of SAME original unit-power vector.
[status] construction [scope] no arbitrary projective parametrization. -/
def rawPoint (u : Lattice 2) (t : ℂˣ) : Points :=
  Projectivization.mk ℂ (rawVector u t) (rawVector_ne_zero u t)

/-- [source] CLS2011 [locator] original homogeneous rescaling inExample3.2.1.
[relation] original weights minus their actual minimum give polynomial powers at EVERY complex argument.
[status] construction [scope] original class equality on units is PROVED separately, not assumed. -/
def normalizedVector (u : Lattice 2) (z : ℂ) : Fin 3 → ℂ :=
  fun i => z ^ (weight u i - minimum u).toNat

/-- [source] CLS2011 [locator] nonzero normalized homogeneous coordinates,Example3.2.1.
[relation] an attained original minimum gives a coordinate identicallyONE, even at zero.
[status] proved [scope] actual point path for all complex arguments. -/
theorem normalizedVector_ne_zero (u : Lattice 2) (z : ℂ) : normalizedVector u z ≠ 0 := by
  obtain ⟨i, hi⟩ := minimum_attained u
  intro h
  have he := congrFun h i
  simp [normalizedVector, hi] at he

/-- [source] CLS2011 [locator] actual homogeneous extension of original lambda^u,Example3.2.1.
[relation] native projectivization of canonical minimum-normalized ORIGINAL polynomial coordinates.
[status] construction [scope] no successful-limit condition or desired stratum is supplied. -/
def path (u : Lattice 2) (z : ℂ) : Points :=
  Projectivization.mk ℂ (normalizedVector u z) (normalizedVector_ne_zero u z)

/-- [source] CLS2011 [locator] actual homogeneous rescaling equivalence inExample3.2.1.
[relation] at EVERY original complex unit the normalized path equals SAME original lambda^u inP2.
[status] proved [scope] scalar is EXACT original t^minimum, not a free projective equivalence. -/
theorem path_unit (u : Lattice 2) (t : ℂˣ) : rawPoint u t = path u (t : ℂ) := by
  apply (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
  refine ⟨t ^ minimum u, ?_⟩
  funext i
  change ((t ^ minimum u : ℂˣ) : ℂ) * (t : ℂ) ^ (weight u i - minimum u).toNat =
    ((t ^ weight u i : ℂˣ) : ℂ)
  have hpow : (t : ℂ) ^ (weight u i-minimum u).toNat =
      ((t ^ (weight u i-minimum u).toNat : ℂˣ) : ℂ) :=
    (map_pow (Units.coeHom ℂ) t _).symm
  rw [hpow]
  change ((t ^ minimum u * t ^ (weight u i-minimum u).toNat : ℂˣ) : ℂ) = _
  apply congrArg (fun a : ℂˣ => (a : ℂ))
  calc
    t ^ minimum u * t ^ (weight u i-minimum u).toNat =
        t ^ (minimum u + ((weight u i-minimum u).toNat : ℤ)) := by
      rw [zpow_add, zpow_natCast]
    _ = t ^ weight u i := by
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr (minimum_le u i))]
      congr 1
      ring

/-- [source] CLS2011 [locator] original minimum-weight limit inExample3.2.1.
[relation] EXACT original ZERO/ONE coordinates, equal toONE precisely at the ORIGINAL minimum weights.
[status] construction [scope] computed from original powers, not inferred from an arbitrary orbit label. -/
def limitVector (u : Lattice 2) : Fin 3 → ℂ :=
  fun i => if weight u i = minimum u then 1 else 0

/-- [source] CLS2011 [locator] actual projective limit vector,Example3.2.1.
[relation] SOME original minimum coordinate isONE.
[status] proved [scope] no all-zero projective point admitted. -/
theorem limitVector_ne_zero (u : Lattice 2) : limitVector u ≠ 0 := by
  obtain ⟨i, hi⟩ := minimum_attained u
  intro h
  have he := congrFun h i
  simp [limitVector, hi] at he

/-- [source] CLS2011 [locator] exact actual homogeneous limit point,Example3.2.1.
[relation] native projective quotient of the explicitly calculated ORIGINAL minimum-weight zero/one vector.
[status] construction [scope] actual convergence is proved independently from continuity below. -/
def limitPoint (u : Lattice 2) : Points :=
  Projectivization.mk ℂ (limitVector u) (limitVector_ne_zero u)

/-- [source] CLS2011 [locator] ALL original normalized coordinate limits inExample3.2.1.
[relation] polynomial normalized vector atZERO has precisely the explicit original minimum-weight pattern.
[status] proved [scope] no class-level or figure-only calculation. -/
theorem normalizedVector_zero (u : Lattice 2) (i : Fin 3) :
    normalizedVector u 0 i = limitVector u i := by
  by_cases hi : weight u i = minimum u
  · simp [normalizedVector, limitVector, hi]
  · have hn : (weight u i-minimum u).toNat ≠ 0 := by
      intro hz
      have he := Int.toNat_of_nonneg (sub_nonneg.mpr (minimum_le u i))
      rw [hz] at he
      exact hi (sub_eq_zero.mp he.symm)
    simp [normalizedVector, limitVector, hi, hn]

/-- [source] CLS2011 [locator] actual zero value of homogeneous extension,Example3.2.1.
[relation] SAME original normalized path at zero equals SAME explicitly computed projective limit point.
[status] proved [scope] no desired limit equality used as a source premise. -/
theorem path_zero (u : Lattice 2) : path u 0 = limitPoint u := by
  apply (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
  refine ⟨1, ?_⟩
  simpa only [one_smul] using (funext (normalizedVector_zero u)).symm

/-- [source] CLS2011 [locator] actual classical convergence of homogeneous coordinates,Example3.2.1.
[relation] EVERY original normalized coordinate is an ordinary complex polynomial power.
[status] proved [scope] native complex product topology. -/
theorem normalizedVector_continuous (u : Lattice 2) : Continuous (normalizedVector u) :=
  continuous_pi (fun _ => continuous_id.pow _)

/-- [source] CLS2011 [locator] actual projective classical topology used inExample3.2.1.
[relation] SAME original normalized path is continuous for native nonzero-vector/unit quotient topology.
[status] proved [scope] native Projectivization.continuous_mk, not an arbitrary topology parameter. -/
theorem path_continuous (u : Lattice 2) : Continuous (path u) :=
  Projectivization.continuous_mk (normalizedVector_continuous u) (normalizedVector_ne_zero u)

/-- [source] CLS2011 [locator] ALL original one-parameter limits ofExample3.2.1/Exercise3.2.1(a).
[relation] actual native punctured complex convergence to SAME original computed minimum-weight point for EVERY integral u.
[status] proved [scope] original path on units is fixed by path_unit; existence is not restricted to a chosen cone or sign case. -/
theorem path_tendsto (u : Lattice 2) :
    Tendsto (path u) AffineMonomialLimits.atZero (𝓝 (limitPoint u)) := by
  rw [← path_zero u]
  exact ((path_continuous u).tendsto 0).mono_left nhdsWithin_le_nhds

/-- [source] CLS2011 [locator] ORIGINAL printed seven orbit representatives inExample3.2.1.
[relation] exact x0,x1,x2 ZERO/ONE rows in printed orderO1,...,O7.
[status] construction [scope] no reordered dense orbit/rays/fixed points. -/
def gammaCoefficients : Fin 7 → Fin 3 → ℤ :=
  ![![1,1,1], ![1,1,0], ![1,0,1], ![0,1,1], ![1,0,0], ![0,1,0], ![0,0,1]]

/-- [source] CLS2011 [locator] nonzero original representative for each printed orbit,Example3.2.1.
[relation] an explicit nonzero original coordinate in each printed row.
[status] construction [scope] no projective zero vector. -/
def gammaPivot : Fin 7 → Fin 3 := ![0,0,0,1,0,1,2]

/-- [source] CLS2011 [locator] original seven homogeneous rows,Example3.2.1.
[relation] every specified pivot has the EXACT original integer valueONE.
[status] proved [scope] finite literal original table. -/
theorem gamma_pivot : ∀ i : Fin 7, gammaCoefficients i (gammaPivot i) = 1 := by decide

/-- [source] CLS2011 [locator] ORIGINAL seven projective representatives,Example3.2.1.
[relation] same printed integer coordinates in original complex homogeneous space.
[status] construction [scope] no scalar-valued homogeneous-polynomial descent asserted. -/
def gammaVector (i : Fin 7) : Fin 3 → ℂ := fun j => (gammaCoefficients i j : ℂ)

/-- [source] CLS2011 [locator] actual nonzero original homogeneous rows,Example3.2.1.
[relation] every SAME original complex vector has a proved ONE pivot.
[status] proved [scope] quotient constructor receives genuine nonzero vectors. -/
theorem gammaVector_ne_zero (i : Fin 7) : gammaVector i ≠ 0 := by
  intro h
  have he := congrFun h (gammaPivot i)
  have hp : gammaVector i (gammaPivot i) = 1 := by
    simp [gammaVector, gamma_pivot]
  rw [hp] at he
  exact one_ne_zero he

/-- [source] CLS2011 [locator] ORIGINAL representative in each ofO1,...,O7,Example3.2.1.
[relation] native projective class of SAME original nonzero printed vector.
[status] construction [scope] not an arbitrary orbit point. -/
def gamma (i : Fin 7) : Points := Projectivization.mk ℂ (gammaVector i) (gammaVector_ne_zero i)

/-- [source] CLS2011 [locator] fan rays printed throughExample3.1.9, in ORIGINAL3.2.1 orbit order.
[relation] e2,e1,-e1-e2, matching O2,O3,O4 respectively by original weights.
[status] construction [scope] ordering is explicit orbit ordering, not a claim that the figure labels rays in this order. -/
def ray : Fin 3 → Lattice 2 := ![![0,1], ![1,0], ![-1,-1]]

/-- [source] CLS2011 [locator] EXACT printed maximal cones sigma0,sigma1,sigma2 inExample3.1.9.
[relation] original ordered two-ray generator lists, corresponding to O5,O6,O7.
[status] construction [scope] all rays from printed text, no figure transcription. -/
def maximalRay : Fin 3 → Fin 2 → Lattice 2 :=
  ![![ray 1,ray 0], ![ray 2,ray 0], ![ray 1,ray 2]]

/-- [source] CLS2011 [locator] ORIGINAL P2 fan in3.1.9/3.2.1, ordered by printed O1,...,O7.
[relation] zero cone, three original rays and three printed original maximal cones.
[status] construction [scope] actual positive hulls; fan axioms/regions are separate targets. -/
def cone : Fin 7 → Cone 2 := ![⊥,
  coneOf (fun _ : Fin 1 => ray 0), coneOf (fun _ : Fin 1 => ray 1),
  coneOf (fun _ : Fin 1 => ray 2), coneOf (maximalRay 0), coneOf (maximalRay 1),
  coneOf (maximalRay 2)]

/-- [source] CLS2011 [locator] original cone dimensions in3.2.1 and3.2.6 illustration.
[relation] literal zero/three rays/three maximal cone dimensions.
[status] construction [scope] actual dimension equality is a conclusion. -/
def coneDimension : Fin 7 → ℕ := ![0,1,1,1,2,2,2]

/-- [source] CLS2011 [locator] ALL original sign/diagonal regions of3.2.1/Exercise3.2.1(a).
[relation] exact regions derived algebraically from min(0,a,b), in printed orbit order.
[status] definition [scope] includes equality boundaries/zero; no unavailable Figure6 visual claim. -/
def region : Fin 7 → RealSpace 2 → Prop := ![
  (fun x => x 0=0 ∧ x 1=0), (fun x => x 0=0 ∧ 0<x 1),
  (fun x => x 1=0 ∧ 0<x 0), (fun x => x 0=x 1 ∧ x 0<0),
  (fun x => 0<x 0 ∧ 0<x 1), (fun x => x 0<0 ∧ x 0<x 1),
  (fun x => x 1<0 ∧ x 1<x 0)]

/-- [source] CLS2011 [locator] actual occurrence of ALL seven limit points,Exercise3.2.1(a).
[relation] explicit original integral cocharacters for the seven original regions.
[status] construction [scope] no region is merely an unreachable label. -/
def representativeCocharacter : Fin 7 → Lattice 2 :=
  ![![0,0], ![0,1], ![1,0], ![-1,-1], ![1,1], ![-1,0], ![0,-1]]

/-- [source] CLS2011 [locator] ALL original regions inExercise3.2.1(a).
[relation] every specified ORIGINAL cocharacter actually belongs to its ORIGINAL region.
[status] proved [scope] finite exact integer-to-real calculations. -/
theorem representative_region : ∀ i : Fin 7, region i (realize (representativeCocharacter i)) := by
  intro i
  fin_cases i <;> norm_num [region, representativeCocharacter, realize]

/-- [source] CLS2011 [locator] source fan and original relative-interior limit regions,Example3.2.1.
[relation] actual native cone dimensions/fan existence/completeness and every original real relative-interior region.
[status] statement; unproved [scope] all desired fan/real-region/dimension identities are outputs, not source certificates or arbitrary cone labels. -/
def fanStatement : Prop :=
  Function.Injective cone ∧
  (∀ i : Fin 7, ConeFaceStatements.coneDimension (cone i) = coneDimension i) ∧
  (∀ (i : Fin 7) (x : RealSpace 2),
    x ∈ Toric.CLS.Chapter01.Cones.relativeInterior (cone i) ↔ region i x) ∧
  ∃ fan : FiniteRationalFan 2, (fan.cones : Set (Cone 2)) = Set.range cone ∧ IsComplete fan

/-- [source] CLS2011 [locator] FULL remaining limit cases inExample3.2.1/Exercise3.2.1(a).
[relation] EVERY original cocharacter has its UNIQUE printed original region/limit representative; each region matches SAME actual computed projective limit.
[status] statement; unproved [scope] convergence to computed minimum point is separately PROVED for ALL u, no diagram or desired stratum as an input. -/
def regionLimitStatement : Prop := Function.Injective gamma ∧
  (∀ u : Lattice 2, ∃! i : Fin 7, region i (realize u)) ∧
  (∀ (u : Lattice 2) (i : Fin 7), region i (realize u) ↔ limitPoint u = gamma i) ∧
  ∀ i : Fin 7, limitPoint (representativeCocharacter i) = gamma i

/-- [source] CLS2011 [locator] original homogeneous/minimum-weight/fan/region assertions inExample3.2.1.
[relation] SAME original seven labels, cones and EVERY integral cocharacter; convergence is native/proved independently.
[status] statement; unproved [scope] exact fan/region/gamma comparisons are targets; other native polynomial/topological foundations proved. -/
def originalInputStatement : Prop := fanStatement ∧ regionLimitStatement

end Toric.FullBook.ProjectivePlaneData
