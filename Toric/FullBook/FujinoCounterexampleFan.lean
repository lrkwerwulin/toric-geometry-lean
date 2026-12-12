module

public import Toric.FullBook.ToricWallIntersections
public import Toric.PolytopeSupportStatements

/-! # The exact nonsimplicial six-ray fan in CLS Example 6.3.26 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements
open Toric.PolytopeSupportStatements
open scoped BigOperators Classical

namespace Toric.FullBook.FujinoCounterexampleFan

/-- [source] CLS2011 [locator] Example 6.3.26.
[relation] the SIX ORIGINAL integral rays in the displayed order.
[status] construction [scope] Lean labels zero through five are source labels one through six. -/
def ray : Fin 6 → Lattice 3 :=
  ![![1, 0, 1], ![0, 1, 1], ![-1, -1, 1],
    ![1, 0, -1], ![0, 1, -1], ![-1, -1, -1]]

/-- [source] CLS2011 [locator] the six maximal cones in Example 6.3.26.
[relation] EXACT original generator labels, including BOTH four-generator nonsimplicial cones.
[status] construction [scope] no triangulation is substituted for either original quadrilateral cone. -/
def labels : Fin 6 → Finset (Fin 6) :=
  ![{0, 1, 2}, {0, 1, 3}, {1, 3, 4}, {0, 2, 3, 5}, {1, 2, 4, 5}, {3, 4, 5}]

/-- [source] CLS2011 [locator] the maximal cones in Example 6.3.26.
[relation] the ACTUAL nonnegative real hull of the specified ORIGINAL integral vectors.
[status] construction [scope] the ambient lattice is the original Z cubed. -/
def maximalCone (j : Fin 6) : Cone 3 :=
  coneOf (fun i : {i : Fin 6 // i ∈ labels j} => ray i.val)

/-- [source] CLS2011 [locator] tau=Cone(u_2,u_4) in Example 6.3.26.
[relation] the ACTUAL original shared two-ray cone.
[status] construction [scope] left and right maximal cones are fixed separately below. -/
def wallCone : Cone 3 := coneOf (fun i : Fin 2 => if i = 0 then ray 1 else ray 3)

/-- [source] CLS2011 [locator] the fan and wall in Example 6.3.26.
[relation] a rational fan of EXACTLY ALL faces of the SIX prescribed cones, with an exhaustive original ray labeling and the specified original wall.
[status] structure definition [scope] no completeness, nonsimpliciality, Picard rank, intersection value or nef cone is a field. Existence is a conclusion. -/
structure Data where
  fan : FiniteRationalFan 3
  cones : ∀ C : Cone 3, C ∈ fan.cones ↔ ∃ j : Fin 6, C.IsFaceOf (maximalCone j)
  rays : RayEnumeration fan
  index : Fin rays.count ≃ Fin 6
  rayFormula : ∀ ρ, rays.vector ρ = ray (index ρ)
  wall : ToricWalls.Wall fan
  leftEq : wall.left.val = maximalCone 1
  rightEq : wall.right.val = maximalCone 2
  wallEq : wall.face.val = wallCone

variable (A : Data)

/-- [source] CLS2011 [locator] each original maximal cone in Example 6.3.26.
[relation] the prescribed cone is an ACTUAL cone of the ORIGINAL fan.
[status] proved construction [scope] its membership follows from exact face closure, not an extra membership assumption. -/
def maximalIndex (j : Fin 6) : ConeIndex A.fan :=
  ⟨maximalCone j, (A.cones _).2 ⟨j, .rfl⟩⟩

/-- [source] CLS2011 [locator] original labels in Example 6.3.26.
[relation] the native ORIGINAL ray index of a displayed source label.
[status] construction [scope] the label map is a bijection onto ALL original rays. -/
def rayIndex (i : Fin 6) : Fin A.rays.count := A.index.symm i

/-- [source] CLS2011 [locator] exact ray coordinates in Example 6.3.26.
[relation] every labeled native ORIGINAL ray equals the specified ORIGINAL integral vector.
[status] proved [scope] no coordinate change is allowed. -/
theorem rayIndex_vector (i : Fin 6) : A.rays.vector (rayIndex A i) = ray i := by
  simpa only [rayIndex, A.index.apply_symm_apply] using A.rayFormula (rayIndex A i)

/-- [source] CLS2011 [locator] complete nonsimplicial fan in Example 6.3.26.
[relation] the exact ORIGINAL fan is complete and is NOT simplicial.
[status] statement; unproved [scope] completeness and nonsimpliciality are conclusions, not supplied data. -/
def fanStatement : Prop := IsComplete A.fan ∧ ¬ ToricDivisors.IsSimplicial A.fan

/-- [source] CLS2011 [locator] Example 6.3.26 and Exercise 6.3.5(a).
[relation] the six exact original cones and all their faces actually form the stated complete nonsimplicial rational fan with the specified wall.
[status] statement; unproved [scope] no fan existence certificate or desired numerical properties are input. No unavailable drawing is claimed. -/
def existenceStatement : Prop := ∃ A : Data, fanStatement A

/-- [source] CLS2011 [locator] original invariant integer coefficients in Exercise 6.3.5(b).
[relation] EVERY original integer coefficient vector is transferred through the exact exhaustive original ray labeling.
[status] construction [scope] this is coefficient data, not a substitute for a geometric Weil or Cartier divisor. -/
def coefficients (a : Fin 6 → ℤ) : DivisorCoefficients A.rays := fun ρ => a (A.index ρ)

/-- [source] CLS2011 [locator] the local-character equality in Example 6.3.26 and Exercise 6.3.5(b).
[relation] the ACTUAL original ray equations on ALL SIX prescribed maximal cones, with the original negative coefficient sign.
[status] definition [scope] the character system is independent of geometric Cartierness. -/
def CharacterEquations (a : Fin 6 → ℤ) (m : Fin 6 → Lattice 3) : Prop :=
  ∀ j i : Fin 6, i ∈ labels j → pairing (m j) (ray i) = -a i

/-- [source] CLS2011 [locator] m_sigma=m_sigma-prime in Example 6.3.26.
[relation] ANY original integral character system on the SIX original cones has EQUAL characters on the two original cones incident to tau.
[status] proved [scope] a direct integer calculation using the TWO untriangulated four-ray cones; no zero intersection is assumed. -/
theorem character_equality (a : Fin 6 → ℤ) (m : Fin 6 → Lattice 3)
    (hm : CharacterEquations a m) : m 1 = m 2 := by
  have h10 := hm 1 0 (by decide)
  have h11 := hm 1 1 (by decide)
  have h13 := hm 1 3 (by decide)
  have h21 := hm 2 1 (by decide)
  have h23 := hm 2 3 (by decide)
  have h24 := hm 2 4 (by decide)
  have h30 := hm 3 0 (by decide)
  have h32 := hm 3 2 (by decide)
  have h33 := hm 3 3 (by decide)
  have h35 := hm 3 5 (by decide)
  have h41 := hm 4 1 (by decide)
  have h42 := hm 4 2 (by decide)
  have h44 := hm 4 4 (by decide)
  have h45 := hm 4 5 (by decide)
  simp [pairing, ray, Fin.sum_univ_succ] at h10 h11 h13 h21 h23 h24 h30 h32 h33 h35 h41 h42 h44 h45
  ext k
  fin_cases k <;> norm_num at * <;> omega

/-- [source] CLS2011 [locator] native local Cartier characters used in Example 6.3.26.
[relation] restrict the ORIGINAL native local Cartier data to the SIX actual original maximal cones.
[status] construction [scope] no arbitrary replacement local characters are chosen. -/
def characterSystem (a : Fin 6 → ℤ)
    (d : LocalCartierData A.fan A.rays (coefficients A a)) : Fin 6 → Lattice 3 :=
  fun j => d.linearPart (maximalIndex A j)

/-- [source] CLS2011 [locator] the original ray equations in Exercise 6.3.5(b).
[relation] the restricted NATIVE original local Cartier characters satisfy EVERY original maximal-cone generator equation.
[status] proved [scope] follows from exact native ray coordinates and actual membership of every original cone generator. -/
theorem characterSystem_equations (a : Fin 6 → ℤ)
    (d : LocalCartierData A.fan A.rays (coefficients A a)) :
    CharacterEquations a (characterSystem A a d) := by
  intro j i hi
  have hv : realize (A.rays.vector (rayIndex A i)) ∈ (maximalIndex A j).val := by
    rw [rayIndex_vector]
    exact realize_mem_coneOf (fun t : {t : Fin 6 // t ∈ labels j} => ray t.val) ⟨i, hi⟩
  have he := d.localEquation (maximalIndex A j) (rayIndex A i) hv
  rw [rayIndex_vector] at he
  simpa only [characterSystem, coefficients, rayIndex, A.index.apply_symm_apply] using he

/-- [source] CLS2011 [locator] m_sigma=m_sigma-prime in Example 6.3.26.
[relation] EVERY actual original local Cartier datum has EQUAL integral parts on the EXACT two original wall cones.
[status] proved [scope] completeness and projectivity are not extra premises. This proves the character calculation, not the geometric zero-degree comparison. -/
theorem local_parts_equal (a : Fin 6 → ℤ)
    (d : LocalCartierData A.fan A.rays (coefficients A a)) :
    d.linearPart A.wall.left = d.linearPart A.wall.right := by
  have hl : A.wall.left = maximalIndex A 1 := Subtype.ext A.leftEq
  have hr : A.wall.right = maximalIndex A 2 := Subtype.ext A.rightEq
  rw [hl, hr]
  exact character_equality a (characterSystem A a d) (characterSystem_equations A a d)

end Toric.FullBook.FujinoCounterexampleFan
