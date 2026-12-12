module

public import Toric.FullBook.PrimitiveNumericalRelations
public import Toric.FullBook.ToricWallRelations

/-! # The three original five-ray fans of CLS Examples 6.4.8 and 6.4.12 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements
open Toric.PolytopeSupportStatements
open scoped Classical

namespace Toric.FullBook.FiveRayFans

/-- [source] CLS2011 [locator] the five displayed minimal generators in Example 6.4.12.
[relation] the EXACT original ordered integral vectors u_0,...,u_4 in the original Z cubed.
[status] construction [scope] no unavailable figure coordinates are inferred. -/
def ray : Fin 5 → Lattice 3 :=
  ![![0, 0, -1], ![0, -1, 1], ![1, 0, 1], ![0, 1, 1], ![-1, 0, 1]]

/-- [source] CLS2011 [locator] Example 6.4.8 and the wall replacement/removal in Example 6.4.12.
[relation] the exact maximal generator sets for original Sigma, flipped Sigma-prime and coarsened Sigma-zero, respectively phases0,1,2.
[status] construction [scope] original maximal faces are reconstructed from the WRITTEN two primitive collections; the other phases use the WRITTEN replacement24 by13 and removal to the upper four-ray cone. This is a recorded combinatorial inference, not a visual reading of Figure18. -/
def maximalLabels (phase : Fin 3) : Finset (Finset (Fin 5)) :=
  if phase = 0 then {{0, 1, 2}, {0, 1, 4}, {0, 2, 3}, {0, 3, 4}, {1, 2, 4}, {2, 3, 4}}
  else if phase = 1 then {{0, 1, 2}, {0, 1, 4}, {0, 2, 3}, {0, 3, 4}, {1, 2, 3}, {1, 3, 4}}
  else {{0, 1, 2}, {0, 1, 4}, {0, 2, 3}, {0, 3, 4}, {1, 2, 3, 4}}

/-- [source] CLS2011 [locator] original cones in Examples 6.4.8,6.4.12.
[relation] ACTUAL nonnegative real hull of the indicated ORIGINAL integral ray vectors.
[status] construction [scope] the four-ray upper cone in phase2 remains intact. -/
def labelCone (s : Finset (Fin 5)) : Cone 3 :=
  coneOf (fun i : {i : Fin 5 // i ∈ s} => ray i.val)

/-- [source] CLS2011 [locator] the three fans in Example 6.4.12.
[relation] an ORIGINAL rational fan of EXACTLY all faces of the specified original maximal cones, with a bijective labeling of ALL native primitive rays.
[status] structure definition [scope] no completeness, simpliciality, Picard group, numerical cone or projectivity is a field. Existence is a conclusion. -/
structure Data (phase : Fin 3) where
  fan : FiniteRationalFan 3
  cones : ∀ C : Cone 3, C ∈ fan.cones ↔ ∃ s ∈ maximalLabels phase, C.IsFaceOf (labelCone s)
  rays : RayEnumeration fan
  index : Fin rays.count ≃ Fin 5
  rayFormula : ∀ ρ, rays.vector ρ = ray (index ρ)

variable {phase : Fin 3} (A : Data phase)

/-- [source] CLS2011 [locator] common original ray labels in Example 6.4.12.
[relation] the native ray index of an ORIGINAL source label.
[status] construction [scope] every original ray is included exactly once. -/
def rayIndex (i : Fin 5) : Fin A.rays.count := A.index.symm i

/-- [source] CLS2011 [locator] the common five displayed rays of Example 6.4.12.
[relation] native original primitive vectors agree EXACTLY with the original fixed coordinates.
[status] proved [scope] all three fans retain the same ordered original ray vectors. -/
theorem rayIndex_vector (i : Fin 5) : A.rays.vector (rayIndex A i) = ray i := by
  simpa only [rayIndex, A.index.apply_symm_apply] using A.rayFormula (rayIndex A i)

/-- [source] CLS2011 [locator] complete simplicial fans and nonsimplicial coarsening in Example 6.4.12.
[relation] each ORIGINAL fan is complete; phases0,1 are simplicial and phase2 is NOT simplicial.
[status] statement; unproved [scope] none of these geometric-combinatorial properties is assumed in Data. -/
def fanProperties : Prop := IsComplete A.fan ∧
  if phase = 2 then ¬ ToricDivisors.IsSimplicial A.fan else ToricDivisors.IsSimplicial A.fan

/-- [source] CLS2011 [locator] the three concrete fans in Examples 6.4.8,6.4.12.
[relation] each exact original ray/cone prescription has the stated complete rational fan realization.
[status] statement; unproved [scope] technical fan existence and completeness are conclusions. -/
def existenceStatement (phase : Fin 3) : Prop := ∃ A : Data phase, fanProperties A

/-- [source] CLS2011 [locator] the original coefficient functions in Example 6.4.12.
[relation] reindex an ORIGINAL five-entry integer coefficient vector onto ALL native original rays.
[status] construction [scope] this is coefficient data, not a geometric divisor by definition. -/
def coefficients (a : Fin 5 → ℤ) : DivisorCoefficients A.rays := fun ρ => a (A.index ρ)

/-- [source] CLS2011 [locator] the two primitive collections in Example 6.4.8.
[relation] native primitive collections are EXACTLY the original sets {1,3} and {0,2,4}.
[status] statement; unproved [scope] the native definition uses minimal noncontainment in actual original cones. The claim is for ORIGINAL phase0 only. -/
def primitiveClassificationStatement (A : Data 0) : Prop :=
  ∀ P : Finset (Fin A.rays.count), CoxRing.IsPrimitiveCollection A.rays P ↔
    P.image A.index = {1, 3} ∨ P.image A.index = {0, 2, 4}

/-- [source] CLS2011 [locator] the nine original walls in Exercise 6.4.5(a).
[relation] EXACT nine ordered pairs of ORIGINAL labels, in order01,02,03,04,12,14,23,24,34.
[status] construction [scope] source labels are retained literally. -/
def wallLabels : Fin 9 → (Fin 2 → Fin 5) :=
  ![![0, 1], ![0, 2], ![0, 3], ![0, 4], ![1, 2], ![1, 4], ![2, 3], ![2, 4], ![3, 4]]

/-- [source] CLS2011 [locator] original wall cones in Exercise 6.4.5.
[relation] ACTUAL nonnegative hull of the two ORIGINAL wall generators.
[status] construction [scope] no numerical relation or class is used to define the wall. -/
def wallCone (i : Fin 9) : Cone 3 := coneOf (fun k : Fin 2 => ray (wallLabels i k))

/-- [source] CLS2011 [locator] original adjacent full cones in Exercise 6.4.5.
[relation] the exact original LEFT maximal-cone label set for each of the nine walls.
[status] construction [scope] sides are fixed only to specify native wall layouts, not to impose intersection values. -/
def leftLabels : Fin 9 → Finset (Fin 5) :=
  ![{0, 1, 2}, {0, 1, 2}, {0, 2, 3}, {0, 1, 4}, {0, 1, 2}, {0, 1, 4}, {0, 2, 3}, {1, 2, 4}, {0, 3, 4}]

/-- [source] CLS2011 [locator] original adjacent full cones in Exercise 6.4.5.
[relation] the exact original RIGHT maximal-cone label set for each of the nine walls.
[status] construction [scope] all are original maximal cones, not cones of the flipped or coarse fan. -/
def rightLabels : Fin 9 → Finset (Fin 5) :=
  ![{0, 1, 4}, {0, 2, 3}, {0, 3, 4}, {0, 3, 4}, {1, 2, 4}, {1, 2, 4}, {2, 3, 4}, {2, 3, 4}, {2, 3, 4}]

/-- [source] CLS2011 [locator] all nine actual original walls of Exercise 6.4.5(a).
[relation] genuine native ORIGINAL walls with exact face/adjacent cones and exhaustive, distinct original wall supports.
[status] structure definition [scope] no coefficient vector, intersection number or extremality is a field. All wall existence is concluded below. -/
structure Walls (A : Data 0) where
  wall : Fin 9 → ToricWalls.Wall A.fan
  faceEq : ∀ i, (wall i).face.val = wallCone i
  leftEq : ∀ i, (wall i).left.val = labelCone (leftLabels i)
  rightEq : ∀ i, (wall i).right.val = labelCone (rightLabels i)
  distinct : Function.Injective (fun i => (wall i).face.val)
  exhaustive : ∀ W : ToricWalls.Wall A.fan, ∃ i, W.face = (wall i).face

/-- [source] CLS2011 [locator] all original walls and primitive collections in Examples 6.4.8,6.4.12 and Exercise6.4.5(a).
[relation] ORIGINAL phase0 has precisely the stated native primitive collections and all nine exact actual original wall supports.
[status] statement; unproved [scope] no figure, wall or primitive-classification certificate is an input. -/
def originalFanStatement : Prop := ∃ A : Data 0,
  fanProperties A ∧ primitiveClassificationStatement A ∧ Nonempty (Walls A)

end Toric.FullBook.FiveRayFans
