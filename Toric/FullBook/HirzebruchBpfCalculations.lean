module

public import Toric.FullBook.HirzebruchFans
public import Toric.FullBook.DegenerateNormalFans

/-! # Exact H2 coefficients, local characters and polytopes in section6.2

Cases0,1,2,3 mean D4, D1, 3D1+D2-D4, D2+D4. Cyclic cone indices
0,1,2,3 mean cone(u1,u2), cone(u2,u3), cone(u3,u4), cone(u4,u1).
The source's missing figures do not justify identifying these indices with
its sigma1,...,sigma4. Both numberings consistent with the written pairs are
retained separately, without a visual-transcription claim.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric
open Toric.FanoMirrorStatements Toric.PolytopeSupportStatements Toric.FanSchemeStatements
open scoped Classical

namespace Toric.FullBook.HirzebruchBpfCalculations

/-- [source] CLS2011 [locator] ORIGINAL rays of H2 in Examples6.1.2,6.2.6,6.2.10.
[relation] the SAME native original ordered rays (-1,2),(0,1),(1,0),(0,-1).
[status] construction reuse [scope] Lean labels0..3 are original u1..u4. -/
abbrev ray : Fin 4 → Lattice 2 := HirzebruchFans.ray 2

/-- [source] CLS2011 [locator] actual original divisors in Examples6.1.2,6.2.6,6.2.10.
[relation] EXACT original coefficient vectors D4,D1,3D1+D2-D4,D2+D4.
[status] construction [scope] case indices0,1,2,3 respectively; source divisor labels are unchanged. -/
def weights : Fin 4 → Fin 4 → ℤ :=
  ![![0,0,0,1], ![1,0,0,0], ![3,1,0,-1], ![0,1,0,1]]

/-- [source] CLS2011 [locator] original local Cartier data underlying the comparisons in6.2.6 and6.2.10.
[relation] actual integral solutions on EVERY original CYCLIC cone, derived from the original ray equations.
[status] construction [scope] these numerical coordinates are an algebraic derivation, not a transcription of an unavailable figure. -/
def parts : Fin 4 → Fin 4 → Lattice 2 :=
  ![![![0,0],![0,0],![0,1],![2,1]],
    ![![1,0],![0,0],![0,0],![1,0]],
    ![![1,-1],![0,-1],![0,-1],![1,-1]],
    ![![-2,-1],![0,-1],![0,1],![2,1]]]

/-- [source] CLS2011 [locator] the original local Cartier equations in Examples6.1.2,6.2.6,6.2.10.
[relation] ALL sixteen cone/case pairs satisfy BOTH EXACT original integer ray equations.
[status] proved [scope] no geometric basepoint-freeness or native all-face extension is assumed from this finite calculation. -/
theorem parts_equations : ∀ k i : Fin 4,
    pairing (parts k i) (ray i) = -weights k i ∧
    pairing (parts k i) (ray (HirzebruchFans.next i)) = -weights k (HirzebruchFans.next i) := by
  decide

/-- [source] CLS2011 [locator] D=D1+div(chi^e2) in Example6.2.10.
[relation] EVERY original coefficient satisfies the EXACT original principal-character change.
[status] proved [scope] principal equality of actual Cartier divisors is stated separately. -/
theorem shift_weights : ∀ i : Fin 4,
    weights 2 i = weights 1 i + pairing (![0,1] : Lattice 2) (ray i) := by decide

/-- [source] CLS2011 [locator] original support/translation in Example6.2.10.
[relation] EVERY original cyclic local character is shifted by minus e2.
[status] proved [scope] exact integral vectors, not only their divisor classes. -/
theorem shift_parts : ∀ i : Fin 4,
    parts 2 i = parts 1 i - (![0,1] : Lattice 2) := by decide

/-- [source] CLS2011 [locator] the written equal-character pairs in Example6.2.6.
[relation] the TWO possible original sigma numberings compatible with all written pairs, in fixed original CYCLIC cone indices.
[status] construction [scope] no choice is asserted to have been visually verified in the missing figures. -/
def sigmaOrder (reverse : Bool) : Fin 4 → Fin 4 :=
  if reverse then ![0,3,2,1] else ![1,2,3,0]

/-- [source] CLS2011 [locator] the original four distinct maximal cones in Example6.2.6.
[relation] BOTH retained compatible sigma numberings are actual bijections of ALL four original cyclic cone indices.
[status] proved [scope] no original cone is repeated or omitted to obtain the printed character equalities. -/
theorem sigmaOrder_bijective (b : Bool) : Function.Bijective (sigmaOrder b) := by
  cases b <;> decide

/-- [source] CLS2011 [locator] m1=m4 for D4 and m1=m2,m3=m4 for D1 in Example6.2.6.
[relation] ALL printed equalities hold for BOTH compatible numberings in the original derived Cartier data.
[status] proved [scope] exact cone supports of their unions are specified separately and do not depend on this orientation ambiguity. -/
theorem printed_pairs : ∀ b : Bool,
    parts 0 (sigmaOrder b 0) = parts 0 (sigmaOrder b 3) ∧
    parts 1 (sigmaOrder b 0) = parts 1 (sigmaOrder b 1) ∧
    parts 1 (sigmaOrder b 2) = parts 1 (sigmaOrder b 3) := by decide

variable (A : HirzebruchFans.Data 2)

/-- [source] CLS2011 [locator] original ray labels of H2 used in the displayed invariant divisors.
[relation] actual inverse label map from EVERY native enumerated original ray.
[status] construction [scope] the two original native exhaustive bijections are retained. -/
def originalLabel (ρ : Fin A.rays.count) : Fin 4 := HirzebruchFans.labelEquiv.symm (A.index ρ)

/-- [source] CLS2011 [locator] actual original coefficient divisors in6.2.6 and6.2.10.
[relation] the EXACT fixed original vectors transported to the SAME native original ray enumeration.
[status] construction [scope] no alternate ray coordinates or label permutation is supplied as data. -/
def coefficients (k : Fin 4) : DivisorCoefficients A.rays := fun ρ => weights k (originalLabel A ρ)

/-- [source] CLS2011 [locator] source-label fidelity for the original H2 divisors.
[relation] EVERY actual enumerated source divisor coefficient is the corresponding original printed coefficient.
[status] proved [scope] uses the exact original exhaustive label map. -/
@[simp] theorem coefficients_original (k i : Fin 4) :
    coefficients A k (HirzebruchFans.rayIndex 2 A i) = weights k i := by
  simp [coefficients, originalLabel, HirzebruchFans.rayIndex]

/-- [source] CLS2011 [locator] original cone supports in Example6.2.6.
[relation] native actual original CYCLIC cone, not an assumed sigma-number transcription.
[status] construction reuse [scope] includes exact original adjacent displayed ray vectors. -/
def cyclicCone (i : Fin 4) : Cone 2 := HirzebruchFans.adjacentCone 2 i (HirzebruchFans.next i)

/-- [source] CLS2011 [locator] original affine charts and local data underlying Examples6.1.2,6.2.6,6.2.10.
[relation] ALL actual maximal charts are exactly the original four cyclic cones, with native all-face Cartier data and EXACT derived local characters for every case.
[status] structure definition [scope] no desired polytope/fan/coarsening/basepoint/P1/geometric conclusion is a field; existence is a target. -/
structure Models where
  cone : Fin 4 → ConeIndex A.fan
  cone_eq : ∀ i, (cone i).val = cyclicCone i
  exhaustive : ∀ σ : ConeIndex A.fan, IsMaximalCone A.fan σ.val → ∃ i, cone i = σ
  maximal : ∀ i, IsMaximalCone A.fan (cone i).val
  data : ∀ k : Fin 4, LocalCartierData A.fan A.rays (coefficients A k)
  parts_eq : ∀ k i : Fin 4, (data k).linearPart (cone i) = parts k i

/-- [source] CLS2011 [locator] all-face native realization of the original H2 Cartier equations in6.2.6/10.
[relation] exact original cyclic chart and actual native Cartier models exist for ALL original cases.
[status] statement; unproved [scope] extension to ALL source faces and native cone membership/exhaustivity are outputs. -/
def modelsExistStatement : Prop := Nonempty (Models A)

/-- [source] CLS2011 [locator] P_D in Example6.2.6, determined by its original ray inequalities.
[relation] the actual triangle convex hull with original vertices 0,(0,1),(2,1).
[status] construction [scope] coordinates are an algebraic derivation from original rays/coefficients, not missing-figure inspection. -/
def triangle : Set (RealSpace 2) :=
  convexHull ℝ {(0 : RealSpace 2), ![0,1], ![2,1]}

/-- [source] CLS2011 [locator] original segment in Example6.2.6 and the explicitly translated segment in6.2.10.
[relation] actual convex hull of original endpoints (0,h),(1,h).
[status] construction [scope] h=0 and h=-1 retain BOTH original affine positions. -/
def horizontalSegment (h : ℤ) : Set (RealSpace 2) :=
  convexHull ℝ {(![0,(h : ℝ)] : RealSpace 2), ![1,(h : ℝ)]}

/-- [source] CLS2011 [locator] actual original coefficient polytopes in Examples6.1.2,6.2.6,6.2.10.
[relation] ALL four native original half-space polyhedra equal the exact triangle/segments; the non-generated D2+D4 has the SAME actual polytope as D4.
[status] statement; unproved [scope] no full-dimensionality is assumed for the segment cases. Equality for D2+D4 is an explicitly recorded algebraic consequence of original inequalities. -/
def polytopeStatement : Prop :=
  coefficientPolyhedron A.rays (coefficients A 0) = triangle ∧
  coefficientPolyhedron A.rays (coefficients A 1) = horizontalSegment 0 ∧
  coefficientPolyhedron A.rays (coefficients A 2) = horizontalSegment (-1) ∧
  coefficientPolyhedron A.rays (coefficients A 3) = triangle

end Toric.FullBook.HirzebruchBpfCalculations
