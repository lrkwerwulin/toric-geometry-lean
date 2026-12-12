module

public import Toric.FullBook.ToricWallIntersections
public import Toric.PolytopeSupportStatements

/-! # The exact first-quadrant fan and Cartier arithmetic of CLS Example 6.3.9 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ConeFaceStatements
open Toric.PolytopeSupportStatements
open scoped BigOperators Classical

namespace Toric.FullBook.WeightedQuadrantFan

/-- [source] CLS2011 [locator] Examples 6.3.9 and 6.4.5.
[relation] ORIGINAL ordered integral rays u_0=(2,3), u_1=(1,0), u_2=(0,1).
[status] construction [scope] the labels and coordinate lattice are fixed literally. -/
def ray : Fin 3 → Lattice 2 := ![![2, 3], ![1, 0], ![0, 1]]

/-- [source] CLS2011 [locator] the two full cones in Examples 6.3.9 and 6.4.5.
[relation] the ACTUAL nonnegative hull of the indicated original two integral vectors.
[status] construction [scope] no arbitrary cone or abstract two-dimensional fan is substituted. -/
def pairCone (u v : Lattice 2) : Cone 2 := coneOf (fun i : Fin 2 => if i = 0 then u else v)

/-- [source] CLS2011 [locator] sigma=Cone(u_1,u_0) in Examples 6.3.9 and 6.4.5.
[relation] the ACTUAL original left full cone.
[status] construction [scope] fixes its original ray order. -/
def left : Cone 2 := pairCone (ray 1) (ray 0)

/-- [source] CLS2011 [locator] sigma-prime=Cone(u_2,u_0) in Examples 6.3.9 and 6.4.5.
[relation] the ACTUAL original right full cone.
[status] construction [scope] fixes the side used for the positive primitive quotient lift. -/
def right : Cone 2 := pairCone (ray 2) (ray 0)

/-- [source] CLS2011 [locator] tau=Cone(u_0) in Examples 6.3.9 and 6.4.5.
[relation] the ACTUAL original ray cone of (2,3).
[status] construction [scope] the curve below is the ORIGINAL canonical reduced orbit closure for this cone. -/
def wallCone : Cone 2 := rayOf (ray 0)

/-- [source] CLS2011 [locator] the exact fan Sigma of Examples 6.3.9 and 6.4.5.
[relation] an ORIGINAL rational fan of exactly the faces of the two prescribed cones, with ALL original rays bijectively labeled and its ORIGINAL wall having exactly those left/right/face cones.
[status] structure definition [scope] fan, ray and wall existence are conclusions of existenceStatement; no intersection value, smoothness or multiplicity is assumed. -/
structure Data where
  fan : FiniteRationalFan 2
  cones : ∀ C : Cone 2, C ∈ fan.cones ↔ C.IsFaceOf left ∨ C.IsFaceOf right
  rays : RayEnumeration fan
  index : Fin rays.count ≃ Fin 3
  rayFormula : ∀ ρ, rays.vector ρ = ray (index ρ)
  wall : ToricWalls.Wall fan
  leftEq : wall.left.val = left
  rightEq : wall.right.val = right
  wallEq : wall.face.val = wallCone

/-- [source] CLS2011 [locator] the concrete fan assumed in Examples 6.3.9 and 6.4.5.
[relation] the prescribed ORIGINAL cones/rays/wall actually give the original rational fan data.
[status] statement; unproved [scope] no geometric or combinatorial existence certificate is an input. -/
def existenceStatement : Prop := Nonempty Data

variable (A : Data)

/-- [source] CLS2011 [locator] the labels u_0,u_1,u_2 in Examples 6.3.9 and 6.4.5.
[relation] the exact ORIGINAL enumerated ray index of each displayed label.
[status] construction [scope] the stored labeling is bijective, not a nonexhaustive choice of three rays. -/
def rayIndex (i : Fin 3) : Fin A.rays.count := A.index.symm i

/-- [source] CLS2011 [locator] the original ray coordinates in Examples 6.3.9 and 6.4.5.
[relation] labeled ORIGINAL ray vectors are EXACTLY the displayed integral vectors.
[status] proved [scope] preserves both original index and coordinate order. -/
theorem rayIndex_vector (i : Fin 3) : A.rays.vector (rayIndex A i) = ray i := by
  simpa only [rayIndex, A.index.apply_symm_apply] using A.rayFormula (rayIndex A i)

/-- [source] CLS2011 [locator] the first-quadrant support in Example 6.3.9.
[relation] actual support equality, simpliciality and full convex support of the exact ORIGINAL fan.
[status] statement; unproved [scope] this fan is NOT assumed complete; its actual support is explicitly a proper quadrant. -/
def supportStatement : Prop :=
  fanSupport A.fan = {x | 0 ≤ x 0 ∧ 0 ≤ x 1} ∧
  ToricDivisors.IsSimplicial A.fan ∧ ToricPositivity.ConvexFullSupport A.fan

/-- [source] CLS2011 [locator] D=aD_1+bD_2+cD_0 in Example 6.3.9.
[relation] the ORIGINAL ray-divisor coefficient function has values c,a,b at the original labels 0,1,2.
[status] construction [scope] no new numerical divisor or degree is supplied. -/
def coefficients (a b c : ℤ) : DivisorCoefficients A.rays := fun ρ => ![c, a, b] (A.index ρ)

/-- [source] CLS2011 [locator] the Cartier congruence in Example 6.3.9.
[relation] 2a+3b is congruent to c modulo SIX on the ORIGINAL integer coefficient input.
[status] definition [scope] this arithmetic predicate is independent of geometric Cartierness; their equivalence is a target. -/
def Congruence (a b c : ℤ) : Prop := Int.ModEq 6 (2 * a + 3 * b) c

/-- [source] CLS2011 [locator] m_sigma in Example 6.3.9.
[relation] the ORIGINAL rational left character coordinates (-a,(2a-c)/3).
[status] construction [scope] equality with actual integral local Cartier parts is separately stated. -/
def leftPart (a _b c : ℤ) : Fin 2 → ℚ := ![-(a : ℚ), ((2 * a - c : ℤ) : ℚ) / 3]

/-- [source] CLS2011 [locator] m_sigma-prime in Example 6.3.9.
[relation] the ORIGINAL rational right character coordinates ((3b-c)/2,-b).
[status] construction [scope] the original negative character signs are retained. -/
def rightPart (_a b c : ℤ) : Fin 2 → ℚ := ![((3 * b - c : ℤ) : ℚ) / 2, -(b : ℚ)]

/-- [source] CLS2011 [locator] u=e_1+2e_2 in Example 6.3.9.
[relation] the ORIGINAL proposed positively primitive lift (1,2) toward the RIGHT cone.
[status] construction [scope] membership and actual primitive quotient-coordinate property are existence targets below. -/
def lift : Lattice 2 := ![1, 2]

/-- [source] CLS2011 [locator] u,u_0 form an integral basis in Example 6.3.9.
[relation] the ACTUAL original integer linear-combination map with columns (1,2) and (2,3).
[status] construction [scope] the map itself is fixed; bijectivity is not assumed as a field or supplied arbitrary equivalence. -/
def basisMap : Lattice 2 →ₗ[ℤ] Lattice 2 := Fintype.linearCombination ℤ ![lift, ray 0]

/-- [source] CLS2011 [locator] the integral-basis assertion in Example 6.3.9.
[relation] the ORIGINAL fixed integer two-column map is actually bijective.
[status] statement; unproved [scope] an unrelated rank-two lattice equivalence cannot satisfy this actual map condition. -/
def basisStatement : Prop := Function.Bijective basisMap

/-- [source] CLS2011 [locator] -u_0+2u_1+3u_2=0 in Examples 6.3.9 and 6.4.5.
[relation] the exact ORIGINAL integral ray relation.
[status] proved [scope] does not itself assert that formal coefficients are geometric intersection numbers. -/
theorem ray_relation : (2 : ℤ) • ray 1 - ray 0 + (3 : ℤ) • ray 2 = 0 := by decide

/-- [source] CLS2011 [locator] (2a+3b-c)/6 in Example 6.3.9.
[relation] the exact ORIGINAL rational expression on the original integer coefficients.
[status] construction [scope] comparison with actual cohomological intersection is separate. -/
def value (a b c : ℤ) : ℚ := ((2 * a + 3 * b - c : ℤ) : ℚ) / 6

/-- [source] CLS2011 [locator] pairing(m_sigma-m_sigma-prime,u) in Example 6.3.9.
[relation] evaluate the ORIGINAL rational character difference on the ORIGINAL lift (1,2).
[status] construction [scope] every coordinate is the displayed original one, without a selected intersection functional. -/
def slope (a b c : ℤ) : ℚ := ∑ i : Fin 2, (leftPart a b c i - rightPart a b c i) * (lift i : ℚ)

/-- [source] CLS2011 [locator] the explicit pairing calculation in Example 6.3.9.
[relation] the ORIGINAL rational character/lift pairing equals EXACTLY (2a+3b-c)/6.
[status] proved [scope] this arithmetic identity does not prove the geometric wall-intersection comparison. -/
theorem slope_value (a b c : ℤ) : slope a b c = value a b c := by
  norm_num [slope, leftPart, rightPart, lift, value, Fin.sum_univ_two]
  ring

/-- [source] CLS2011 [locator] the Cartier criterion of Example 6.3.9.
[relation] the ORIGINAL coefficient function admits genuine integral local Cartier characters exactly when the ORIGINAL congruence holds.
[status] statement; unproved [scope] actual geometric Cartierness is separately compared in WeightedQuadrantIntersections. -/
def localCartierStatement : Prop := ∀ a b c : ℤ,
  Nonempty (LocalCartierData A.fan A.rays (coefficients A a b c)) ↔ Congruence a b c

/-- [source] CLS2011 [locator] both m_sigma formulas in Example 6.3.9.
[relation] EVERY original integral Cartier character data for the ORIGINAL coefficient divisor have exactly the displayed rational left/right coordinates on the ORIGINAL two full cones.
[status] statement; unproved [scope] uses the original local Cartier parts, not arbitrary vectors chosen to make the slope formula hold. -/
def localPartsStatement : Prop := ∀ (a b c : ℤ)
  (d : LocalCartierData A.fan A.rays (coefficients A a b c)),
    (fun i => (d.linearPart A.wall.left i : ℚ)) = leftPart a b c ∧
    (fun i => (d.linearPart A.wall.right i : ℚ)) = rightPart a b c

/-- [source] CLS2011 [locator] the actual primitive lift u=e_1+2e_2 in Example 6.3.9.
[relation] (1,2) actually lies in the original RIGHT cone and is index-one positive in the FULL original wall quotient lattice.
[status] statement; unproved [scope] primitive coordinate is on N/(FULL Span(tau) intersect N), not the ray-generated subgroup. -/
def liftStatement : Prop := ∃ u : ToricWalls.Generator A.fan A.wall, u.vector = lift

/-- [source] CLS2011 [locator] actual multiplicities in Example 6.4.5.
[relation] original ACTUAL relative indices are mult(tau)=1, mult(sigma)=3, mult(sigma-prime)=2.
[status] statement; unproved [scope] these are the constructed integer subgroup quotient indices, not freely assigned numeric parameters. -/
def multiplicitiesStatement : Prop :=
  ConeMultiplicities.multiplicity A.fan A.rays A.wall.face = 1 ∧
  ConeMultiplicities.multiplicity A.fan A.rays A.wall.left = 3 ∧
  ConeMultiplicities.multiplicity A.fan A.rays A.wall.right = 2

end Toric.FullBook.WeightedQuadrantFan
