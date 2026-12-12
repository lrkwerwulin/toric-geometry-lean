module

public import Toric.FullBook.ToricWallIntersections

/-! # Original exhaustive clockwise ray cycles of complete toric surfaces -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ConeFaceStatements
open scoped Classical

namespace Toric.FullBook.ToricSurfaceCycles

/-- [source] CLS2011 [locator] the original cyclic ray indices in Example 6.4.7.
[relation] next original position modulo the ACTUAL number of rays, with at least three rays explicit.
[status] construction [scope] wrap-around is retained, not truncated natural addition. -/
def nextIndex (m : ℕ) (hm : 3 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- [source] CLS2011 [locator] the original cyclic ray indices in Example 6.4.7.
[relation] previous original position modulo the ACTUAL number of rays.
[status] construction [scope] preserves wrap-around at the original first ray. -/
def previousIndex (m : ℕ) (hm : 3 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩

/-- [source] CLS2011 [locator] clockwise around the origin in Example 6.4.7.
[relation] the ORIGINAL oriented determinant of two primitive integer vectors in the fixed original lattice basis.
[status] construction [scope] exact integer orientation, not a floating point angle or inferred picture. -/
def determinant (u v : Lattice 2) : ℤ := u 0 * v 1 - u 1 * v 0

/-- [source] CLS2011 [locator] adjacent original surface cones in Example 6.4.7.
[relation] the ACTUAL nonnegative hull of the two ORIGINAL primitive lattice vectors.
[status] construction [scope] original cone geometry is independent of intersection coefficients. -/
def pairCone (u v : Lattice 2) : Cone 2 :=
  coneOf (fun i : Fin 2 => if i = 0 then u else v)

variable (fan : FiniteRationalFan 2) (R : RayEnumeration fan)

/-- [source] CLS2011 [locator] ALL original clockwise rays and walls of Example 6.4.7.
[relation] an EXHAUSTIVE original ray ordering, at least three original rays, negative clockwise orientation, EXACT original wall-ray faces and adjacent full cones, and ALL maximal original cones in that cycle.
[status] structure definition [scope] no smoothness, divisor class, intersection value, projectivity or numerical dimension is a field. Existence under original completeness is a conclusion. -/
structure Cycle where
  atLeastThree : 3 ≤ R.count
  order : Fin R.count ≃ Fin R.count
  wall : Fin R.count → ToricWalls.Wall fan
  faceEq : ∀ i, (wall i).face.val = rayOf (R.vector (order i))
  leftEq : ∀ i, (wall i).left.val = pairCone
    (R.vector (order (previousIndex R.count atLeastThree i))) (R.vector (order i))
  rightEq : ∀ i, (wall i).right.val = pairCone
    (R.vector (order i)) (R.vector (order (nextIndex R.count atLeastThree i)))
  maximalCones : ∀ C : Cone 2, IsMaximalCone fan C ↔ ∃ i, C = (wall i).right.val
  clockwise : ∀ i, determinant (R.vector (order i))
    (R.vector (order (nextIndex R.count atLeastThree i))) < 0

/-- [source] CLS2011 [locator] the exhaustive clockwise ray arrangement in Example 6.4.7.
[relation] EVERY original complete rational surface fan has an ORIGINAL exhaustive clockwise cycle with the exact original wall/adjacent-cone geometry.
[status] statement; unproved [scope] singular complete surfaces are retained; smoothness/projectivity are NOT added as inputs. -/
def existenceStatement : Prop := IsComplete fan → Nonempty (Cycle fan R)

variable (A : Cycle fan R)

/-- [source] CLS2011 [locator] the ORIGINAL minimal generator u_i in Example 6.4.7.
[relation] the actual original primitive vector at the EXACT original cyclic label.
[status] construction [scope] the stored ordering is bijective over all native ray indices. -/
def vector (i : Fin R.count) : Lattice 2 := R.vector (A.order i)

/-- [source] CLS2011 [locator] original minimal generators in Example 6.4.7.
[relation] every ORIGINAL cyclic generator is primitive in the ORIGINAL integral lattice.
[status] proved [scope] inherits native original ray primitivity without imposing a smooth-cone hypothesis. -/
theorem vector_primitive (i : Fin R.count) : PrimitiveLatticeVector (vector fan R A i) :=
  R.primitive (A.order i)

/-- [source] CLS2011 [locator] the complete original enumeration in Example 6.4.7.
[relation] EVERY original native ray index occurs as an ORIGINAL cyclic label.
[status] proved [scope] not merely an injective subset of original rays. -/
theorem exhaustive : Function.Surjective A.order := A.order.surjective

/-- [source] CLS2011 [locator] the nondegenerate original clockwise cycle in Example 6.4.7.
[relation] the ACTUAL original ray count is at least three.
[status] proved conditional on the exact original cycle [scope] its existence from completeness remains a separate target. -/
theorem rayCount_lower (A : Cycle fan R) : 3 ≤ R.count := A.atLeastThree

end Toric.FullBook.ToricSurfaceCycles
