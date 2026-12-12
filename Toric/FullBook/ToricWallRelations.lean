module

public import Toric.FullBook.ConeMultiplicities
public import Toric.FullBook.ToricRayClasses

/-! # Original simplicial wall-ray layouts and actual wall-relation vectors -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements
open scoped Classical

namespace Toric.FullBook.ToricWallRelations

variable {n : ℕ} (fan : FiniteRationalFan n) (R : RayEnumeration fan) (W : ToricWalls.Wall fan)

/-- [source] CLS2011 [locator] the ORIGINAL ray arrangement (6.4.3).
[relation] the two ORIGINAL full cones have exactly the common wall rays plus their distinct original opposite rays.
[status] structure definition [scope] every finite ray set comes from the original cone membership, not an arbitrary list or a freely supplied n+1 tuple. Existence under simpliciality is a conclusion. -/
structure Layout where
  leftRay : Fin R.count
  rightRay : Fin R.count
  distinct : leftRay ≠ rightRay
  leftOutside : leftRay ∉ PrimitiveRelations.coneRays fan R W.face
  rightOutside : rightRay ∉ PrimitiveRelations.coneRays fan R W.face
  leftRays : PrimitiveRelations.coneRays fan R W.left =
    insert leftRay (PrimitiveRelations.coneRays fan R W.face)
  rightRays : PrimitiveRelations.coneRays fan R W.right =
    insert rightRay (PrimitiveRelations.coneRays fan R W.face)

variable (A : Layout fan R W)

/-- [source] CLS2011 [locator] {rho_1,...,rho_(n+1)} in Proposition 6.4.4(a).
[relation] the ACTUAL original opposite rays together with ALL original shared wall rays.
[status] construction [scope] retains exactly the ray sets of the original two cones. -/
def support : Finset (Fin R.count) :=
  insert A.leftRay (insert A.rightRay (PrimitiveRelations.coneRays fan R W.face))

/-- [source] CLS2011 [locator] wall relation (6.4.4).
[relation] an ORIGINAL real coefficient vector supported on the ORIGINAL wall union, with positive coefficients on BOTH opposite rays and exact original primitive-vector zero equation.
[status] structure definition [scope] real coefficients permit every positive rescaling in the source. Intersection numbers are independently constructed, not fields of this relation. -/
structure Relation where
  coefficient : Fin R.count → ℝ
  outside : ∀ ρ, ρ ∉ support fan R W A → coefficient ρ = 0
  leftPositive : 0 < coefficient A.leftRay
  rightPositive : 0 < coefficient A.rightRay
  equation : ToricRayClasses.alphaStar fan R coefficient = 0

/-- [source] CLS2011 [locator] the simplicial ray labeling and wall relation before Proposition 6.4.4.
[relation] every ORIGINAL simplicial fan wall has its ORIGINAL opposite-ray layout and a positive actual wall-relation vector.
[status] statement; unproved [scope] no completeness, convex-support or projectivity hypothesis is added. -/
def existenceStatement : Prop := ToricDivisors.IsSimplicial fan →
  ∃ A : Layout fan R W, Nonempty (Relation fan R W A)

/-- [source] CLS2011 [locator] uniqueness up to a positive constant before Proposition 6.4.4.
[relation] ANY two ORIGINAL wall-relation coefficient vectors for the SAME original layout differ by ONE strictly positive real scalar on EVERY original ray coordinate.
[status] statement; unproved [scope] includes the zero coordinates outside the original wall union and preserves both positive opposite-ray signs. -/
def uniquenessStatement : Prop := ToricDivisors.IsSimplicial fan →
  ∀ q t : Relation fan R W A, ∃ c : ℝ, 0 < c ∧ ∀ ρ, t.coefficient ρ = c * q.coefficient ρ

end Toric.FullBook.ToricWallRelations
