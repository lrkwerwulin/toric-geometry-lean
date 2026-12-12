module

public import Toric.FullBook.HexagonMinkowskiCalculations

/-! # Actual original convex polytopes and Q+Qprime=2P

The complement is the LITERAL four-vertex convex hull printed in
Exercise6.2.8(b). Its equality with the previously inferred segment sum is
required separately, rather than treating a missing figure as evidence.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric
open Toric.FanoMirrorStatements Toric.PolytopeSupportStatements

namespace Toric.FullBook.HexagonMinkowskiPolytopes

open CLS.Chapter02.Polytopes HexagonMinkowskiCalculations

/-- [source] CLS2011 [locator] LITERAL Qprime in Exercise6.2.8(b).
[relation] ACTUAL convex hull of ORIGINAL points0,e2,2e1+2e2,2e1+3e2.
[status] construction [scope] original printed coordinates retained, not inferred from Figure13. -/
def complement : Set (RealSpace 2) :=
  convexHull ℝ {(0 : RealSpace 2), ![0,1], ![2,2], ![2,3]}

/-- [source] CLS2011 [locator] original P,Q of6.2.12/16 and Qprime ofExercise6.2.8(b).
[relation] the SAME native original hexagon/rectangle and LITERAL original complementary convex hull.
[status] construction [scope] cases0,1,2 align exactly with all native coefficient/local character rows. -/
def polytope : Fin 3 → Set (RealSpace 2) :=
  ![CLS.Chapter02.NormalFans.hexagon, MinkowskiNormalFans.rectangle, complement]

/-- [source] CLS2011 [locator] original clockwise consecutive primitive normals of6.2.16.
[relation] ALL six ORIGINAL adjacent determinants equal minusONE.
[status] proved [scope] exact integer orientation/unimodularity calculation; native whole-fan smoothness is separately targeted. -/
theorem adjacent_determinants : ∀ i : Fin 6,
    ray i 0 * ray (next i) 1 - ray i 1 * ray (next i) 0 = -1 := by decide

variable (A : Data)

/-- [source] CLS2011 [locator] original canonical P coefficient family used to compare actual divisors inExercise6.2.8.
[relation] caseZERO coefficients are EXACTLY the original native facet coefficient family defining D_P.
[status] proved [scope] equality of actual native functions, not an unnamed isomorphic coefficient space. -/
theorem original_coefficients : coefficients A 0 = A.polytope.coefficients := by
  funext ρ
  exact (A.coefficient_formula ρ).symm

/-- [source] CLS2011 [locator] actual original normal fan of6.2.16.
[relation] EXACT all-face native fan on the six original consecutive cone supports, smooth and complete.
[status] statement; unproved [scope] coordinates and clockwise order are original; finite determinant proof alone is not used as a definition of native smoothness. -/
def fanStatement : Prop :=
  (A.polytope.fan.cones : Set (Cone 2)) =
    {C | ∃ i : Fin 6, CLS.Chapter01.Cones.IsFace C (cyclicCone i)} ∧
  IsSmooth A.polytope.fan ∧ IsComplete A.polytope.fan

/-- [source] CLS2011 [locator] actual polytope/divisor recipe in6.2.16 and Exercise6.2.8.
[relation] ALL original hulls/native coefficient polyhedra/actual minimum values, LITERAL complement identity and ACTUAL Minkowski equality Q+Qprime=2P.
[status] statement; unproved [scope] no affine functional, substitute convex set or polyhedron equality is assumed as a data field. Original P,Q,Qprime and ALL native source rays retained. -/
def polytopeStatement : Prop :=
  (∀ k : Fin 3, LatticePolytope (polytope k) ∧ FullDimensional (polytope k)) ∧
  (∀ k : Fin 3, polytope k = convexHull ℝ (Set.range (fun i : Fin 6 => realize (parts k i)))) ∧
  (∀ k : Fin 3, coefficientPolyhedron A.polytope.rays (coefficients A k) = polytope k) ∧
  (∀ k : Fin 3, ∀ ρ : Fin A.polytope.rays.count,
    -(coefficients A k ρ : ℝ) = PolytopeDivisors.minimumFunction (polytope k)
      (realize (A.polytope.rays.vector ρ))) ∧
  complement = MinkowskiNormalFans.rectangleComplement ∧
  minkowskiSum (polytope 1) (polytope 2) = dilate (2 : ℝ) (polytope 0) ∧
  coefficientPolyhedron A.polytope.rays
    (fun ρ => coefficients A 1 ρ + coefficients A 2 ρ) = dilate (2 : ℝ) (polytope 0) ∧
  MinkowskiNormalFans.NMinkowskiSummand (polytope 1) (polytope 0) ∧
  MinkowskiNormalFans.NMinkowskiSummand (polytope 2) (polytope 0) ∧
  MinkowskiNormalFans.Refines (A.polytope.fan.cones : Set (Cone 2))
    (DegenerateNormalFans.normalFan (polytope 1)) ∧
  MinkowskiNormalFans.Refines (A.polytope.fan.cones : Set (Cone 2))
    (DegenerateNormalFans.normalFan (polytope 2))

/-- [source] CLS2011 [locator] Example6.2.16 and convex-set/Minkowski clauses ofExercise6.2.8(b).
[relation] the ORIGINAL indexed hexagon fan has ALL actual native local models and exact original fan/polytope/minimum/Minkowski comparisons.
[status] statement; unproved [scope] all source data/models are outputs; raw incorrect coefficient vector is not silently substituted for the accepted one. -/
def originalInputStatement : Prop :=
  ∃ A : Data, Nonempty (Models A) ∧ fanStatement A ∧ polytopeStatement A

end Toric.FullBook.HexagonMinkowskiPolytopes
