module

public import Toric.FullBook.NonprojectiveThreefoldCalculations
public import Toric.FullBook.MinkowskiNormalFans
public import Toric.FullBook.ToricSupportFunctions

/-! # Exact source subdivision, truncated cube and the combined normal fan -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.PolytopeSupportStatements

namespace Toric.FullBook.NonprojectiveThreefoldFans

open CLS.Chapter02.Polytopes NonprojectiveThreefoldCalculations

/-- [source] CLS2011 [locator] literal ten vertices ofExercise6.2.6(a).
[relation] ACTUAL original real convex hull of ALL ten printed lattice points.
[status] construction [scope] no substituted abstract polytope or supplied equality witness. -/
def polytope : Set (RealSpace 3) := convexHull ℝ (Set.range (fun i : Fin 10 => realize (vertex i)))

/-- [source] CLS2011 [locator] original ray inequalities for6.2.9.
[relation] ACTUAL original cube0<=x_i<=2 truncated by x1+x2+x3>=1.
[status] construction [scope] algebraic derived description; actual equality to P_D/printed hull is targeted separately. -/
def cutCube : Set (RealSpace 3) :=
  {m | (∀ i : Fin 3, 0 ≤ m i ∧ m i ≤ 2) ∧ 1 ≤ m 0 + m 1 + m 2}

/-- [source] CLS2011 [locator] original cone unions in6.2.9/Exercise6.2.6(b).
[relation] the THREE ordered groups of THREE original source cones.
[status] construction [scope] all nine original positive-orthant pieces retained. -/
def group : Fin 3 → Fin 3 → Fin 16 := ![![0,1,2],![3,4,5],![6,7,8]]

/-- [source] CLS2011 [locator] original equal-character cone groups of6.2.9.
[relation] common original characters e3,e1,e2, in group order.
[status] construction [scope] not an arbitrary label for an unknown local function. -/
def groupPart : Fin 3 → Lattice 3 := ![![0,0,1],![1,0,0],![0,1,0]]

/-- [source] CLS2011 [locator] original local-character identities in6.2.9/Exercise6.2.6(b).
[relation] EVERY group has exactly its specified common original character.
[status] proved [scope] all nine actual integer vectors, including printed first-group e3. -/
theorem group_parts : ∀ i j : Fin 3, parts (group i j) = groupPart i := by decide

/-- [source] CLS2011 [locator] the combined cones in6.2.9.
[relation] three original cones(e1,e2,d),(e2,e3,d),(e3,e1,d) and the SAME other seven orthants.
[status] construction [scope] original a,b,c rays are removed from the target fan, not silently kept as extremal target rays. -/
def combinedIndices : Fin 10 → Fin 3 → Fin 10 :=
  ![![0,2,9],![2,4,9],![4,0,9],![1,2,4],![0,3,4],![1,3,4],
    ![0,2,5],![1,2,5],![0,3,5],![1,3,5]]

/-- [source] CLS2011 [locator] normal-fan coarsening of6.2.9.
[relation] actual nonnegative hull of each original combined triple.
[status] construction [scope] actual normal-fan equality and unions remain separate targets. -/
def combinedCone (i : Fin 10) : Cone 3 := coneOf (fun j : Fin 3 => ray (combinedIndices i j))

/-- [source] CLS2011 [locator] first three combined-cone labels of6.2.9.
[relation] each positive group maps to its exact original combined-cone index.
[status] construction [scope] native original coordinates unchanged. -/
def combinedIndex : Fin 3 → Fin 10 := ![0,1,2]

/-- [source] CLS2011 [locator] original(P1)^3 fan of6.1.17.
[relation] all EIGHT signed coordinate orthants in the original lattice.
[status] construction [scope] no projective-space fan replaces the product fan. -/
def cubeIndices : Fin 8 → Fin 3 → Fin 10 :=
  ![![0,2,4],![1,2,4],![0,3,4],![1,3,4],![0,2,5],![1,2,5],![0,3,5],![1,3,5]]

/-- [source] CLS2011 [locator] original product fan and its first-orthant point in6.1.17/6.2.9.
[relation] actual original coordinate cone, indexZERO the positive orthant.
[status] construction [scope] the actual center subscheme is constructed from this cone below. -/
def cubeCone (i : Fin 8) : Cone 3 := coneOf (fun j : Fin 3 => ray (cubeIndices i j))

/-- [source] CLS2011 [locator] actual all-face fans of6.1.17 and6.2.9.
[relation] collection of ALL exposed cone faces of the specified original maximal supports.
[status] construction [scope] lower-dimensional and zero cones included; ordinary fan axioms are separate. -/
def allFaces {m : ℕ} (C : Fin m → Cone 3) : Set (Cone 3) :=
  {F | ∃ i : Fin m, CLS.Chapter01.Cones.IsFace F (C i)}

/-- [source] CLS2011 [locator] real support functions and Definition6.1.12 used in6.1.17.
[relation] book upper-convexity and precisely the ACTUAL original maximal cones as equality regions of real linear pieces.
[status] definition [scope] ALL actual REAL support functions, not only integral Cartier slopes or arbitrary supplied values. -/
def RealStrictlyConvex (fan : FiniteRationalFan 3)
    (f : ToricSupportFunctions.supportFunctions fan) : Prop :=
  ToricPositivity.SourceConvex (fanSupport fan) f.val ∧
    ∀ C : ConeIndex fan, IsMaximalCone fan C.val → ∃ m : RealSpace 3,
      ∀ x : fanSupport fan, (f.val x = realPairing m x.val ↔ x.val ∈ C.val)

variable (A : Data) (M : Models A)

/-- [source] CLS2011 [locator] written original e2/a incidence, absent e1/b incidence and cyclic symmetry in6.1.17.
[relation] ALL THREE original present ray pairs lie in actual native cones and NONE of the original cyclic forbidden pairs lies in ANY actual native cone.
[status] statement; unproved [scope] native cone membership of actual original vectors, not an arbitrary graph or supplied strict-cycle conclusion. -/
def incidenceStatement : Prop :=
  let present : Fin 3 → Fin 2 → Fin 10 := ![![2,6],![4,7],![0,8]]
  let absent : Fin 3 → Fin 2 → Fin 10 := ![![0,7],![2,8],![4,6]]
  (∀ i : Fin 3, ∃ C : ConeIndex A.fan,
    ∀ j : Fin 2, realize (ray (present i j)) ∈ C.val) ∧
  ∀ i : Fin 3, ¬ ∃ C : ConeIndex A.fan,
    ∀ j : Fin 2, realize (ray (absent i j)) ∈ C.val

/-- [source] CLS2011 [locator] complete smooth original fan in6.1.17/Exercise6.1.7.
[relation] native source collection is EXACTLY all faces of the sixteen original supports, smooth and complete.
[status] statement; unproved [scope] finite determinant proofs do not replace actual native smoothness or incidence. -/
def sourceStatement : Prop :=
  (A.fan.cones : Set (Cone 3)) = allFaces sourceCone ∧ IsSmooth A.fan ∧ IsComplete A.fan ∧
    incidenceStatement A

/-- [source] CLS2011 [locator] no strictly convex support function in6.1.17.
[relation] no REAL native original support function is strictly convex; nor any original integral local Cartier support function.
[status] statement; unproved [scope] the finite cyclic identities/order contradiction are proved separately, and the actual fan-to-cycle argument is not assumed as a field. -/
def nonStrictStatement : Prop :=
  (∀ f : ToricSupportFunctions.supportFunctions A.fan, ¬ RealStrictlyConvex A.fan f) ∧
    ∀ a : DivisorCoefficients A.rays, ∀ d : LocalCartierData A.fan A.rays a,
      ¬ ToricPositivity.StrictlyConvexSupport d

/-- [source] CLS2011 [locator] original P_D and TEN vertices inExercise6.2.6(a).
[relation] exact actual native coefficient polyhedron, printed convex hull/truncated cube, ALL vertexhood and actual original real ray minima.
[status] statement; unproved [scope] the literal ten points are not declared vertices by definition; native vertexhood and both full-set equalities are required. -/
def polytopeStatement : Prop :=
  LatticePolytope polytope ∧ FullDimensional polytope ∧
  polytope = cutCube ∧ coefficientPolyhedron A.rays (coefficients A) = polytope ∧
  {v : RealSpace 3 | IsVertex polytope v} = Set.range (fun i : Fin 10 => realize (vertex i)) ∧
  ∀ j : Fin 10, PolytopeDivisors.minimumFunction polytope (realize (ray j)) = -(weights j : ℝ)

/-- [source] CLS2011 [locator] ALL cone combinations and nondegenerate normal fan in6.2.9/Exercise6.2.6(b).
[relation] actual original coefficient-polytope normal fan is EXACTLY all faces of the combined supports; source refines it, and EACH stated triple has actual set union equal to the original combined cone.
[status] statement; unproved [scope] normal fan is computed from the actual original P_D, not defined to be the desired ten cones. -/
def normalFanStatement : Prop :=
  DegenerateNormalFans.normalFan (coefficientPolyhedron A.rays (coefficients A)) =
    allFaces combinedCone ∧
  GeneralizedFans.IsNondegenerate
    (DegenerateNormalFans.normalFan (coefficientPolyhedron A.rays (coefficients A))) ∧
  FanSubdivisions.IsRefinement (A.fan.cones : Set (Cone 3))
    (DegenerateNormalFans.normalFan (coefficientPolyhedron A.rays (coefficients A))) ∧
  (∀ i : Fin 3,
    (⋃ j : Fin 3, (sourceCone (group i j) : Set (RealSpace 3))) =
      (combinedCone (combinedIndex i) : Set (RealSpace 3))) ∧
  ∀ i j : Fin 3, M.data.linearPart (M.cone (group i j)) = groupPart i

/-- [source] CLS2011 [locator] actual normal-fan target and original product fan in6.2.9.
[relation] native realizations with EXACT original combined and product cone collections, and exact positive-orthant center cone.
[status] structure definition [scope] no P_D equality, scheme map, blowup, projectivity, properness or generation is a field. Existence is an output. -/
structure Target where
  fan : FiniteRationalFan 3
  cones : (fan.cones : Set (Cone 3)) = allFaces combinedCone
  baseFan : FiniteRationalFan 3
  baseCones : (baseFan.cones : Set (Cone 3)) = allFaces cubeCone
  center : ConeIndex baseFan
  center_eq : center.val = cubeCone 0

/-- [source] CLS2011 [locator] exact native normal-fan and product presentations of6.2.9.
[relation] target realizes actual P_D normal fan and actual smooth complete original combined/product fans, with both original refinements.
[status] statement; unproved [scope] all native target witnesses are existential conclusions in the source wrapper. -/
def targetStatement (B : Target) : Prop :=
  (B.fan.cones : Set (Cone 3)) =
    DegenerateNormalFans.normalFan (coefficientPolyhedron A.rays (coefficients A)) ∧
  IsSmooth B.fan ∧ IsComplete B.fan ∧ IsSmooth B.baseFan ∧ IsComplete B.baseFan ∧
  FanSubdivisions.IsRefinement (A.fan.cones : Set (Cone 3)) (B.fan.cones : Set (Cone 3)) ∧
  FanSubdivisions.IsRefinement (B.fan.cones : Set (Cone 3)) (B.baseFan.cones : Set (Cone 3))

/-- [source] CLS2011 [locator] original6.1.17/6.2.9 and polytope/cone clauses ofExercise6.2.6.
[relation] ALL original source/local/target models, actual no-strict-support, exact polytope/vertices/minima and normal-fan cone combinations exist.
[status] statement; unproved [scope] no technical certificate or desired equality is supplied as a premise. -/
def originalInputStatement : Prop :=
  ∃ (A : Data) (M : Models A) (B : Target), sourceStatement A ∧ nonStrictStatement A ∧
    polytopeStatement A ∧ normalFanStatement A M ∧ targetStatement A B

end Toric.FullBook.NonprojectiveThreefoldFans
