module

public import Toric.FullBook.HirzebruchBpfCalculations
public import Toric.FullBook.BasepointFreeNormalFans

/-! # Exact original merged cones and the degenerate H2 normal fan

The original fixed ray supports determine all unions independently of the
missing figures' sigma numbering. The three-cone count is a count of ACTUAL
maximal normal cones, not a list defined to have cardinality three.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.PolytopeSupportStatements

namespace Toric.FullBook.HirzebruchBpfNormalFans

open HirzebruchBpfCalculations

/-- [source] CLS2011 [locator] the THREE maximal normal cones of P_(D4) in Example6.2.6.
[relation] EXACT original supports cone(u1,u3),cone(u3,u4),cone(u4,u1).
[status] construction [scope] source labels are retained; the missing sigma-number orientation is not assumed. -/
def triangleMaximal : Fin 3 → Cone 2 :=
  ![HirzebruchFans.adjacentCone 2 0 2, cyclicCone 2, cyclicCone 3]

/-- [source] CLS2011 [locator] actual normal-fan coarsening for D4 in Example6.2.6.
[relation] ALL actual exposed faces of the THREE specified original merged cone supports.
[status] construction [scope] its equality with the ACTUAL divisor-polytope normal fan is a separate target. -/
def triangleFan : Set (Cone 2) :=
  {C | ∃ i : Fin 3, CLS.Chapter01.Cones.IsFace C (triangleMaximal i)}

/-- [source] CLS2011 [locator] the positive original half-space of the segment normal fan in Example6.2.6.
[relation] ACTUAL nonnegative dual of the original e1 ray.
[status] construction [scope] includes ALL original vertical lineality directions. -/
def positiveHalfspace : Cone 2 := dualCone (coneOf (fun _ : Fin 1 => (![1,0] : Lattice 2)))

/-- [source] CLS2011 [locator] the negative original half-space in Examples6.2.6/10.
[relation] ACTUAL nonnegative dual of the original minus-e1 ray.
[status] construction [scope] no strongly-convex approximation is substituted. -/
def negativeHalfspace : Cone 2 := dualCone (coneOf (fun _ : Fin 1 => (![-1,0] : Lattice 2)))

/-- [source] CLS2011 [locator] common hyperplane of the degenerate segment normal fan in6.2.6/10.
[relation] the ACTUAL kernel of the original first-coordinate pairing.
[status] construction [scope] the whole original vertical real subspace is retained. -/
def vertical : Submodule ℝ (RealSpace 2) := (realPairing (![1,0] : RealSpace 2)).ker

/-- [source] CLS2011 [locator] degenerate normal fan in Examples6.2.6/10.
[relation] EXACT two original half-spaces and their ACTUAL common hyperplane.
[status] construction [scope] equality with each ACTUAL original divisor-polytope normal fan is independently required. -/
def segmentFan : Set (Cone 2) :=
  {positiveHalfspace, negativeHalfspace, vertical.restrictScalars (Nonneg ℝ)}

variable (A : HirzebruchFans.Data 2)

/-- [source] CLS2011 [locator] ALL cone-combining and degeneration clauses of Example6.2.6 and normal-fan clause of6.2.10.
[relation] EXACT actual normal-fan sets, ALL original merged-cone unions, genuine three-maximal-cone count, full generalized degeneracy/minimal-lineality and original refinements.
[status] statement; unproved [scope] source maximal cones are fixed by their original ray supports, valid for BOTH sigma-number orientations consistent with written equalities. No missing-figure visual claim. -/
def normalFanStatement : Prop :=
  polytopeStatement A ∧ IsComplete A.fan ∧
  DegenerateNormalFans.normalFan (coefficientPolyhedron A.rays (coefficients A 0)) = triangleFan ∧
  CLS.Chapter02.NormalFans.CompleteFan triangleFan ∧
  (let S := DegenerateNormalFans.normalFan (coefficientPolyhedron A.rays (coefficients A 0))
   {C : Cone 2 | CLS.Chapter02.NormalFans.MaximalConeIn S C} = Set.range triangleMaximal ∧
   {C : Cone 2 | CLS.Chapter02.NormalFans.MaximalConeIn S C}.Finite ∧
   {C : Cone 2 | CLS.Chapter02.NormalFans.MaximalConeIn S C}.ncard = 3) ∧
  ((triangleMaximal 0 : Cone 2) : Set (RealSpace 2)) =
    (cyclicCone 0 : Set (RealSpace 2)) ∪ (cyclicCone 1 : Set (RealSpace 2)) ∧
  DegenerateNormalFans.normalFan (coefficientPolyhedron A.rays (coefficients A 1)) = segmentFan ∧
  DegenerateNormalFans.normalFan (coefficientPolyhedron A.rays (coefficients A 2)) = segmentFan ∧
  GeneralizedFans.IsComplete segmentFan ∧ ¬ CLS.Chapter02.NormalFans.IsFan segmentFan ∧
  (GeneralizedFans.minimalCone segmentFan : Set (RealSpace 2)) = (vertical : Set (RealSpace 2)) ∧
  (positiveHalfspace : Set (RealSpace 2)) =
    (cyclicCone 1 : Set (RealSpace 2)) ∪ (cyclicCone 2 : Set (RealSpace 2)) ∧
  (negativeHalfspace : Set (RealSpace 2)) =
    (cyclicCone 3 : Set (RealSpace 2)) ∪ (cyclicCone 0 : Set (RealSpace 2)) ∧
  MinkowskiNormalFans.Refines (A.fan.cones : Set (Cone 2)) triangleFan ∧
  MinkowskiNormalFans.Refines (A.fan.cones : Set (Cone 2)) segmentFan

/-- [source] CLS2011 [locator] Example6.2.6, with all original fan/Cartier presentation existence concluded.
[relation] the ORIGINAL H2 has exact native all-face Cartier models and ALL actual polytope/normal-fan comparisons.
[status] statement; unproved [scope] this is a closed original-input proposition; the actual P1 scheme comparison and divisor pullback are separate geometric targets. -/
def originalInputStatement : Prop :=
  ∃ A : HirzebruchFans.Data 2, Nonempty (Models A) ∧ normalFanStatement A

end Toric.FullBook.HirzebruchBpfNormalFans
