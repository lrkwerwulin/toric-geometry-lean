module

public import Toric.FullBook.TautologicalFan
public import Toric.FullBook.PolyhedronProjComparison

/-! # The unbounded lattice polyhedron of CLS Example 7.3.2 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric
open scoped Pointwise

namespace Toric.FullBook.TautologicalPolyhedron

variable (n : ℕ)

/-- [source] CLS2011 [locator] Conv(0,e_1,...,e_n), Example 7.3.2.
[relation] the actual integral vertices in the height-zero hyperplane.
[status] construction [scope] the zeroth vertex is zero; successors are standard base vectors. -/
def vertex (j : Fin (n + 1)) : Lattice (n + 1) :=
  Fin.cases 0 (fun i => ExtendedLattice.pack (Pi.single i 1) 0) j

/-- [source] CLS2011 [locator] Cone(e_(n+1),e_1+e_(n+1),...,e_n+e_(n+1)).
[relation] append height one to the original base simplex vertices.
[status] construction [scope] these same exponents will provide the affine coordinates. -/
def direction (j : Fin (n + 1)) : Lattice (n + 1) := vertex n j + TautologicalFan.vertical n

/-- [source] CLS2011 [locator] the first recession generator in Example 7.3.2.
[relation] the zeroth generator is exactly the positive vertical vector.
[status] proved [scope] also covers n=0. -/
theorem direction_zero : direction n 0 = ExtendedLattice.pack 0 1 := by
  simp [direction, vertex, TautologicalFan.vertical]

/-- [source] CLS2011 [locator] e_i+e_(n+1) in Example 7.3.2.
[relation] every remaining recession generator has standard base coordinate and height one.
[status] proved [scope] equality is in the original integral lattice. -/
theorem direction_succ (j : Fin n) :
    direction n j.succ = ExtendedLattice.pack (Pi.single j 1) 1 := by
  ext i
  refine Fin.lastCases ?_ (fun k => ?_) i <;>
    simp [direction, vertex, TautologicalFan.vertical, ExtendedLattice.pack]

/-- [source] CLS2011 [locator] P in Example 7.3.2 and Exercise 7.3.2(b).
[relation] the literal Minkowski sum of the simplex and the displayed recession cone.
[status] construction [scope] retains all unbounded directions. -/
def polyhedron : Set (RealSpace (n + 1)) :=
  convexHull ℝ (Set.range (fun j => realize (vertex n j))) +
    (coneOf (direction n) : Set (RealSpace (n + 1)))

/-- [source] CLS2011 [locator] the inward halfspaces of P, Example 7.3.2.
[relation] standard coordinate normals followed by (-1,...,-1,1).
[status] construction [scope] the last inequality has constant one. -/
def normal (i : Fin (n + 2)) : Lattice (n + 1) :=
  Fin.lastCases (TautologicalFan.baseRay n 0) (fun j => Pi.single j 1) i

/-- [source] CLS2011 [locator] the polyhedron of Example 7.3.2.
[relation] inequalities x_i>=0, h>=0, and sum x_i<=1+h.
[status] construction [scope] equality with the literal Minkowski sum is separately required. -/
def presentation : Polyhedra.HalfspacePresentation (n + 1) :=
  ⟨n + 2, fun i => realize (normal n i), Fin.lastCases 1 (fun _ => 0)⟩

/-- [source] CLS2011 [locator] the halfspace description of the displayed Minkowski sum.
[relation] the independently defined presentation and polyhedron agree.
[status] statement; unproved [scope] neither representation is silently substituted for the other. -/
def presentationStatement : Prop := (presentation n).carrier = polyhedron n

/-- [source] CLS2011 [locator] Example 7.3.2, lattice vertices and full dimension.
[relation] P is a full-dimensional lattice polyhedron with exactly the displayed vertices.
[status] statement; unproved [scope] includes n=0, when the simplex is a single point and P is a ray. -/
def latticeStatement : Prop :=
  Polyhedra.LatticePolyhedron (polyhedron n) ∧
  Toric.CLS.Chapter02.Polytopes.FullDimensional (polyhedron n) ∧
  Toric.CLS.Chapter02.Polytopes.vertices (polyhedron n) = Set.range (fun j => realize (vertex n j))

/-- [source] CLS2011 [locator] the recession cone of P in Example 7.3.2.
[relation] the full recession set is the displayed cone, whose dual is the actual fan support cone.
[status] statement; unproved [scope] no bounded-polytope replacement is used. -/
def recessionStatement : Prop :=
  Polyhedra.recessionDirections (polyhedron n) = (coneOf (direction n) : Set (RealSpace (n + 1))) ∧
  dualCone (coneOf (direction n)) = TautologicalFan.supportCone n

/-- [source] CLS2011 [locator] Example 7.3.2 and Exercise 7.3.2(b).
[relation] the original fan is exactly the normal fan of the original Minkowski-sum polyhedron.
[status] statement; unproved [scope] all faces and actual vertex normal cones are included. -/
def normalFanStatement (A : TautologicalFan.Data n) : Prop :=
  (A.fan.cones : Set (Cone (n + 1))) = Polyhedra.normalFan (polyhedron n)

end Toric.FullBook.TautologicalPolyhedron
