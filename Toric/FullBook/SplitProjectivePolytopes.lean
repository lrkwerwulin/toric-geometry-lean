module

public import Toric.FullBook.ProjectiveTwistSums
public import Toric.FullBook.PolyhedronProjComparison

/-! # The concrete lattice polytope requested in Exercise 7.3.8(c) -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanSchemeStatements

namespace Toric.FullBook.SplitProjectivePolytopes

variable (s r : ℕ) (a : Fin r → ℤ)

/-- [source] CLS2011 [locator] the standard simplices in the hint to Exercise 7.3.8(c).
[relation] vertex zero is zero and each successor is a standard basis vector.
[status] construction [scope] integral simplex coordinates are fixed once and for all. -/
def simplexVertex (n : ℕ) (i : Fin (n + 1)) : Lattice n := Fin.cases 0 (fun j => Pi.single j 1) i

/-- [source] CLS2011 [locator] attach a positive multiple of Delta_s at each vertex of Delta_r, Exercise 7.3.8(c).
[relation] the multiplier is 1 at zero and a_i+1 at the ith positive fiber vertex.
[status] construction [scope] these are the explicitly shifted degrees from part (b). -/
def vertex (i : Fin (r + 1)) (j : Fin (s + 1)) : Lattice (s + r) :=
  BlockLattice.pack (ProjectiveTwistSums.positiveDegree r a i • simplexVertex s j) (simplexVertex r i)

/-- [source] CLS2011 [locator] the requested lattice polytope in Exercise 7.3.8(c).
[relation] the convex hull of all attached scaled-simplex vertices in the original base-first product lattice.
[status] construction [scope] includes every vertex of every attached simplex. -/
def polytope : Set (RealSpace (s + r)) :=
  convexHull ℝ (Set.range (fun ij : Fin (r + 1) × Fin (s + 1) => realize (vertex s r a ij.1 ij.2)))

/-- [source] CLS2011 [locator] the inward facet description of the polytope in Exercise 7.3.8(c).
[relation] the normals are exactly the original split projective-bundle rays.
[status] construction [scope] constants are one on the two zeroth rays and zero on all other rays. -/
def presentation : Polyhedra.HalfspacePresentation (s + r) :=
  ⟨(s + 1) + (r + 1),
    Fin.addCases (fun j => realize (SplitProjectiveRays.baseRay s r a j))
      (fun i => realize (SplitProjectiveRays.fiberRay s r i)),
    Fin.addCases (Fin.cases 1 (fun _ => 0)) (Fin.cases 1 (fun _ => 0))⟩

/-- [source] CLS2011 [locator] Exercise 7.3.8(c), explicit inequalities.
[relation] nonnegative base and fiber coordinates with sum y<=1 and sum x<=1+sum a_i*y_i describe exactly the attached-simplex hull.
[status] statement; unproved [scope] includes the independent halfspace/hull equality. -/
def inequalitiesStatement : Prop := SplitProjectiveRays.Admissible s r a →
  (presentation s r a).carrier = polytope s r a ∧
    ∀ z : RealSpace (s + r), z ∈ polytope s r a ↔
      (∀ j, 0 ≤ BlockLattice.base z j) ∧ (∀ i, 0 ≤ BlockLattice.fiber z i) ∧
      (∑ i, BlockLattice.fiber z i) ≤ 1 ∧
      (∑ j, BlockLattice.base z j) ≤ 1 + ∑ i, (a i : ℝ) * BlockLattice.fiber z i

/-- [source] CLS2011 [locator] Exercise 7.3.8(c), a lattice polytope of the required dimension.
[relation] the explicit hull is an integral polytope of full dimension in the product lattice.
[status] statement; unproved [scope] positivity of all attached scale factors follows from the original admissibility hypothesis. -/
def latticeStatement : Prop := SplitProjectiveRays.Admissible s r a →
  Toric.CLS.Chapter02.Polytopes.LatticePolytope (polytope s r a) ∧
  Toric.CLS.Chapter02.Polytopes.FullDimensional (polytope s r a)

/-- [source] CLS2011 [locator] Exercise 7.3.8(c), the normal fan of the proposed polytope.
[relation] all original split fan cones, not just their rays, equal the actual normal fan.
[status] statement; unproved [scope] fixes the original fan enumeration and every normal cone. -/
def normalFanStatement (A : SplitProjectiveFans.Data s r a) : Prop :=
  SplitProjectiveRays.Admissible s r a →
    (A.fan.cones : Set (Cone (s + r))) = Polyhedra.normalFan (polytope s r a)

/-- [source] CLS2011 [locator] the polytope/normal-fan comparison in Exercise 7.3.8(c).
[relation] exact halfspaces, lattice conditions and original fan equality for the independently defined hull.
[status] structure definition [scope] existence remains a separate target. -/
structure PresentationData (A : SplitProjectiveFans.Data s r a) where
  carrier_eq : (presentation s r a).carrier = polytope s r a
  lattice : Polyhedra.LatticePolyhedron (presentation s r a).carrier
  full : Toric.CLS.Chapter02.Polytopes.FullDimensional (presentation s r a).carrier
  cones : (A.fan.cones : Set (Cone (s + r))) = Polyhedra.normalFan (presentation s r a).carrier

/-- [source] CLS2011 [locator] the normal-fan scheme of the polytope in Exercise 7.3.8(c).
[relation] build the existing exact normal-fan interface from the same original split fan.
[status] construction [scope] no unrelated fan or auxiliary isomorphism is substituted. -/
def normalData (A : SplitProjectiveFans.Data s r a) (D : PresentationData s r a A) :
    PolyhedronFanProjection.Data (presentation s r a) :=
  ⟨D.lattice, D.full, A.fan, D.cones⟩

/-- [source] CLS2011 [locator] the complex structure on the polytope Proj in Exercise 7.3.8(c).
[relation] the original Proj projection followed by the coefficient-field structure of its recession spectrum.
[status] construction [scope] the complex algebra map is fixed. -/
def structureMap : PolyhedronConeAlgebra.space (presentation s r a) ⟶ Spec (CommRingCat.of ℂ) :=
  PolyhedronConeAlgebra.projection (presentation s r a) ≫ Spec.map (CommRingCat.ofHom
    (algebraMap ℂ (PolyhedronConeAlgebra.RecessionRing (presentation s r a))))

/-- [source] CLS2011 [locator] Exercise 7.3.8(c), its actual toric variety.
[relation] the existing chart-constrained normal-fan/Proj comparison gives the original split projective bundle, over C.
[status] statement; unproved [scope] the isomorphism is the composite of the original two geometric comparisons. -/
def schemeComparisonStatement (B : SplitProjectiveGeometry.Realization s r a) : Prop :=
  SplitProjectiveRays.Admissible s r a →
    ∃ (D : PresentationData s r a B.totalFan)
      (hR : PolyhedronFanProjection.RecessionCompatible (presentation s r a)
        (normalData s r a B.totalFan D))
      (C : PolyhedronProjComparison.Comparison (presentation s r a)
        (normalData s r a B.totalFan D) hR B.colimit),
      (C.iso.symm ≪≫ B.spaceIso).hom ≫ B.model.projectiveBundle.projection ≫
        ProjectiveGeometry.projectiveProjection ℂ s = structureMap s r a

end Toric.FullBook.SplitProjectivePolytopes
