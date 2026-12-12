module

public import Toric.FullBook.PolyhedronProjComparison
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-! # The explicit unbounded polygon of CLS Example 7.1.12

All coordinates below are given by the source's written inequalities.
No coordinates are inferred from the unavailable figure.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory AlgebraicGeometry

namespace Toric.FullBook.PolyhedronHalfStripExample

open PolyhedronConeLattice PolyhedronConeAlgebra
open Toric.CLS.Chapter02.Polytopes

/-- [source] CLS2011 [locator] Example 7.1.12.
[relation] inward integral normals to x<=2, y>=0, y<=2 and y>=x-1, in that order.
[status] construction [scope] source coordinates come from the explicit inequalities, not its figure. -/
def normals : Fin 4 → Lattice 2 := ![![-1, 0], ![0, 1], ![0, -1], ![-1, 1]]

/-- [source] CLS2011 [locator] Example 7.1.12.
[relation] the exact four-halfspace presentation of the source's polygon.
[status] construction [scope] the polygon is unbounded in the negative x direction. -/
def presentation : Polyhedra.HalfspacePresentation 2 :=
  ⟨4, fun i => realize (normals i), ![2, 0, 2, 1]⟩

/-- [source] CLS2011 [locator] Example 7.1.12.
[relation] the actual polygon defined by the four inequalities.
[status] construction [scope] no bounded convex hull replaces the polygon. -/
def polygon : Set (RealSpace 2) := presentation.carrier

/-- [source] CLS2011 [locator] Example 7.1.12, displayed inequalities.
[relation] the halfspace presentation has exactly the stated coordinate formula.
[status] proved [scope] all four inequalities are retained. -/
theorem mem_polygon (x : RealSpace 2) :
    x ∈ polygon ↔ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 ∧ x 0 - 1 ≤ x 1 := by
  change (∀ i : Fin 4, -(![2, 0, 2, 1] : Fin 4 → ℝ) i ≤
    realPairing x (realize (normals i))) ↔ _
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    have h₃ := h 3
    norm_num [presentation, normals, realize, realPairing, Fin.sum_univ_two] at h₀ h₁ h₂ h₃
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h₀, h₁, h₂, h₃⟩ i
    fin_cases i <;> norm_num [presentation, normals, realize, realPairing, Fin.sum_univ_two] <;>
      linarith

/-- [source] CLS2011 [locator] Example 7.1.12, the three displayed vertices.
[relation] the exact ordered lattice points (1,0), (2,1), (2,2).
[status] construction [scope] completeness of this vertex list is stated separately. -/
def vertex : Fin 3 → Lattice 2 := ![![1, 0], ![2, 1], ![2, 2]]

/-- [source] CLS2011 [locator] Example 7.1.12.
[relation] the three stated vertices belong to the actual unbounded polygon.
[status] proved [scope] this membership check is not a proof of the vertex enumeration. -/
theorem vertex_mem (i : Fin 3) : realize (vertex i) ∈ polygon := by
  rw [mem_polygon]
  fin_cases i <;> norm_num [vertex]

/-- [source] CLS2011 [locator] Example 7.1.12.
[relation] exact enumeration of the real vertex set.
[status] statement; unproved [scope] absence of other vertices is part of the target. -/
def verticesStatement : Prop := vertices polygon = Set.range (fun i => realize (vertex i))

/-- [source] CLS2011 [locator] Example 7.1.12.
[relation] the polygon is full dimensional and lattice in the book's sense.
[status] statement; unproved [scope] the actual recession cone and all vertices are constrained by these predicates. -/
def latticeStatement : Prop := Polyhedra.LatticePolyhedron polygon ∧ FullDimensional polygon

/-- [source] CLS2011 [locator] Example 7.1.12, recession cone C.
[relation] the negative horizontal ray is the exact recession set.
[status] statement; unproved [scope] includes every real recession direction. -/
def recessionStatement : Prop :=
  Polyhedra.recessionDirections polygon = {v | v 0 ≤ 0 ∧ v 1 = 0}

/-- [source] CLS2011 [locator] Example 7.1.12, normal fan.
[relation] the maximal normal cones obtained from the active inward normals at each stated vertex.
[status] construction [scope] the order matches the ordered vertex list. -/
def maximalCone : Fin 3 → Cone 2 :=
  ![coneOf ![normals 1, normals 3], coneOf ![normals 0, normals 3],
    coneOf ![normals 0, normals 2]]

/-- [source] CLS2011 [locator] Example 7.1.12, normal fan.
[relation] the actual normal fan consists of all faces of the three specified cones.
[status] statement; unproved [scope] includes lower-dimensional cones, not only the displayed maximal cones. -/
def normalFanStatement : Prop :=
  Polyhedra.normalFan polygon = {C | ∃ i : Fin 3, C.IsFaceOf (maximalCone i)}

/-- [source] CLS2011 [locator] Example 7.1.12, support and its maximal vector subspace.
[relation] the support is the negative horizontal halfspace with vertical lineality.
[status] statement; unproved [scope] the halfspace is allowed to contain a nonzero line. -/
def supportStatement : Prop :=
  {u | ∃ C ∈ Polyhedra.normalFan polygon, u ∈ C} = {u | u 0 ≤ 0}

/-- [source] CLS2011 [locator] U_P is the affine line in Example 7.1.12.
[relation] the generator of the actual integral recession monoid is (-1,0).
[status] construction [scope] the semigroup character supplies the affine coordinate. -/
def recessionGenerator : recessionMonoid presentation :=
  ⟨![-1, 0], by
    change ∀ i : Fin 4, 0 ≤ realPairing (realize (![-1, 0] : Lattice 2)) (realize (normals i))
    intro i
    fin_cases i <;> norm_num [presentation, normals, realPairing, realize, Fin.sum_univ_two]⟩

/-- [source] CLS2011 [locator] U_P is the affine line in Example 7.1.12.
[relation] the exact coordinate-ring map C[t] to C[C intersect M] sends t to chi^(-1,0).
[status] construction [scope] fixes the coordinate rather than choosing an arbitrary affine-line identification. -/
def lineAlgebraMap : Polynomial ℂ →ₐ[ℂ] RecessionRing presentation :=
  Polynomial.aeval (chi recessionGenerator)

/-- [source] CLS2011 [locator] U_P is the affine line in Example 7.1.12.
[relation] the actual spectrum map induced by the prescribed affine coordinate.
[status] construction [scope] its being an isomorphism remains a theorem target. -/
def lineMap : affineBase presentation ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  Spec.map (CommRingCat.ofHom lineAlgebraMap.toRingHom)

/-- [source] CLS2011 [locator] U_P is isomorphic to C in Example 7.1.12.
[relation] the specified coordinate map is an isomorphism of schemes.
[status] statement; unproved [scope] the quotient-lattice identification is represented by the canonical recession coordinate. -/
def lineIsoStatement : Prop := IsIso lineMap

end Toric.FullBook.PolyhedronHalfStripExample
