module

public import Toric.FullBook.SplitProjectivePolytopes
public import Toric.FullBook.CayleyPolytopes
public import Toric.CLS.Chapter02.Scrolls

/-! # The truncated-prism polytope and its exact coordinates in Exercise 7.3.7 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric
open scoped BigOperators

namespace Toric.FullBook.ScrollPolytopes

variable (r : ℕ) (d : Fin (r + 1) → ℕ)

/-- [source] CLS2011 [locator] the integers in Exercise 7.3.7.
[relation] the n=r+1 degrees are positive and nondecreasing.
[status] definition [scope] r=0 is allowed, giving a rational normal curve. -/
def Admissible : Prop := (∀ i, 0 < d i) ∧ Monotone d

/-- [source] CLS2011 [locator] the 2n vertices in Exercise 7.3.7.
[relation] the lower and upper endpoints over each standard-simplex vertex, with the length direction FIRST.
[status] construction [scope] matches the source ordering R times R^r. -/
def vertex (i : Fin (r + 1)) (upper : Bool) : Lattice (1 + r) :=
  BlockLattice.pack (fun _ : Fin 1 => if upper then (d i : ℤ) else 0)
    (SplitProjectivePolytopes.simplexVertex r i)

/-- [source] CLS2011 [locator] P_(d_0,...,d_r), Exercise 7.3.7.
[relation] the actual convex hull of the displayed integral endpoints.
[status] construction [scope] its lattice and facet properties are separately stated. -/
def polytope : Set (RealSpace (1 + r)) :=
  convexHull ℝ (Set.range (fun p : Fin (r + 1) × Bool => realize (vertex r d p.1 p.2)))

/-- [source] CLS2011 [locator] the relation between Exercises 7.3.7 and 7.3.9.
[relation] the original truncated prism is the Cayley hull of the original intervals [0,d_i].
[status] statement; unproved [scope] the degree direction stays first. -/
def intervalCayleyStatement : Prop :=
  CayleyPolytopes.hullOf r (fun i => {x : RealSpace 1 | 0 ≤ x 0 ∧ x 0 ≤ (d i : ℝ)}) = polytope r d

/-- [source] CLS2011 [locator] the normalized twisting degrees underlying Exercise 7.3.7.
[relation] subtract d_0 from the other degrees, as permitted by projective-bundle tensor invariance.
[status] construction [scope] integral subtraction does not truncate. -/
def difference (i : Fin r) : ℤ := (d i.succ : ℤ) - (d 0 : ℤ)

/-- [source] CLS2011 [locator] the truncated-prism inequalities in Exercise 7.3.7(a).
[relation] the normal rays are those of the normalized split bundle; the two base constants are d_0 and zero.
[status] construction [scope] zero-dimensional fibers are allowed; a redundant zero normal then causes no duplicate-ray assertion. -/
def presentation : Polyhedra.HalfspacePresentation (1 + r) :=
  ⟨2 + (r + 1),
    Fin.addCases (fun j : Fin 2 => realize (SplitProjectiveRays.baseRay 1 r (difference r d) j))
      (fun i => realize (SplitProjectiveRays.fiberRay 1 r i)),
    Fin.addCases (Fin.cases (d 0 : ℝ) (fun _ => 0)) (Fin.cases 1 (fun _ => 0))⟩

/-- [source] CLS2011 [locator] Exercise 7.3.7(a), truncated prism.
[relation] the actual hull has the written simplex base and affine height bound.
[status] statement; unproved [scope] every direction and all r fiber inequalities are explicit. -/
def inequalitiesStatement : Prop := Admissible r d →
  (presentation r d).carrier = polytope r d ∧
    ∀ z : RealSpace (1 + r), z ∈ polytope r d ↔
      0 ≤ BlockLattice.base z 0 ∧ (∀ i, 0 ≤ BlockLattice.fiber z i) ∧
      (∑ i, BlockLattice.fiber z i) ≤ 1 ∧
      BlockLattice.base z 0 ≤ (d 0 : ℝ) + ∑ i, (difference r d i : ℝ) * BlockLattice.fiber z i

/-- [source] CLS2011 [locator] the base Delta_r in Exercise 7.3.7(a).
[relation] forgetting the first coordinate maps the actual polytope onto the standard simplex.
[status] statement; unproved [scope] the full set image is compared. -/
def baseStatement : Prop := Admissible r d →
  BlockLattice.fiber '' polytope r d =
    convexHull ℝ (Set.range (fun i => realize (SplitProjectivePolytopes.simplexVertex r i)))

/-- [source] CLS2011 [locator] edge lengths d_0,...,d_r in Exercise 7.3.7(a).
[relation] the fiber over each simplex vertex is exactly the interval from zero to its original integer degree.
[status] statement; unproved [scope] no Euclidean distance or unchosen scale replaces the source's lattice length. -/
def edgeStatement : Prop := Admissible r d → ∀ i,
  {t : ℝ | BlockLattice.pack (fun _ : Fin 1 => t)
      (realize (SplitProjectivePolytopes.simplexVertex r i)) ∈ polytope r d} = Set.Icc 0 (d i : ℝ)

/-- [source] CLS2011 [locator] lattice and very-ampleness assertions in Exercise 7.3.7(a),(c).
[relation] the actual hull is a full-dimensional lattice polytope and is very ample by its vertex semigroups.
[status] statement; unproved [scope] does not assert the stronger global normality of a smooth polytope. -/
def latticeStatement : Prop := Admissible r d →
  Toric.CLS.Chapter02.Polytopes.LatticePolytope (polytope r d) ∧
  Toric.CLS.Chapter02.Polytopes.FullDimensional (polytope r d) ∧ Polyhedra.VeryAmple (polytope r d)

/-- [source] CLS2011 [locator] the rational-normal-curve blocks in Exercise 7.3.7(c).
[relation] index every monomial s^k in every original degree-d_i block.
[status] construction [scope] no unproved counting formula supplies the coordinates. -/
abbrev Coordinate := Σ i : Fin (r + 1), Fin (d i + 1)

/-- [source] CLS2011 [locator] projective embedding coordinates of the scroll.
[relation] the actual finite number of block coordinates.
[status] construction [scope] a separate sum formula is unnecessary for this enumeration. -/
def coordinateCount : ℕ := Fintype.card (Coordinate r d)

/-- [source] CLS2011 [locator] the number of homogeneous coordinates in Exercise 7.3.7(c).
[relation] the actual finite coordinate type has one coordinate for each exponent 0,...,d_i in each block.
[status] proved [scope] connects the original enumeration with the stated projective embedding dimension. -/
theorem coordinateCount_eq_sum : coordinateCount r d = ∑ i, (d i + 1) := by
  simp [coordinateCount, Coordinate]

/-- [source] CLS2011 [locator] the coordinate blocks of the scroll embedding.
[relation] a fixed finite enumeration of the original monomial index set.
[status] construction [scope] keeps the block label and exponent available for every coordinate. -/
def enumeration : Fin (coordinateCount r d) ≃ Coordinate r d := (Fintype.equivFin _).symm

/-- [source] CLS2011 [locator] the ruled parameterization in Exercise 7.3.7(c),(d).
[relation] the coordinate in block i and position k is lambda_i*s^k.
[status] construction [scope] extends the two-block formula of Example 2.3.16. -/
def rulingVector (s : ℂ) (lam : Fin (r + 1) → ℂ) : Fin (coordinateCount r d) → ℂ :=
  fun j => s ^ (enumeration r d j).2.val * lam (enumeration r d j).1

/-- [source] CLS2011 [locator] the ruling vector of the scroll.
[relation] a nonzero fiber vector yields a nonzero projective coordinate vector.
[status] proved [scope] the first coordinate of every block is its original lambda_i. -/
theorem rulingVector_ne_zero (s : ℂ) (lam : Fin (r + 1) → ℂ) (h : lam ≠ 0) :
    rulingVector r d s lam ≠ 0 := by
  intro hz
  apply h
  funext i
  have hi := congrFun hz ((enumeration r d).symm ⟨i, 0⟩)
  change (fun q : Coordinate r d => s ^ q.2.val * lam q.1)
    ((enumeration r d) ((enumeration r d).symm ⟨i, 0⟩)) = 0 at hi
  rw [(enumeration r d).apply_symm_apply] at hi
  simpa using hi

/-- [source] CLS2011 [locator] the projective ruling in Exercise 7.3.7(c),(d).
[relation] the actual projective point of the specified coordinate vector.
[status] construction [scope] well-defined from its proved nonzeroness; no geometric image theorem is assumed. -/
def rulingPoint (s : ℂ) (lam : Fin (r + 1) → ℂ) (h : lam ≠ 0) :
    Toric.CLS.Chapter02.ProjectivePoint (coordinateCount r d) :=
  Toric.CLS.Chapter02.projectiveMk (rulingVector r d s lam)
    (rulingVector_ne_zero r d s lam h)

end Toric.FullBook.ScrollPolytopes
