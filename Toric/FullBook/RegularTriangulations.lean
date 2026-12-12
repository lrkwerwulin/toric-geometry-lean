module

public import Toric.FullBook.SecondaryFan
public import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Point configurations and regular triangulations

CLS §15.2 is represented by actual finite convex hulls, affine independence,
intersections that are faces, and a covering equality. Regularity uses the
lower faces of the actual lifted cone, not an arbitrary height certificate.
The constructions do not assume the chamber/triangulation correspondence.
-/

@[expose] public noncomputable section
namespace Toric.FullBook.RegularTriangulations

open SecondaryFan Toric.CLS.Chapter02.Polytopes
open scoped BigOperators Classical

variable {n r : ℕ}

/-- [source] CLS2011 [locator] §15.2, Q_nu.
[status] definition [scope] the actual convex hull of the specified lattice points. -/
def configurationPolytope (ν : Fin r → Lattice n) : Set (RealSpace n) :=
  convexHull ℝ (Set.range (fun i => realize (ν i)))

/-- [source] CLS2011 [locator] §15.2, hypotheses preceding triangulations.
[status] definition [scope] distinct lattice points on a nonzero integral
affine hyperplane, with the required codimension-one affine span. -/
structure Configuration (n r : ℕ) where
  point : Fin r → Lattice n
  nonempty : 0 < r
  positive_dimension : 0 < n
  injective : Function.Injective point
  normal : Lattice n
  level : ℤ
  level_ne_zero : level ≠ 0
  on_hyperplane : ∀ j, ∑ i, normal i * point j i = level
  dimension : polytopeDimension (configurationPolytope point) + 1 = n

/-- [source] CLS2011 [locator] §15.2, simplex with vertices in nu.
[status] definition [scope] convex hull of exactly the selected points. -/
def simplexHull (ν : Fin r → Lattice n) (S : Finset (Fin r)) : Set (RealSpace n) :=
  convexHull ℝ ((fun i => realize (ν i)) '' (S : Set (Fin r)))

/-- [source] CLS2011 [locator] §15.2, definition of triangulation, three bullets.
[status] definition [scope] maximal simplices have codimension one,
intersect in common faces, and cover all of Q_nu; unused points are allowed. -/
def IsTriangulation (ν : Fin r → Lattice n) (T : Finset (Finset (Fin r))) : Prop :=
  (∀ S ∈ T, S.card = n ∧
    AffineIndependent ℝ (fun i : {i : Fin r // i ∈ S} => realize (ν i.val))) ∧
  (∀ S ∈ T, ∀ U ∈ T,
    IsFace (simplexHull ν S ∩ simplexHull ν U) (simplexHull ν S) ∧
    IsFace (simplexHull ν S ∩ simplexHull ν U) (simplexHull ν U)) ∧
  {x | ∃ S ∈ T, x ∈ simplexHull ν S} = configurationPolytope ν

/-- [source] CLS2011 [locator] §15.2, T maps to the fan of cones over simplices.
[status] definition [scope] all actual faces of all actual cones over the cells. -/
def triangulationFan (ν : Fin r → Lattice n) (T : Finset (Finset (Fin r))) : Set (Cone n) :=
  {C | ∃ S ∈ T,
    C.IsFaceOf (PointedCone.hull ℝ ((fun i => realize (ν i)) '' (S : Set (Fin r))))}

/-- [source] CLS2011 [locator] §15.2, Sigma intersect Q_nu.
[status] definition [scope] intersections of its actual inclusion-maximal cones with Q_nu. -/
def fanSlice (ν : Fin r → Lattice n) (fan : Set (Cone n)) : Set (Set (RealSpace n)) :=
  {P | ∃ C ∈ fan, (∀ D ∈ fan, C ≤ D → D = C) ∧
    P = (C : Set (RealSpace n)) ∩ configurationPolytope ν}

def cells (ν : Fin r → Lattice n) (T : Finset (Finset (Fin r))) : Set (Set (RealSpace n)) :=
  (simplexHull ν) '' (T : Set (Finset (Fin r)))

/-- [source] CLS2011 [locator] §15.2, triangulations and simplicial fans.
[status] statement [scope] actual rational fan axioms, support, and inverse
slice construction for a genuine configuration and triangulation. -/
def triangulationFanStatement (Q : Configuration n r) (T : Finset (Finset (Fin r))) : Prop :=
  IsTriangulation Q.point T →
    ∃ F : GeneralizedFan n, (F.cones : Set (Cone n)) = triangulationFan Q.point T ∧
      (∀ C ∈ F.cones, FanSubdivisions.IsSimplicial C) ∧
      support F = (coneOf Q.point : Set (RealSpace n)) ∧
      cells Q.point T = fanSlice Q.point F.cones

/-- [source] CLS2011 [locator] §15.2, C_nu,omega.
[status] definition [scope] the actual cone of the lifted point configuration. -/
def liftedCone (ν : Fin r → Lattice n) (ω : Fin r → ℝ) :
    PointedCone ℝ (RealSpace n × ℝ) :=
  PointedCone.hull ℝ (Set.range (fun i => (realize (ν i), ω i)))

/-- [source] CLS2011 [locator] §15.2, an inward normal with last coordinate c.
[status] definition [scope] actual linear functional on the product space. -/
def heightNormal (m : RealSpace n) (c : ℝ) : (RealSpace n × ℝ) →ₗ[ℝ] ℝ :=
  (realPairing m).comp (LinearMap.fst ℝ (RealSpace n) ℝ) +
    c • LinearMap.snd ℝ (RealSpace n) ℝ

/-- [source] CLS2011 [locator] §15.2, lower faces of C_nu,omega.
[status] definition [scope] the actual zero face of a supporting linear
functional. Allowing the whole cone handles affine height degeneracy. -/
def lowerFace (ν : Fin r → Lattice n) (ω : Fin r → ℝ) (m : RealSpace n) (c : ℝ) :
    PointedCone ℝ (RealSpace n × ℝ) :=
  liftedCone ν ω ⊓ (LinearMap.ker (heightNormal m c)).restrictScalars (Nonneg ℝ)

/-- [source] CLS2011 [locator] §15.2, Sigma_omega.
[status] definition [scope] project lower supporting faces and include
all their faces. The supporting normal must have strictly positive last coordinate. -/
def lowerFan (ν : Fin r → Lattice n) (ω : Fin r → ℝ) : Set (Cone n) :=
  {C | ∃ (m : RealSpace n) (c : ℝ), 0 < c ∧
    (∀ z ∈ liftedCone ν ω, 0 ≤ heightNormal m c z) ∧
    C.IsFaceOf (PointedCone.map (LinearMap.fst ℝ (RealSpace n) ℝ) (lowerFace ν ω m c))}

/-- [source] CLS2011 [locator] §15.2, the lower-hull construction.
[status] statement [scope] actual finite rational fan, support and allowed rays.
Weights are real; rationality comes from the integral projected generators. -/
def lowerFanStatement (Q : Configuration n r) (ω : Fin r → ℝ) : Prop :=
  (∀ i, 0 ≤ ω i) →
    ∃ F : GeneralizedFan n, (F.cones : Set (Cone n)) = lowerFan Q.point ω ∧
      support F = (coneOf Q.point : Set (RealSpace n)) ∧
      (∀ C ∈ F.cones, StronglyConvex C) ∧
      (∀ C ∈ F.cones, ConeFaceStatements.coneDimension C = 1 →
        ∃ i, C = ConeFaceStatements.rayOf (Q.point i))

/-- [source] CLS2011 [locator] Definition 15.2.8.
[status] definition [scope] the lower fan is constructed from actual
nonnegative heights, is simplicial, and its slice is the given triangulation. -/
def IsRegular (ν : Fin r → Lattice n) (T : Finset (Finset (Fin r))) : Prop :=
  IsTriangulation ν T ∧ ∃ ω : Fin r → ℝ, (∀ i, 0 ≤ ω i) ∧
    (∀ C ∈ lowerFan ν ω, FanSubdivisions.IsSimplicial C) ∧
    cells ν T = fanSlice ν (lowerFan ν ω)

/-- [source] CLS2011 [locator] §15.2, chambers of the secondary fan.
[status] definition [scope] membership in the constructed secondary fan
and full linear span in the actual quotient coefficient space. -/
def IsChamber (ν : Fin r → Lattice n) (C : PointedCone ℝ (ClassSpace ν)) : Prop :=
  C ∈ secondaryFan ν ∧ Submodule.span ℝ (C : Set (ClassSpace ν)) = ⊤

/-- [source] CLS2011 [locator] Proposition 15.2.9, the correspondence map.
[status] definition [scope] relation defined by the actual slice of the
realizable GKZ pair, not an arbitrary bijection between unrelated types. -/
def ChamberTriangulation (ν : Fin r → Lattice n) (C : PointedCone ℝ (ClassSpace ν))
    (T : Finset (Finset (Fin r))) : Prop :=
  ∃ (F : GeneralizedFan n) (I : Finset (Fin r)), IsRealizable ν F I ∧
    C = gkzCone ν F I ∧ cells ν T = fanSlice ν F.cones

/-- [source] CLS2011 [locator] Proposition 15.2.9.
[status] statement [scope] both existence and uniqueness directions of
the correspondence, with every configuration hypothesis explicit. -/
def chamberCorrespondenceStatement (Q : Configuration n r) : Prop :=
  (∀ C, IsChamber Q.point C → ∃! T,
    IsRegular Q.point T ∧ ChamberTriangulation Q.point C T) ∧
  (∀ T, IsRegular Q.point T → ∃! C,
    IsChamber Q.point C ∧ ChamberTriangulation Q.point C T)

end Toric.FullBook.RegularTriangulations
