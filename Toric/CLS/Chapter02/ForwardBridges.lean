module

public import Toric.CLS.Chapter02.WeightedReflexive

/-!
# Explicit forward constructions used by CLS Chapter 2

These declarations keep the source's later geometric explanations tied to
presently defined objects.  The singleton projective orbit is described by
actual coordinate vanishing and the actual diagonal torus action.  The general
zonotope correspondence uses the actual segment sum and the actual arrangement
cones; no rationality is silently imposed on arbitrary real segment directions.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace Toric.CLS.Chapter02.ForwardBridges

open Polytopes NormalFans ProjectiveToric PolytopeVarieties ProjectiveProperties
open ProjectivePropertyExamples Products
open Toric.ConeFaceStatements

variable {n m r s t : ℕ}

/-- [source] CLS2011 [locator] Example 2.3.10, p.81, zonotope and central-arrangement preview.
[relation] actual finite Minkowski sum of the specified closed segments.
[status] definition [scope] includes the empty sum as the origin; endpoints may be arbitrary real vectors. -/
def segmentSum (a b : Fin r → RealSpace n) : Set (RealSpace n) :=
  {x | ∃ y : Fin r → RealSpace n, (∀ i, y i ∈ closedSegment (a i) (b i)) ∧ ∑ i, y i = x}

/-- [source] CLS2011 [locator] Example 2.3.10, p.81, general zonotope/arrangement statement referred to §6.2.
[relation] the exact normal fan of the actual segment sum is the sign-cone collection of the segment directions.
[status] statement; unproved; source forward-reference target.
[scope] full dimensionality is explicit; arbitrary real directions are permitted, so rational fan axioms are not asserted here. -/
def zonotopeArrangementStatement (a b : Fin r → RealSpace n) : Prop :=
  FullDimensional (segmentSum a b) →
    Zonotope (segmentSum a b) ∧ normalFan (segmentSum a b) = arrangementFan (fun i => b i - a i)

/-- [source] CLS2011 [locator] Example 2.4.6, p.89, preview of the orbit corresponding to a polytope face.
[relation] actual projective stratum defined by nonvanishing exactly at coordinates whose lattice points lie in the specified face.
[status] definition [scope] membership in the actual projective toric variety is required separately from its coordinate pattern. -/
def projectiveFaceStratum (A : Fin s → Lattice n) (F : Set (RealSpace n)) : Set (ProjectivePoint s) :=
  {p | p ∈ projectiveMonomialClosure A ∧ ∀ i, p.rep i ≠ 0 ↔ realize (A i) ∈ F}

/-- [source] CLS2011 [locator] Example 2.4.6, p.89, the orbit of the unique nonsmooth normal cone.
[relation] the stratum at vertex e₂ is exactly the displayed singular point, fixed by the actual torus action, and its normal cone is the displayed nonsmooth cone.
[status] statement; unproved; source forward-reference target.
[scope] this gives the precise singleton orbit/cone instance before the general correspondence in §3.2, without assuming that later theorem. -/
def weightedPlaneOrbitConeStatement : Prop :=
  projectiveFaceStratum weightedPlaneConfiguration {realize (![0, 1] : Lattice 2)} =
      {weightedPlaneSingularPoint} ∧
    (∀ z : Torus ℂ 2,
      diagonalProjectiveAction (fun i => character (weightedPlaneConfiguration i) z)
        weightedPlaneSingularPoint = weightedPlaneSingularPoint) ∧
    normalCone weightedPlanePolytope {realize (![0, 1] : Lattice 2)} =
      coneOf (![![1, 0], ![-1, -2]] : Fin 2 → Lattice 2)

/-- [source] CLS2011 [locator] Equation (2.4.2) and its affine-product gluing argument, p.91.
[relation] the product normalization map commutes with every actual change of the two affine chart coordinates.
[status] statement; unproved [scope] all four denominators are nonzero on the actual double overlap; the formula covers every target coordinate. -/
def productAffineOverlapCompatibilityStatement (p : ProjectivePoint s) (q : ProjectivePoint t)
    (i i' : Fin s) (j j' : Fin t) : Prop :=
  p.rep i ≠ 0 → p.rep i' ≠ 0 → q.rep j ≠ 0 → q.rep j' ≠ 0 →
    ∀ k : Fin s, ∀ l : Fin t,
      normalizedChange (finProdFinEquiv (i', j'))
        (normalizedRepresentative (finProdFinEquiv (i, j)) (segreMap (p, q))) (finProdFinEquiv (k, l)) =
      normalizedChange i' (normalizedRepresentative i p) k *
        normalizedChange j' (normalizedRepresentative j q) l

end Toric.CLS.Chapter02.ForwardBridges
