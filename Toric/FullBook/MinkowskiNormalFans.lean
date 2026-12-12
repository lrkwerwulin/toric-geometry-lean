module

public import Toric.FullBook.DegenerateNormalFans
public import Toric.CLS.Chapter02.NormalFanExamples

/-! # Integral Minkowski summands and generalized normal fan refinements

All refinements are in the SAME original real space, including its lineality.
Neither full dimension nor an unrelated strongly convex fan is substituted.
-/

@[expose] public noncomputable section

open Toric

namespace Toric.FullBook.MinkowskiNormalFans

open CLS.Chapter02.Polytopes
open GeneralizedFans DegenerateNormalFans

variable {n : ℕ}

/-- [source] CLS2011 [locator] Definition 6.2.11.
[relation] actual lattice Q' and positive integer k with Q+Q'=kP.
[status] definition [scope] both source polytopes and the complementary lattice polytope are nonempty; k=0 is excluded. -/
def NMinkowskiSummand (Q P : Set (RealSpace n)) : Prop :=
  LatticePolytope P ∧ P.Nonempty ∧ LatticePolytope Q ∧ Q.Nonempty ∧
  ∃ (k : ℕ) (Q' : Set (RealSpace n)), 0 < k ∧
    LatticePolytope Q' ∧ Q'.Nonempty ∧ minkowskiSum Q Q' = dilate (k : ℝ) P

/-- [source] CLS2011 [locator] generalized refinements in Proposition 6.2.13.
[relation] both generalized fan axioms, identical actual supports, and containment of every original refined cone in a coarser one.
[status] definition [scope] keeps all original lineality directions; ordinary-fan predicates would incorrectly exclude degenerate normal fans. -/
def Refines (S T : Set (Cone n)) : Prop :=
  IsGeneralizedFan S ∧ IsGeneralizedFan T ∧ support S = support T ∧
    ∀ C ∈ S, ∃ D ∈ T, C ≤ D

/-- [source] CLS2011 [locator] Proposition 6.2.13(b).
[relation] a common refinement that is refined by EVERY generalized common refinement in the same original space.
[status] definition [scope] includes both common-refinement clauses, not just the universal implication. -/
def CoarsestCommonRefinement (U S T : Set (Cone n)) : Prop :=
  Refines U S ∧ Refines U T ∧
    ∀ F : Set (Cone n), Refines F S → Refines F T → Refines F U

/-- [source] CLS2011 [locator] ordinary/generalized refinement comparison in section 6.2.
[relation] the new relation agrees with the existing ordinary fan refinement when both collections are ordinary fans.
[status] proved [scope] no completeness or dimensionality assumption is needed. -/
theorem ordinaryRefinement_iff (S T : Set (Cone n))
    (hS : CLS.Chapter02.NormalFans.IsFan S) (hT : CLS.Chapter02.NormalFans.IsFan T) :
    Refines S T ↔ FanSubdivisions.IsRefinement S T := by
  have hs := ((nondegenerate_iff S).mpr hS).1
  have ht := ((nondegenerate_iff T).mpr hT).1
  constructor
  · rintro ⟨_, _, hsupport, hcone⟩
    exact ⟨hS, hT, hsupport, hcone⟩
  · rintro ⟨_, _, hsupport, hcone⟩
    exact ⟨hs, ht, hsupport, hcone⟩

/-- [source] CLS2011 [locator] Proposition 6.2.13(a).
[relation] positive-INTEGER Minkowski summand iff refinement of the actual generalized normal fans.
[status] statement; unproved [scope] ALL nonempty lattice polytopes, including segments and points in higher-dimensional ambient lattices. -/
def summandRefinementStatement (P Q : Set (RealSpace n)) : Prop :=
  LatticePolytope P → P.Nonempty → LatticePolytope Q → Q.Nonempty →
    (NMinkowskiSummand Q P ↔ Refines (normalFan P) (normalFan Q))

/-- [source] CLS2011 [locator] Proposition 6.2.13(b).
[relation] the normal fan of the ACTUAL Minkowski sum is the coarsest common refinement of both actual generalized normal fans.
[status] statement; unproved [scope] no full-dimensionality premise; the universal property quantifies ALL generalized common refinements. -/
def sumRefinementStatement (P Q : Set (RealSpace n)) : Prop :=
  LatticePolytope P → P.Nonempty → LatticePolytope Q → Q.Nonempty →
    CoarsestCommonRefinement (normalFan (minkowskiSum P Q)) (normalFan P) (normalFan Q)

/-- [source] CLS2011 [locator] proof following Corollary 6.2.14.
[relation] equality of the actual generalized normal fans iff mutual integral Minkowski summand relations.
[status] statement; unproved [scope] the geometric toric-identity comparison is separate; this statement does not replace it with an arbitrary scheme isomorphism. -/
def mutualSummandStatement (P Q : Set (RealSpace n)) : Prop :=
  LatticePolytope P → P.Nonempty → LatticePolytope Q → Q.Nonempty →
    (normalFan P = normalFan Q ↔ NMinkowskiSummand Q P ∧ NMinkowskiSummand P Q)

/-- [source] CLS2011 [locator] Example 6.2.12.
[relation] the FOUR exact original lattice vertices of Q in their original coordinates.
[status] construction [scope] no information is inferred from the unavailable Figure13. -/
def rectangleVertices : Fin 4 → Lattice 2 :=
  ![![0, 0], ![2, 0], ![0, 1], ![2, 1]]

/-- [source] CLS2011 [locator] Example 6.2.12.
[relation] actual original rectangular convex hull.
[status] construction [scope] the hexagon is reused with the identical six original lattice vertices. -/
def rectangle : Set (RealSpace 2) :=
  convexHull ℝ (Set.range (fun i => realize (rectangleVertices i)))

/-- [source] CLS2011 [locator] Figure13 equation Q+Q'=2P in Example 6.2.12.
[relation] explicit complementary zonotope [0,e2]+[0,2(e1+e2)].
[status] construction [scope] these coordinates are an ALGEBRAIC INFERENCE from the written hexagon and rectangle, not a visual transcription of the figure. -/
def rectangleComplement : Set (RealSpace 2) :=
  minkowskiSum
    (convexHull ℝ {(0 : RealSpace 2), ![0, 1]})
    (convexHull ℝ {(0 : RealSpace 2), ![2, 2]})

/-- [source] CLS2011 [locator] Example 6.2.12, including the displayed positive integer k=2.
[relation] exact Minkowski equality using the fixed original Q and P and the explicit inferred lattice complement.
[status] statement; unproved [scope] includes nonempty lattice-polytope checks and the actual generalized-fan refinement. -/
def rectangleHexagonStatement : Prop :=
  LatticePolytope rectangle ∧ rectangle.Nonempty ∧
  LatticePolytope rectangleComplement ∧ rectangleComplement.Nonempty ∧
  minkowskiSum rectangle rectangleComplement = dilate (2 : ℝ) CLS.Chapter02.NormalFans.hexagon ∧
  NMinkowskiSummand rectangle CLS.Chapter02.NormalFans.hexagon ∧
  Refines (normalFan CLS.Chapter02.NormalFans.hexagon) (normalFan rectangle)

end Toric.FullBook.MinkowskiNormalFans
