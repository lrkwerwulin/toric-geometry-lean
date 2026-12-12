module

public import Toric.CLS.Chapter02.Scrolls

/-!
# CLS §2.4: normality and smoothness of polytope varieties

Geometric normality and smoothness use the actual affine coordinate charts.
The combinatorial edge-basis definition is independent of that geometric
predicate and is compared with the already defined tangent-cone predicate.
The source's smooth-normality question is recorded as a historical conjecture,
not as a theorem or as an assumption for any construction.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace Toric.CLS.Chapter02.ProjectiveProperties

open Polytopes NormalFans ProjectiveToric PolytopeVarieties Scrolls
open Toric.ConeFaceStatements

variable {n s : ℕ}

/-- [source] CLS2011 [locator] §2.4, pp.87--89, smoothness at a projective point.
[relation] actual smoothness in every standard affine chart containing the point.
[status] definition [scope] membership in each affine chart is supplied by the specified normalized chart map. -/
def IsSmoothProjectiveAt (V : Set (ProjectivePoint s)) (p : V) : Prop :=
  ∀ i : Fin s, ∀ hi : p.val.rep i ≠ 0,
    Chapter01.IsSmoothAt (affinePiece V i)
      (projectiveAffineChart V i ⟨p.val, ⟨p.property, hi⟩⟩)

/-- [source] CLS2011 [locator] Example 2.4.6, pp.88--89, the singular point.
[relation] actual subset of points of V failing the coordinate-chart smoothness condition.
[status] definition [scope] membership in V is explicit, so points outside the variety are never called singular points of it. -/
def projectiveSingularLocus (V : Set (ProjectivePoint s)) : Set (ProjectivePoint s) :=
  { p | ∃ hp : p ∈ V, ¬ IsSmoothProjectiveAt V ⟨p, hp⟩ }

/-- [source] CLS2011 [locator] Theorem 2.4.1(a), p.86.
[relation] the actual embedded realization of X_P is normal in its actual affine charts.
[status] statement; unproved [scope] E is explicit very ample embedding data, whose existence is independently asserted. -/
def theorem_2_4_1a_Statement (P : Set (RealSpace n)) (E : PolytopeEmbeddingData P) : Prop :=
  LatticePolytope P → FullDimensional P → IsNormalProjectiveVariety (embeddedPolytopeVariety E)

/-- [source] CLS2011 [locator] Theorem 2.4.1(b), p.86.
[relation] normality of the affine cone of this embedding is equivalent to normality of this same dilated polytope.
[status] statement; unproved [scope] the dilation is E.scale on both sides; the proof typo C(P) is not substituted for C(kP). -/
def theorem_2_4_1b_Statement (P : Set (RealSpace n)) (E : PolytopeEmbeddingData P) : Prop :=
  LatticePolytope P → FullDimensional P →
    (IsProjectivelyNormal (embeddedPolytopeVariety E) ↔ Normal (dilate (E.scale : ℝ) P))

/-- [source] CLS2011 [locator] Definition 2.4.2(a), p.87.
[relation] the first lattice point along a specified edge is fixed by its primitive oriented ray generator.
[status] definition [scope] the vertex, edge, endpoint membership, primitive difference, and equality of the actual edge cone are all explicit. -/
def FirstEdgeLatticePoint (P : Set (RealSpace n)) (v : Lattice n)
    (E : Set (RealSpace n)) (w : Lattice n) : Prop :=
  IsVertex P (realize v) ∧ IsEdge E P ∧ realize v ∈ E ∧ realize w ∈ E ∧
    PrimitiveLatticeVector (w - v) ∧ rayOf (w - v) = tangentCone E (realize v)

/-- [source] CLS2011 [locator] Definition 2.4.2(a), p.87, existence of w_E.
[relation] the specified first lattice point actually exists and is unique.
[status] statement; unproved [scope] existence is a conclusion, not an arbitrarily supplied edge-label function. -/
def firstEdgeLatticePointExistsStatement (P : Set (RealSpace n))
    (v : Lattice n) (E : Set (RealSpace n)) : Prop :=
  LatticePolytope P → IsVertex P (realize v) → IsEdge E P → realize v ∈ E →
    ∃! w : Lattice n, FirstEdgeLatticePoint P v E w

/-- [source] CLS2011 [locator] Definition 2.4.2(b), p.87.
[relation] actual primitive edge-difference vectors at a specified integral vertex.
[status] definition [scope] all incident edges are used, without a chosen enumeration or assumed finiteness theorem. -/
def edgePrimitiveDirections (P : Set (RealSpace n)) (v : Lattice n) : Set (Lattice n) :=
  { u | ∃ E : Set (RealSpace n), ∃ w : Lattice n,
      FirstEdgeLatticePoint P v E w ∧ u = w - v }

/-- [source] CLS2011 [locator] Definition 2.4.2(b), p.87.
[relation] the actual primitive edge directions at every vertex extend to an actual integral basis.
[status] definition [scope] uses a subset of a basis in arbitrary ambient dimension, rather than silently imposing full dimensionality. -/
def SmoothByEdges (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P ∧ ∀ v : Lattice n, IsVertex P (realize v) →
    ∃ b : Module.Basis (Fin n) ℤ (Lattice n), edgePrimitiveDirections P v ⊆ Set.range b

/-- [source] CLS2011 [locator] Definition 2.4.2(b), p.87, its final sentence.
[relation] in full dimension the primitive edge directions are exactly a lattice basis.
[status] statement; unproved [scope] equality of the actual direction set is asserted, not only equality of cardinalities. -/
def fullDimensionalEdgeBasisStatement (P : Set (RealSpace n)) : Prop :=
  SmoothByEdges P → FullDimensional P →
    ∀ v : Lattice n, IsVertex P (realize v) →
      ∃ b : Module.Basis (Fin n) ℤ (Lattice n), edgePrimitiveDirections P v = Set.range b

/-- [source] CLS2011 [locator] Theorem 2.4.3 proof, p.87, primitive rays of C_v.
[relation] actual primitive edge differences are exactly the primitive ray generators of the actual tangent cone.
[status] statement; unproved [scope] the rays use the source exposed-face convention and dimension one. -/
def edgeTangentRayCorrespondenceStatement (P : Set (RealSpace n)) (v : Lattice n) : Prop :=
  LatticePolytope P → IsVertex P (realize v) →
    edgePrimitiveDirections P v =
      { u | PrimitiveLatticeVector u ∧
        Chapter01.Cones.IsFace (rayOf u) (tangentCone P (realize v)) ∧ coneDimension (rayOf u) = 1 }

/-- [source] CLS2011 [locator] Definition 2.4.2 and Theorem 2.4.3 proof, p.87.
[relation] equivalence of the edge-basis definition and the independently defined actual tangent-cone condition.
[status] statement; unproved [scope] valid also for lattice polytopes of lower dimension. -/
def smoothEdgeTangentBridgeStatement (P : Set (RealSpace n)) : Prop :=
  SmoothByEdges P ↔ Polytopes.Smooth P

/-- [source] CLS2011 [locator] Theorem 2.4.3, p.87.
[relation] equivalence between actual geometric smoothness, actual normal-fan smoothness, and the actual primitive-edge basis condition.
[status] statement; unproved [scope] uses the original polytope P and its normal fan even if E embeds it through a positive dilation. -/
def theorem_2_4_3_Statement (P : Set (RealSpace n)) (E : PolytopeEmbeddingData P) : Prop :=
  LatticePolytope P → FullDimensional P →
    (IsSmoothProjectiveVariety (embeddedPolytopeVariety E) ↔ SmoothFan (normalFan P)) ∧
    (SmoothFan (normalFan P) ↔ SmoothByEdges P)

/-- [source] CLS2011 [locator] Theorem 2.4.3 proof, p.87, checking maximal cones.
[relation] every cone in a finite fan is smooth precisely when all inclusion-maximal cones are smooth.
[status] statement; unproved [scope] the fan face axioms are explicit; the empty fan satisfies the stated equivalence vacuously. -/
def smoothMaximalConesStatement (fanSet : Set (Cone n)) : Prop :=
  IsFan fanSet →
    (SmoothFan fanSet ↔ ∀ C : Cone n, MaximalConeIn fanSet C → Chapter01.Cones.Smooth C)

/-- [source] CLS2011 [locator] Theorem 2.4.3 proof, p.87, dual smooth cones.
[relation] smoothness is equivalent for an actual full-dimensional strongly convex rational cone and its dual.
[status] statement; unproved [scope] full dimension is essential and retained. -/
def smoothFullDimensionalDualConeStatement (C : Cone n) : Prop :=
  RationalPolyhedral C → StronglyConvex C → coneDimension C = n →
    (Chapter01.Cones.Smooth C ↔ Chapter01.Cones.Smooth (dualCone C))

/-- [source] CLS2011 [locator] Theorems 2.4.1 and 2.4.3, pp.86--87, locality on vertex charts.
[relation] actual normality and smoothness are detected by the actual affine vertex cover.
[status] statement; unproved [scope] the same full lattice-point enumeration is used in the vertex condition and every chart. -/
def vertexChartLocalityStatement (P : Set (RealSpace n)) (A : Fin s → Lattice n) : Prop :=
  VeryAmple P → FullDimensional P → IsLatticePointConfiguration P A →
    (IsNormalProjectiveVariety (projectiveMonomialClosure A) ↔
      ∀ i : Fin s, IsVertex P (realize (A i)) →
        Chapter01.IsNormalAffineVariety (affinePiece (projectiveMonomialClosure A) i)) ∧
    (IsSmoothProjectiveVariety (projectiveMonomialClosure A) ↔
      ∀ i : Fin s, IsVertex P (realize (A i)) →
        Chapter01.IsSmoothVariety (affinePiece (projectiveMonomialClosure A) i))

/-- [source] CLS2011 [locator] Proposition 2.4.4, p.87; Exercise 2.4.2, p.92.
[relation] ambient saturation of every actual vertex semigroup follows from the primitive edge-basis condition.
[status] statement; unproved [scope] full dimensionality is the source hypothesis; normality is not concluded here. -/
def proposition_2_4_4_Statement (P : Set (RealSpace n)) : Prop :=
  SmoothByEdges P → FullDimensional P → VeryAmple P

/-- [source] CLS2011 [locator] §2.4, p.87, question after Proposition 2.4.4.
[relation] precise mathematical proposition corresponding to the source's smooth-normality question.
[status] historical_conjecture; unproved; excluded from ordinary source-theorem proof backlog.
[scope] records the 2011 source status and makes no assertion about its current research status. -/
def smoothPolytopeNormalityQuestion : Prop :=
  ∀ n : ℕ, ∀ P : Set (RealSpace n), SmoothByEdges P → Normal P

end Toric.CLS.Chapter02.ProjectiveProperties
