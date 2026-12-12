module

public import Toric.Cone
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Canonical definitions relocated from `Toric/CLS/Chapter02/Polytopes.lean`.
Original public names and definition bodies are preserved. -/

@[expose] public noncomputable section
open scoped BigOperators

namespace Toric.CLS.Chapter02.Polytopes

variable {n : ℕ}

/-- [source] CLS2011 [locator] §2.2, p.63, first paragraph; Definition 1.2.2, p.24.
[relation] finite convex hull using Mathlib's actual hull construction.
[status] definition [scope] includes the convex hull of an empty finite family. -/
def Polytope (P : Set (RealSpace n)) : Prop :=
  ∃ (r : ℕ) (A : Fin r → RealSpace n), P = convexHull ℝ (Set.range A)

/-- [source] CLS2011 [locator] §2.2, p.63, dimension of a polytope.
[relation] dimension of the direction of the actual smallest affine subspace containing P.
[status] definition [scope] natural-valued dimension is used for nonempty polytopes; empty-face dimension is recorded separately. -/
def polytopeDimension (P : Set (RealSpace n)) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ P).direction

/-- [source] CLS2011 [locator] §2.2, p.63, dimensions of faces.
[relation] affine dimension with the standard empty-face convention needed for the face lattice.
[status] definition [scope] empty faces have dimension -1, and nonempty faces use the actual affine-span dimension. -/
def faceDimension (P : Set (RealSpace n)) : ℤ := by
  classical
  exact if P.Nonempty then (polytopeDimension P : ℤ) else -1

/-- [source] CLS2011 [locator] §2.2, p.64, full dimensionality.
[relation] actual affine-span dimension equals the rank of the ambient lattice.
[status] definition [scope] nonemptiness excludes the misleading natural-valued dimension of the empty set in rank zero. -/
def FullDimensional (P : Set (RealSpace n)) : Prop :=
  P.Nonempty ∧ polytopeDimension P = n

/-- [source] CLS2011 [locator] §2.2, p.63, affine hyperplane H_(u,b).
[relation] actual level set of the coordinate pairing.
[status] definition [scope] nonzeroness of the normal is imposed by supporting-hyperplane predicates. -/
def affineHyperplane (u : RealSpace n) (b : ℝ) : Set (RealSpace n) :=
  { x | realPairing u x = b }

/-- [source] CLS2011 [locator] §2.2, p.63, closed half-space H⁺_(u,b).
[relation] actual closed linear inequality with the inward-normal convention.
[status] definition [scope] the positive side is realPairing u x at least b. -/
def affineHalfspace (u : RealSpace n) (b : ℝ) : Set (RealSpace n) :=
  { x | b ≤ realPairing u x }

/-- [source] CLS2011 [locator] §2.2, p.63, supporting affine hyperplanes.
[relation] a specified nonzero normal and scalar support the polytope on the indicated side.
[status] definition [scope] empty intersections are allowed as empty faces. -/
def IsSupportingHyperplane (P : Set (RealSpace n)) (u : RealSpace n) (b : ℝ) : Prop :=
  u ≠ 0 ∧ P ⊆ affineHalfspace u b

/-- [source] CLS2011 [locator] §2.2, p.63, faces and the improper face.
[relation] exposed affine faces, together with the empty and whole faces.
[status] definition [scope] the explicit empty-face branch only completes the standard rank-zero convention. -/
def IsFace (Q P : Set (RealSpace n)) : Prop :=
  Q = ∅ ∨ Q = P ∨
    ∃ (u : RealSpace n) (b : ℝ), IsSupportingHyperplane P u b ∧
      Q = P ∩ affineHyperplane u b

/-- [source] CLS2011 [locator] §2.2, p.63, faces; §2.3, pp.76--78, faces indexing the normal fan.
[relation] actual nonempty faces, kept explicit when normal cones are required to be strongly convex.
[status] definition [scope] excludes the empty face without changing the complete face-lattice convention. -/
def NonemptyFace (Q P : Set (RealSpace n)) : Prop := IsFace Q P ∧ Q.Nonempty

/-- [source] CLS2011 [locator] Proposition 2.2.1(d), p.63, proper faces.
[relation] proper means a face different from the whole polytope.
[status] definition [scope] the empty face is included. -/
def IsProperFace (Q P : Set (RealSpace n)) : Prop := IsFace Q P ∧ Q ≠ P

/-- [source] CLS2011 [locator] §2.2, p.63, facets.
[relation] actual faces of codimension one in affine dimension.
[status] definition [scope] the empty face is the facet of a point under the -1 convention. -/
def IsFacet (F P : Set (RealSpace n)) : Prop :=
  IsFace F P ∧ faceDimension F + 1 = faceDimension P

/-- [source] CLS2011 [locator] §2.2, p.63, edges.
[relation] actual one-dimensional faces.
[status] definition [scope] the integer-valued dimension excludes the empty face. -/
def IsEdge (E P : Set (RealSpace n)) : Prop := IsFace E P ∧ faceDimension E = 1

/-- [source] CLS2011 [locator] §2.2, p.63, vertices.
[relation] a vertex is a point whose singleton is a face.
[status] definition [scope] equivalent to a nonempty zero-dimensional face; no vertex existence is assumed. -/
def IsVertex (P : Set (RealSpace n)) (v : RealSpace n) : Prop := IsFace {v} P

/-- [source] CLS2011 [locator] §2.2, p.63, set of vertices.
[relation] actual points that are zero-dimensional faces.
[status] definition [scope] a set, with finiteness stated separately. -/
def vertices (P : Set (RealSpace n)) : Set (RealSpace n) := { v | IsVertex P v }

/-- [source] CLS2011 [locator] §2.2, p.65, scalar multiples of polytopes.
[relation] actual image under scalar multiplication.
[status] definition [scope] all real scalars are defined; positive or nonnegative hypotheses appear in the corresponding source statements. -/
def dilate (r : ℝ) (P : Set (RealSpace n)) : Set (RealSpace n) :=
  (fun x => r • x) '' P

/-- [source] CLS2011 [locator] §2.2, p.66, lattice polytope.
[relation] actual convex hull of finitely many vectors from the specified lattice.
[status] definition [scope] the embedding is Toric.realize into the specified ambient real vector space. -/
def LatticePolytope (P : Set (RealSpace n)) : Prop :=
  ∃ (r : ℕ) (A : Fin r → Lattice n),
    P = convexHull ℝ (Set.range (fun i => realize (A i)))

/-- [source] CLS2011 [locator] §2.2, p.67, the finite set P intersect M.
[relation] actual lattice points whose real images belong to P.
[status] definition [scope] a set; boundedness and lattice-polytope hypotheses provide finiteness separately. -/
def LatticePoints (P : Set (RealSpace n)) : Set (Lattice n) :=
  { m | realize m ∈ P }

end Toric.CLS.Chapter02.Polytopes
