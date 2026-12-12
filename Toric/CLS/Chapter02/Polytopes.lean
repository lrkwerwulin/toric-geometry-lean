module
public import Toric.CLS.Chapter02.PolytopeDefs

public import Toric.CLS.Chapter01.Cones
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Constructions

/-!
# CLS §2.2: polytopes and their lattice points

Polytopes use Mathlib's actual convex hull and affine span.  Semigroups use
`AddSubmonoid.closure`, and cones use the previously constructed `PointedCone`
objects.  Unproved mathematical assertions are definitions of propositions.

The empty face is included, with affine dimension -1, so that the face lattice
also behaves correctly for a point.  The natural-valued `polytopeDimension`
agrees with affine dimension on nonempty polytopes; full dimensionality includes
nonemptiness.  Every use of cardinality has a separate finiteness target.

The supplied first printing contains a subsequently withdrawn assertion in
Lemma 2.2.16(b).  The literal target and the author's corrected assertion are
tracked separately.  No withdrawn assertion is used as an axiom or theorem.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace Toric.CLS.Chapter02.Polytopes

variable {n : ℕ}

/-- [source] CLS2011 [locator] §2.2, p.63; Definition 1.2.2, p.24.
[relation] precise bridge from the Chapter 1 convex-combination model to Mathlib convex hull.
[status] statement; unproved [scope] every finite real generating family, including the empty family. -/
def finiteHullBridgeStatement {r : ℕ} (A : Fin r → RealSpace n) : Prop :=
  Chapter01.Cones.convexHullFinite A = convexHull ℝ (Set.range A)

/-- [source] CLS2011 [locator] §2.2, p.63, recalled polytope definition.
[relation] equivalence of the concrete Chapter 1 and Mathlib-based polytope predicates.
[status] statement; unproved [scope] the bridge does not change the finite-generation hypothesis. -/
def polytopeBridgeStatement (P : Set (RealSpace n)) : Prop :=
  Polytope P ↔ Chapter01.Cones.Polytope P

/-- [source] CLS2011 [locator] §2.2, p.63, faces of a finite convex hull.
[relation] finiteness needed for every subsequent face or vertex count.
[status] statement; unproved [scope] holds without full dimensionality or rationality. -/
def facesFiniteStatement (P : Set (RealSpace n)) : Prop :=
  Polytope P → { Q : Set (RealSpace n) | IsFace Q P }.Finite ∧ (vertices P).Finite

/-- [source] CLS2011 [locator] §2.2, p.63, the paragraph before Proposition 2.2.1.
[relation] an exposed face is the convex hull of the generators lying on the supporting hyperplane.
[status] statement; unproved [scope] uses an actual finite generating family and the specified supporting pair. -/
def faceOfFiniteHullStatement {r : ℕ} (A : Fin r → RealSpace n)
    (u : RealSpace n) (b : ℝ) : Prop :=
  IsSupportingHyperplane (convexHull ℝ (Set.range A)) u b →
    convexHull ℝ (Set.range A) ∩ affineHyperplane u b =
      convexHull ℝ (Set.range A ∩ affineHyperplane u b)

/-- [source] CLS2011 [locator] §2.2, p.63, every face is again a polytope.
[relation] closure of the actual polytope class under taking faces.
[status] statement; unproved [scope] includes the whole and empty faces. -/
def facePolytopeStatement (P Q : Set (RealSpace n)) : Prop :=
  Polytope P → IsFace Q P → Polytope Q

/-- [source] CLS2011 [locator] Proposition 2.2.1(a), p.63.
[relation] exact vertex-hull representation.
[status] statement; unproved [scope] empty polytopes are handled by the empty convex hull. -/
def proposition_2_2_1a_Statement (P : Set (RealSpace n)) : Prop :=
  Polytope P → P = convexHull ℝ (vertices P)

/-- [source] CLS2011 [locator] Proposition 2.2.1(b), p.63.
[relation] vertices of a finite convex hull belong to its generating set.
[status] statement; unproved [scope] the family need not consist only of vertices. -/
def proposition_2_2_1b_Statement {r : ℕ} (A : Fin r → RealSpace n) : Prop :=
  vertices (convexHull ℝ (Set.range A)) ⊆ Set.range A

/-- [source] CLS2011 [locator] Proposition 2.2.1(c), p.63.
[relation] the faces of a face are exactly the ambient faces contained in it.
[status] statement; unproved [scope] all faces, including improper and empty faces. -/
def proposition_2_2_1c_Statement (P Q F : Set (RealSpace n)) : Prop :=
  Polytope P → IsFace Q P → (IsFace F Q ↔ IsFace F P ∧ F ⊆ Q)

/-- [source] CLS2011 [locator] Proposition 2.2.1(d), p.63.
[relation] every proper face is the intersection of its containing facets.
[status] statement; unproved [scope] intersection is in the actual ambient affine space. -/
def proposition_2_2_1d_Statement (P Q : Set (RealSpace n)) : Prop :=
  Polytope P → IsProperFace Q P →
    Q = ⋂₀ { F : Set (RealSpace n) | IsFacet F P ∧ Q ⊆ F }

/-- [source] CLS2011 [locator] §2.2, pp.63--64, bounded intersections of half-spaces.
[relation] concrete Euclidean boundedness using the squared coordinate norm.
[status] definition [scope] equivalent to usual boundedness in this finite-dimensional real space. -/
def IsBounded (P : Set (RealSpace n)) : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ P, (∑ i, (x i) ^ 2) ≤ R

/-- [source] CLS2011 [locator] §2.2, pp.63--64, half-space presentation.
[relation] a nonempty finite convex hull has a finite actual half-space presentation.
[status] statement; unproved [scope] the nonempty condition avoids the empty rank-zero exception to nonzero normals. -/
def finiteHalfspacePresentationStatement (P : Set (RealSpace n)) : Prop :=
  Polytope P → P.Nonempty →
    ∃ (s : ℕ) (u : Fin s → RealSpace n) (b : Fin s → ℝ),
      (∀ i, u i ≠ 0) ∧ P = { x | ∀ i, b i ≤ realPairing (u i) x }

/-- [source] CLS2011 [locator] §2.2, pp.63--64, bounded converse.
[relation] every bounded finite intersection of closed half-spaces is an actual polytope.
[status] statement; unproved [scope] zero normals are harmless degenerate linear inequalities; empty intersections of inequalities are permitted. -/
def boundedHalfspacesPolytopeStatement {s : ℕ}
    (u : Fin s → RealSpace n) (b : Fin s → ℝ) : Prop :=
  IsBounded { x | ∀ i, b i ≤ realPairing (u i) x } →
    Polytope { x | ∀ i, b i ≤ realPairing (u i) x }

/-- [source] CLS2011 [locator] §2.2, p.64, inward facet normals and constants.
[relation] actual supporting pair (u,a) with source convention pairing at least -a.
[status] definition [scope] includes the facet relation and a nonzero normal; no uniqueness or existence is presumed. -/
def FacetNormalData (P F : Set (RealSpace n)) (u : RealSpace n) (a : ℝ) : Prop :=
  IsFacet F P ∧ u ≠ 0 ∧ P ⊆ affineHalfspace u (-a) ∧
    F = P ∩ affineHyperplane u (-a)

/-- [source] CLS2011 [locator] §2.2, p.64, uniqueness of supporting pairs.
[relation] a facet's inward normal and offset are unique up to one common positive factor.
[status] statement; unproved [scope] full dimensionality and positive ambient dimension make every facet nonempty. -/
def facetNormalUniqueScaleStatement (P F : Set (RealSpace n))
    (u v : RealSpace n) (a b : ℝ) : Prop :=
  Polytope P → FullDimensional P → 0 < n →
    FacetNormalData P F u a → FacetNormalData P F v b →
      ∃ t : ℝ, 0 < t ∧ v = t • u ∧ b = t * a

/-- [source] CLS2011 [locator] Equation (2.2.1), p.64.
[relation] actual simultaneous choice of facet supports cuts out the polytope.
[status] statement; unproved [scope] existence is asserted for maps indexed by the actual facets; it is not a parameter hypothesis. -/
def facetPresentationStatement (P : Set (RealSpace n)) : Prop :=
  Polytope P → FullDimensional P → 0 < n →
    ∃ (u : { F : Set (RealSpace n) // IsFacet F P } → RealSpace n)
      (a : { F : Set (RealSpace n) // IsFacet F P } → ℝ),
      (∀ F, FacetNormalData P F.val (u F) (a F)) ∧
        P = { x | ∀ F, -(a F) ≤ realPairing (u F) x }

/-- [source] CLS2011 [locator] Definition 2.2.3(a), p.64.
[relation] the number of vertices equals affine dimension plus one.
[status] definition [scope] the empty simplex has dimension -1 under the face convention. -/
def IsSimplex (P : Set (RealSpace n)) : Prop :=
  Polytope P ∧ ((vertices P).ncard : ℤ) = faceDimension P + 1

/-- [source] CLS2011 [locator] Definition 2.2.3(b), p.64.
[relation] every actual facet is a simplex.
[status] definition [scope] applies in the affine hull, without requiring full ambient dimension. -/
def Simplicial (P : Set (RealSpace n)) : Prop :=
  Polytope P ∧ ∀ F : Set (RealSpace n), IsFacet F P → IsSimplex F

/-- [source] CLS2011 [locator] Definition 2.2.3(c), p.64.
[relation] exactly dim(P) distinct facets contain each vertex.
[status] definition [scope] counts the actual incident facets; finiteness is a separately stated fact. -/
def Simple (P : Set (RealSpace n)) : Prop :=
  Polytope P ∧ ∀ v ∈ vertices P,
    { F : Set (RealSpace n) | IsFacet F P ∧ v ∈ F }.ncard = polytopeDimension P

/-- [source] CLS2011 [locator] §2.2, p.65, combinatorial equivalence.
[relation] a bijection of actual faces preserving dimensions, containment, face relation and intersections.
[status] definition [scope] the maps are between face subtypes, with no arbitrary face lattice supplied. -/
def CombinatoriallyEquivalent (P : Set (RealSpace n)) {m : ℕ}
    (Q : Set (RealSpace m)) : Prop :=
  ∃ e : { F : Set (RealSpace n) // IsFace F P } ≃
      { G : Set (RealSpace m) // IsFace G Q },
    (∀ F, faceDimension (e F).val = faceDimension F.val) ∧
    (∀ F G, F.val ⊆ G.val ↔ (e F).val ⊆ (e G).val) ∧
    (∀ F G, IsFace F.val G.val ↔ IsFace (e F).val (e G).val) ∧
    ∀ F G H, H.val = F.val ∩ G.val → (e H).val = (e F).val ∩ (e G).val

/-- [source] CLS2011 [locator] §2.2, p.65, Minkowski sum.
[relation] actual sum set, used both for real polytopes and for sets of lattice points.
[status] definition [scope] defined for any additive type and includes the usual empty-set behavior. -/
def minkowskiSum {G : Type*} [Add G] (A B : Set G) : Set G :=
  { x | ∃ a ∈ A, ∃ b ∈ B, a + b = x }

/-- [source] CLS2011 [locator] §2.2, p.65, polar polytope.
[relation] actual simultaneous inequalities pairing at least -1.
[status] definition [scope] the polar set is always defined; being a bounded polytope needs the source interior condition. -/
def polar (P : Set (RealSpace n)) : Set (RealSpace n) :=
  { u | ∀ x ∈ P, -(1 : ℝ) ≤ realPairing u x }

/-- [source] CLS2011 [locator] §2.2, p.67; §2.3, p.75, enumeration P intersect M = {m₁,...,m_s}.
[relation] an actual finite family enumerates every lattice point exactly once.
[status] definition [scope] injectivity prevents duplicate projective coordinates; the range is the previously defined lattice-point set. -/
def IsLatticePointConfiguration (P : Set (RealSpace n)) {s : ℕ}
    (A : Fin s → Lattice n) : Prop :=
  Function.Injective A ∧ Set.range A = LatticePoints P

/-- [source] CLS2011 [locator] §2.2, p.67; §2.3, p.75, finite lattice-point configurations.
[relation] every lattice polytope admits an actual finite enumeration of all its lattice points.
[status] statement; unproved [scope] existence is a conclusion, not a choice made from an unproved finiteness claim. -/
def latticePointConfigurationExistsStatement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → ∃ (s : ℕ) (A : Fin s → Lattice n), IsLatticePointConfiguration P A

/-- [source] CLS2011 [locator] §2.2, pp.66--67, lattice-polytopal finiteness.
[relation] every lattice polytope is a real polytope and has finitely many lattice points.
[status] statement; unproved [scope] includes the empty lattice polytope. -/
def latticePolytopeFiniteStatement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → Polytope P ∧ (LatticePoints P).Finite

/-- [source] CLS2011 [locator] Definition 2.2.9, p.68.
[relation] literal integer-decomposition equality for every two nonnegative dilations.
[status] definition [scope] normality is relative to the displayed ambient lattice, not an unspecified generated subgroup. -/
def Normal (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P ∧ ∀ k l : ℕ,
    minkowskiSum (LatticePoints (dilate (k : ℝ) P))
        (LatticePoints (dilate (l : ℝ) P)) =
      LatticePoints (dilate ((k + l : ℕ) : ℝ) P)

/-- [source] CLS2011 [locator] §2.2, p.68, k-fold sums of lattice points.
[relation] actual set of sums of exactly k points, with repetitions allowed.
[status] definition [scope] the empty sum gives zero when k = 0. -/
def latticePointSums (k : ℕ) (P : Set (RealSpace n)) : Set (Lattice n) :=
  { m | ∃ A : Fin k → Lattice n, (∀ i, A i ∈ LatticePoints P) ∧ ∑ i, A i = m }

/-- [source] CLS2011 [locator] Definition 2.2.10, p.68, distinguished vertex.
[relation] all other vertex differences belong to the real image of one actual integral basis.
[status] definition [scope] the source definition does not require the distinguished vertex itself to be integral. -/
def BasicAt (P : Set (RealSpace n)) (v : RealSpace n) : Prop :=
  IsVertex P v ∧
    ∃ b : Module.Basis (Fin n) ℤ (Lattice n),
      ((fun w : RealSpace n => w - v) '' (vertices P \ {v})) ⊆
        Set.range (fun i => realize (b i))

/-- [source] CLS2011 [locator] Definition 2.2.10, p.68.
[relation] literal basis-of-differences definition at some vertex of the simplex.
[status] definition [scope] arbitrary real translations are permitted by the printed definition; claims about lattice normality explicitly impose lattice vertices separately. -/
def Basic (P : Set (RealSpace n)) : Prop :=
  IsSimplex P ∧ ∃ v : RealSpace n, BasicAt P v

/-- [source] CLS2011 [locator] Definition 2.2.17, p.71, vertex semigroup.
[relation] actual additive semigroup generated by all lattice-point differences from m.
[status] definition [scope] membership of m and the vertex condition are imposed by the subsequent predicates. -/
def vertexSemigroup (P : Set (RealSpace n)) (m : Lattice n) : AddSubmonoid (Lattice n) :=
  AddSubmonoid.closure ((fun m' : Lattice n => m' - m) '' LatticePoints P)

/-- [source] CLS2011 [locator] Exercise 2.2.12, p.74, cone C_(P,m); §2.3, p.75.
[relation] actual cone generated by all real point differences from the specified point.
[status] definition [scope] the lattice-semigroup generation bridge is stated separately. -/
def tangentCone (P : Set (RealSpace n)) (v : RealSpace n) : Cone n :=
  PointedCone.hull ℝ ((fun x => x - v) '' P)

/-- [source] CLS2011 [locator] Definition 2.2.17, p.71.
[relation] saturation of every actual vertex semigroup in the displayed lattice M.
[status] definition [scope] vertices are required to be actual lattice points; no saturation conclusion is supplied as structure data. -/
def VeryAmple (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P ∧ ∀ m : Lattice n,
    IsVertex P (realize m) → Toric.IsSaturated (vertexSemigroup P m)

/-- [source] CLS2011 [locator] Definition 2.4.2, p.87, and its tangent-cone characterization.
[relation] smooth lattice polytopes expressed by the actual tangent cones at their vertices.
[status] definition [scope] primitive tangent-ray vectors extend to a lattice basis; the edge-vector bridge belongs to §2.4. -/
def Smooth (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P ∧ ∀ m : Lattice n,
    IsVertex P (realize m) → Chapter01.Cones.Smooth (tangentCone P (realize m))

/-- [source] CLS2011 [locator] §2.2, p.70, pairs (m,k) in the cone over a polytope.
[relation] explicit real coordinate inclusion with the last coordinate as height.
[status] definition [scope] the first n coordinates and the last coordinate are fixed, not supplied by a choice of equivalence. -/
def heightLiftReal (x : RealSpace n) (t : ℝ) : RealSpace (n + 1) :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else t

/-- [source] CLS2011 [locator] §2.2, p.70, lattice pairs (m,k).
[relation] explicit integral height lift, compatible with the same real coordinates.
[status] definition [scope] height is an integer; degree-one lifts use height one. -/
def heightLift (m : Lattice n) (k : ℤ) : Lattice (n + 1) :=
  fun i => if h : i.val < n then m ⟨i.val, h⟩ else k

/-- [source] CLS2011 [locator] §2.2, p.70, cone C(P).
[relation] actual cone hull of the height-one copy of P.
[status] definition [scope] uses Fin(n+1) coordinates so existing lattice-cone APIs apply directly. -/
def polytopeCone (P : Set (RealSpace n)) : Cone (n + 1) :=
  PointedCone.hull ℝ ((fun x => heightLiftReal x 1) '' P)

/-- [source] CLS2011 [locator] Lemma 2.2.14, p.70, lattice-point semigroup of C(P).
[relation] actual lattice points of the actual homogenized cone.
[status] definition [scope] contains precisely the height-coordinate lattice vectors lying in C(P). -/
def coneLatticePoints (P : Set (RealSpace n)) : AddSubmonoid (Lattice (n + 1)) :=
  Toric.latticePoints (polytopeCone P)

/-- [source] CLS2011 [locator] Lemma 2.2.14, p.70, degree-one generators.
[relation] actual set (P intersect M) times {1}.
[status] definition [scope] the same heightLift is used in the semigroup and comparison statements. -/
def heightOneGenerators (P : Set (RealSpace n)) : Set (Lattice (n + 1)) :=
  (fun m => heightLift m 1) '' LatticePoints P

/-- [source] CLS2011 [locator] Lemma 2.2.14, p.70; Exercise 2.2.9(b), p.74.
[relation] actual semigroup generated by all height-one lattice points.
[status] definition [scope] generation uses AddSubmonoid.closure, with no assumed normality. -/
def degreeOneSemigroup (P : Set (RealSpace n)) : AddSubmonoid (Lattice (n + 1)) :=
  AddSubmonoid.closure (heightOneGenerators P)

/-- [source] CLS2011 [locator] §2.2, pp.70--71, Hilbert basis of C(P).
[relation] the actual indecomposable nonzero lattice points of the homogenized cone.
[status] definition [scope] reuses Chapter 1's concrete semigroup Hilbert-basis predicate. -/
def polytopeHilbertBasis (P : Set (RealSpace n)) : Set (Lattice (n + 1)) :=
  Chapter01.Cones.hilbertBasis (coneLatticePoints P)

/-- [source] CLS2011 [locator] Lemma 2.2.16, p.71, maximum Hilbert-basis height.
[relation] supremum of the actual nonnegative last-coordinate heights of Hilbert-basis elements.
[status] definition [scope] the nonempty boundedness and maximum-attainment obligations are stated separately. -/
def maxHilbertHeight (P : Set (RealSpace n)) : ℕ :=
  sSup { k : ℕ | ∃ m ∈ polytopeHilbertBasis P, m (Fin.last n) = (k : ℤ) }

/-- [source] CLS2011 [locator] Example 2.2.4, p.66, standard lattice basis.
[relation] actual integer coordinate vector e_i.
[status] definition [scope] used consistently for the simplices, cubes and concrete examples. -/
def basisVector (i : Fin n) : Lattice n := fun j => if j = i then 1 else 0

/-- [source] CLS2011 [locator] Example 2.2.4, p.66.
[relation] actual convex hull of zero and the standard integral basis vectors.
[status] definition [scope] in rank zero this is the singleton zero polytope. -/
def standardSimplex (n : ℕ) : Set (RealSpace n) :=
  convexHull ℝ (insert 0 (Set.range (fun i : Fin n => realize (basisVector i))))

/-- [source] CLS2011 [locator] §2.2, p.64, cube; Example 2.2.20, p.73, zero-one polytopes.
[relation] actual unit cube with one interval inequality in each coordinate.
[status] definition [scope] all finite dimensions, including the point in rank zero. -/
def unitCube (n : ℕ) : Set (RealSpace n) :=
  { x | ∀ i, 0 ≤ x i ∧ x i ≤ 1 }

/-- [source] CLS2011 [locator] Example 2.2.6, p.67, the symmetric square; p.64, cube.
[relation] actual symmetric cube, specializing in rank two to the displayed square.
[status] definition [scope] coordinates independently range between -1 and 1. -/
def symmetricCube (n : ℕ) : Set (RealSpace n) :=
  { x | ∀ i, -(1 : ℝ) ≤ x i ∧ x i ≤ 1 }

/-- [source] CLS2011 [locator] Example 2.2.6, p.67, square polar; p.64, octahedron.
[relation] actual convex hull of the positive and negative standard basis vectors.
[status] definition [scope] zero is included in the generating set to give the rank-zero point convention. -/
def crossPolytope (n : ℕ) : Set (RealSpace n) :=
  convexHull ℝ (insert 0
    (Set.range (fun i : Fin n => realize (basisVector i)) ∪
      Set.range (fun i : Fin n => -realize (basisVector i))))

/-- [source] CLS2011 [locator] Examples 2.2.4, 2.2.7, 2.2.8, 2.2.11 and 2.2.15, pp.66--70.
[relation] actual ordered four-point configuration defining the nonnormal three-simplex.
[status] definition [scope] order is zero, e1, e2, e1+e2+3e3. -/
def reeveVertices : Fin 4 → Lattice 3 :=
  ![0, basisVector 0, basisVector 1,
    basisVector 0 + basisVector 1 + (3 : ℕ) • basisVector 2]

/-- [source] CLS2011 [locator] Example 2.2.4, p.66.
[relation] actual convex hull of the displayed four integral vertices.
[status] definition [scope] the parameter is fixed to the source height three. -/
def reeveSimplex : Set (RealSpace 3) :=
  convexHull ℝ (Set.range (fun i => realize (reeveVertices i)))

/-- [source] CLS2011 [locator] Exercise 2.2.13, p.74.
[relation] actual three-simplex with vertices zero, a e1, a e2 and e3.
[status] definition [scope] positive a is imposed in the source statements; the set is defined also at zero. -/
def weightedSimplex (a : ℕ) : Set (RealSpace 3) :=
  convexHull ℝ (Set.range (fun i : Fin 4 =>
    realize (![0, a • basisVector 0, a • basisVector 1, basisVector 2] i)))

/-- [source] CLS2011 [locator] §2.2, pp.63--64, finite hulls and boundedness.
[relation] boundedness and ambient dimension bound for actual finite convex hulls.
[status] statement; unproved [scope] no lattice assumption. -/
def polytopeBoundsStatement (P : Set (RealSpace n)) : Prop :=
  Polytope P → IsBounded P ∧ polytopeDimension P ≤ n

/-- [source] CLS2011 [locator] §2.2, p.63, vertices as zero-dimensional faces.
[relation] connects the point-based vertex predicate with the dimension-based source description.
[status] statement; unproved [scope] nonemptiness is explicit, so the empty face is never a vertex. -/
def zeroDimensionalFaceStatement (P Q : Set (RealSpace n)) : Prop :=
  Polytope P →
    (IsFace Q P ∧ faceDimension Q = 0 ↔
      ∃ v : RealSpace n, IsVertex P v ∧ Q = {v})

/-- [source] CLS2011 [locator] §2.2, p.65, simplices of the same dimension.
[relation] the actual face lattices of equal-dimensional simplices are combinatorially equivalent.
[status] statement; unproved [scope] no lattice or full-dimensional hypothesis. -/
def simplicesCombinatoriallyEquivalentStatement (P : Set (RealSpace n)) {m : ℕ}
    (Q : Set (RealSpace m)) : Prop :=
  IsSimplex P → IsSimplex Q → faceDimension P = faceDimension Q →
    CombinatoriallyEquivalent P Q

/-- [source] CLS2011 [locator] §2.2, p.65, polygons with the same number of vertices.
[relation] actual face-lattice equivalence for equal-vertex-count polygons.
[status] statement; unproved [scope] both polytopes have affine dimension two. -/
def polygonsCombinatoriallyEquivalentStatement (P Q : Set (RealSpace 2)) : Prop :=
  Polytope P → Polytope Q → FullDimensional P → FullDimensional Q →
    (vertices P).ncard = (vertices Q).ncard → CombinatoriallyEquivalent P Q

/-- [source] CLS2011 [locator] §2.2, p.65, scalar multiples of a finite convex hull.
[relation] scalar multiplication commutes with the actual finite convex hull.
[status] statement; unproved [scope] the displayed source assumes nonnegative r; the formula is valid for every real r. -/
def dilateFiniteHullStatement {r : ℕ} (A : Fin r → RealSpace n) (t : ℝ) : Prop :=
  dilate t (convexHull ℝ (Set.range A)) =
    convexHull ℝ (Set.range (fun i => t • A i))

/-- [source] CLS2011 [locator] §2.2, p.65, scaled half-space presentation.
[relation] scale all offsets of a bounded nonempty polytope by the same nonnegative scalar.
[status] statement; unproved [scope] the explicit nonempty condition is needed for the zero-scalar case. -/
def dilateHalfspacesStatement (P : Set (RealSpace n)) {s : ℕ}
    (u : Fin s → RealSpace n) (a : Fin s → ℝ) (t : ℝ) : Prop :=
  Polytope P → P.Nonempty → 0 ≤ t →
    P = { x | ∀ i, -(a i) ≤ realPairing (u i) x } →
      dilate t P = { x | ∀ i, -(t * a i) ≤ realPairing (u i) x }

/-- [source] CLS2011 [locator] §2.2, p.65, preservation of inward facet normals.
[relation] actual set of normals of nonempty facets, with every positive normalization allowed.
[status] definition [scope] empty facets of a point have no geometric inward normal here. -/
def facetNormals (P : Set (RealSpace n)) : Set (RealSpace n) :=
  { u | ∃ (F : Set (RealSpace n)) (a : ℝ), F.Nonempty ∧ FacetNormalData P F u a }

/-- [source] CLS2011 [locator] §2.2, p.65, last sentence of the first dilation paragraph.
[relation] literal printed nonnegative-scalar claim, retained separately from its positive-scalar correction.
[status] source_literal_known_false; excluded from proof backlog [scope] at t = 0 a full-dimensional square becomes a point and loses its nonempty facets. -/
def dilateFacetNormalsSourceLiteralStatement (P : Set (RealSpace n)) (t : ℝ) : Prop :=
  Polytope P → FullDimensional P → 0 ≤ t → facetNormals (dilate t P) = facetNormals P

/-- [source] CLS2011 [locator] §2.2, p.65, facet-normal sentence with necessary positivity qualification.
[relation] corrected assertion that positive dilations preserve the same inward facet-normal directions.
[status] statement; unproved [scope] strict positivity excludes the source's degenerate zero case. -/
def dilateFacetNormalsStatement (P : Set (RealSpace n)) (t : ℝ) : Prop :=
  Polytope P → FullDimensional P → 0 < t → facetNormals (dilate t P) = facetNormals P

/-- [source] CLS2011 [locator] §2.2, p.65, Minkowski sums of finite hulls.
[relation] the sum of the two actual convex hulls is the hull of all sums of generators.
[status] statement; unproved [scope] empty generating families retain their usual set-sum behavior. -/
def minkowskiFiniteHullsStatement {r s : ℕ}
    (A : Fin r → RealSpace n) (B : Fin s → RealSpace n) : Prop :=
  minkowskiSum (convexHull ℝ (Set.range A)) (convexHull ℝ (Set.range B)) =
    convexHull ℝ (Set.range (fun ij : Fin r × Fin s => A ij.1 + B ij.2))

/-- [source] CLS2011 [locator] §2.2, p.65, distributive law rP+sP=(r+s)P.
[relation] exact equality of actual sum and dilation sets.
[status] statement; unproved [scope] nonnegative scalars as in the source. -/
def dilateAddStatement (P : Set (RealSpace n)) (r s : ℝ) : Prop :=
  Polytope P → 0 ≤ r → 0 ≤ s →
    minkowskiSum (dilate r P) (dilate s P) = dilate (r + s) P

/-- [source] CLS2011 [locator] §2.2, p.65, polar polytope and bipolar equality.
[relation] actual polar is a polytope and taking the polar twice recovers P.
[status] statement; unproved [scope] the origin is an interior point and P is full dimensional. -/
def polarBipolarStatement (P : Set (RealSpace n)) : Prop :=
  Polytope P → FullDimensional P → (0 : RealSpace n) ∈ interior P →
    Polytope (polar P) ∧ polar (polar P) = P

/-- [source] CLS2011 [locator] §2.2, p.66, lattice vertices; Exercise 2.2.2(a), p.73.
[relation] exact criterion using all actual vertices.
[status] statement; unproved [scope] the ambient real polytope is fixed, so no convexity premise is omitted. -/
def latticeVerticesCriterionStatement (P : Set (RealSpace n)) : Prop :=
  Polytope P → (LatticePolytope P ↔ vertices P ⊆ Set.range (realize (n := n)))

/-- [source] CLS2011 [locator] §2.2, p.66, integral half-space inequalities.
[relation] a nonempty lattice polytope is cut out by finitely many integral normals and integral constants.
[status] statement; unproved [scope] normal vectors may be zero in degenerate unused inequalities. -/
def integralHalfspacePresentationStatement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → P.Nonempty →
    ∃ (s : ℕ) (u : Fin s → Lattice n) (b : Fin s → ℤ),
      P = { x | ∀ i, (b i : ℝ) ≤ realPairing (realize (u i)) x }

/-- [source] CLS2011 [locator] Equation (2.2.2), pp.66--67.
[relation] unique primitive inward lattice normal and integral offset for each facet.
[status] statement; unproved [scope] full dimensionality and positive rank exclude empty facets of a point. -/
def latticeFacetUniqueStatement (P F : Set (RealSpace n)) : Prop :=
  LatticePolytope P → FullDimensional P → 0 < n → IsFacet F P →
    ∃! ua : Lattice n × ℤ,
      ConeFaceStatements.PrimitiveLatticeVector ua.1 ∧
        FacetNormalData P F (realize ua.1) (ua.2 : ℝ)

/-- [source] CLS2011 [locator] Equation (2.2.2), pp.66--67, unique facet presentation.
[relation] simultaneous primitive lattice-normal presentation cuts out the actual polytope.
[status] statement; unproved [scope] normals and offsets are existential conclusions indexed by the actual facets. -/
def latticeFacetPresentationStatement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → FullDimensional P → 0 < n →
    ∃ (u : { F : Set (RealSpace n) // IsFacet F P } → Lattice n)
      (a : { F : Set (RealSpace n) // IsFacet F P } → ℤ),
      (∀ F, ConeFaceStatements.PrimitiveLatticeVector (u F) ∧
        FacetNormalData P F.val (realize (u F)) (a F : ℝ)) ∧
      P = { x | ∀ F, -(a F : ℝ) ≤ realPairing (realize (u F)) x }

/-- [source] CLS2011 [locator] §2.2, p.67, rational perturbations of simplicial or simple polytopes.
[relation] actual lattice-polytope realization of the same combinatorial type.
[status] statement; unproved [scope] applies separately to either simplicial or simple real polytopes. -/
def simpleOrSimplicialLatticeRealizationStatement (P : Set (RealSpace n)) : Prop :=
  (Simplicial P ∨ Simple P) →
    ∃ Q : Set (RealSpace n), LatticePolytope Q ∧ CombinatoriallyEquivalent P Q

/-- [source] CLS2011 [locator] §2.2, p.67, nonrational combinatorial types in dimensions at least eight.
[relation] existence of a real polytope with no combinatorially equivalent lattice-polytope realization.
[status] statement; unproved [scope] equivalence is excluded in every ambient lattice rank, not only the given coordinates. -/
def nonLatticeCombinatorialTypeStatement (d : ℕ) : Prop :=
  8 ≤ d → ∃ P : Set (RealSpace d), Polytope P ∧ FullDimensional P ∧
    ∀ (m : ℕ) (Q : Set (RealSpace m)),
      LatticePolytope Q → ¬ CombinatoriallyEquivalent P Q

/-- [source] CLS2011 [locator] §2.2, p.68, automatic inclusion in normality.
[relation] addition of actual lattice points in dilations always lands in the sum dilation.
[status] statement; unproved [scope] needs only convexity supplied by the polytope predicate. -/
def latticeDilationsAddInclusionStatement (P : Set (RealSpace n)) (k l : ℕ) : Prop :=
  Polytope P → minkowskiSum (LatticePoints (dilate (k : ℝ) P))
      (LatticePoints (dilate (l : ℝ) P)) ⊆
    LatticePoints (dilate ((k + l : ℕ) : ℝ) P)

/-- [source] CLS2011 [locator] §2.2, p.68, repeated-sum characterization.
[relation] normality is equivalent to generation of every positive-height lattice slice by points of P.
[status] statement; unproved [scope] the zero-fold sum is excluded exactly as in the source. -/
def normalRepeatedSumsStatement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P →
    (Normal P ↔ ∀ k : ℕ, 0 < k → latticePointSums k P = LatticePoints (dilate (k : ℝ) P))

/-- [source] CLS2011 [locator] §2.2, p.68, sentence that any basic simplex is normal.
[relation] literal implication using the printed translation-invariant basic definition.
[status] source_literal_known_false; excluded from proof backlog [scope] a nonintegral translate of the unit interval is basic by differences but is not a lattice polytope. -/
def basicNormalSourceLiteralStatement (P : Set (RealSpace n)) : Prop := Basic P → Normal P

/-- [source] CLS2011 [locator] §2.2, p.68; Exercise 2.2.5(c), p.73.
[relation] the basic-simplex normality assertion with its lattice-context hypothesis made explicit.
[status] statement; unproved [scope] the printed basis-of-differences definition is not silently changed. -/
def basicNormalStatement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → Basic P → Normal P

/-- [source] CLS2011 [locator] Theorem 2.2.12, pp.68--69.
[relation] every dilation by at least dimension minus one is normal.
[status] statement; unproved [scope] the source full dimensionality and dimension at least two are explicit. -/
def theorem_2_2_12_Statement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → FullDimensional P → 2 ≤ n →
    ∀ k : ℕ, n - 1 ≤ k → Normal (dilate (k : ℝ) P)

/-- [source] CLS2011 [locator] Equation (2.2.3), pp.68--69.
[relation] the stronger consecutive-slice equality proved inside Theorem 2.2.12.
[status] statement; unproved [scope] every integral k at least n-1 is represented by a natural number since n is at least two. -/
def equation_2_2_3_Statement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → FullDimensional P → 2 ≤ n →
    ∀ k : ℕ, n - 1 ≤ k →
      minkowskiSum (LatticePoints (dilate (k : ℝ) P)) (LatticePoints P) =
        LatticePoints (dilate ((k + 1 : ℕ) : ℝ) P)

/-- [source] CLS2011 [locator] Corollary 2.2.13, p.70.
[relation] every actual lattice polygon is normal.
[status] statement; unproved [scope] lower-dimensional lattice polytopes in the plane also satisfy the assertion. -/
def corollary_2_2_13_Statement (P : Set (RealSpace 2)) : Prop :=
  LatticePolytope P → Normal P

/-- [source] CLS2011 [locator] §2.2, p.70, cone and lattice-height construction.
[relation] real realization commutes with the fixed integer height lift.
[status] statement; unproved [scope] all integer heights and all lattice vectors. -/
def heightLiftRealizationStatement (m : Lattice n) (k : ℤ) : Prop :=
  realize (heightLift m k) = heightLiftReal (realize m) (k : ℝ)

/-- [source] CLS2011 [locator] §2.2, p.70, cone C(P).
[relation] the actual homogenized cone is strongly convex and rational polyhedral.
[status] statement; unproved [scope] includes the zero cone obtained from an empty lattice polytope. -/
def polytopeConeRationalStrongStatement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → RationalPolyhedral (polytopeCone P) ∧ StronglyConvex (polytopeCone P)

/-- [source] CLS2011 [locator] §2.2, p.70, height slices of C(P).
[relation] actual membership in the homogenized cone is the stated dilation slice.
[status] statement; unproved [scope] nonemptiness is necessary for the slice at height zero. -/
def polytopeConeSliceStatement (P : Set (RealSpace n)) (x : RealSpace n) (t : ℝ) : Prop :=
  Polytope P → P.Nonempty →
    (heightLiftReal x t ∈ polytopeCone P ↔ 0 ≤ t ∧ x ∈ dilate t P)

/-- [source] CLS2011 [locator] §2.2, p.70, correspondence of lattice points in slices.
[relation] the same actual height lift identifies lattice points in kP with cone lattice points of height k.
[status] statement; unproved [scope] nonempty lattice polytopes and all nonnegative integer heights. -/
def polytopeLatticeSliceStatement (P : Set (RealSpace n)) (m : Lattice n) (k : ℕ) : Prop :=
  LatticePolytope P → P.Nonempty →
    (m ∈ LatticePoints (dilate (k : ℝ) P) ↔ heightLift m (k : ℤ) ∈ coneLatticePoints P)

/-- [source] CLS2011 [locator] Lemma 2.2.14, p.70.
[relation] normality is exactly generation of the actual cone lattice-point semigroup in height one.
[status] statement; unproved [scope] both sides use the same fixed lattice embedding and homogenized cone. -/
def lemma_2_2_14_Statement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → (Normal P ↔ degreeOneSemigroup P = coneLatticePoints P)

/-- [source] CLS2011 [locator] §2.2, p.70, sentence after Lemma 2.2.14.
[relation] the height-one lattice points are exactly the Hilbert basis if and only if P is normal.
[status] statement; unproved [scope] Hilbert basis is the concrete nonzero indecomposable set. -/
def normalHilbertBasisStatement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → (Normal P ↔ heightOneGenerators P = polytopeHilbertBasis P)

/-- [source] CLS2011 [locator] Lemma 2.2.16, p.71, well-defined maximum height.
[relation] finiteness, positivity, attainment and upper-bound specification for the actual maximum.
[status] statement; unproved [scope] nonempty lattice polytopes have nonempty positive-height Hilbert basis. -/
def maxHilbertHeightWellDefinedStatement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → P.Nonempty →
    (polytopeHilbertBasis P).Finite ∧
      (∃ m ∈ polytopeHilbertBasis P, m (Fin.last n) = (maxHilbertHeight P : ℤ)) ∧
      ∀ m ∈ polytopeHilbertBasis P,
        0 < m (Fin.last n) ∧ m (Fin.last n) ≤ (maxHilbertHeight P : ℤ)

/-- [source] CLS2011; author errata at dacox.people.amherst.edu/toric/typos.pdf
[locator] Lemma 2.2.16(a), p.71; corrected first-printing lemma in author errata, PDF p.5.
[relation] the retained and corrected maximum-height bound.
[status] statement; unproved [scope] full dimensionality and dimension at least two are exactly the source hypotheses. -/
def lemma_2_2_16a_Statement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → FullDimensional P → 2 ≤ n → maxHilbertHeight P ≤ n - 1

/-- [source] CLS2011 first printing; author errata at dacox.people.amherst.edu/toric/typos.pdf
[locator] Lemma 2.2.16(b), p.71; withdrawn in author errata, PDF p.5.
[relation] literal first-printing dilation assertion, kept for source traceability.
[status] source_literal_withdrawn; excluded from proof backlog [scope] the author deletes this clause; no unproved or unsupported counterexample classification is substituted for that fact. -/
def lemma_2_2_16b_SourceLiteralStatement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → FullDimensional P → 2 ≤ n →
    ∀ k : ℕ, maxHilbertHeight P ≤ k → Normal (dilate (k : ℝ) P)

/-- [source] CLS2011 [locator] Proposition 2.2.18, pp.71--72.
[relation] normality of a lattice polytope implies saturation of every vertex semigroup.
[status] statement; unproved [scope] ambient-lattice saturation is used exactly as in Definition 2.2.17. -/
def proposition_2_2_18_Statement (P : Set (RealSpace n)) : Prop := Normal P → VeryAmple P

/-- [source] CLS2011 [locator] Corollary 2.2.19(a), p.71.
[relation] every dilation by at least dimension minus one is very ample.
[status] statement; unproved [scope] full dimensionality and dimension at least two are explicit. -/
def corollary_2_2_19a_Statement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → FullDimensional P → 2 ≤ n →
    ∀ k : ℕ, n - 1 ≤ k → VeryAmple (dilate (k : ℝ) P)

/-- [source] CLS2011 [locator] Corollary 2.2.19(b), p.71.
[relation] every two-dimensional lattice polygon is very ample.
[status] statement; unproved [scope] the source full-dimensional two-dimensional case is in RealSpace 2. -/
def corollary_2_2_19b_Statement (P : Set (RealSpace 2)) : Prop :=
  LatticePolytope P → FullDimensional P → VeryAmple P

/-- [source] CLS2011 [locator] Exercise 2.2.12, p.74; Theorem 2.3.1 proof, pp.75--76.
[relation] the real-difference tangent cone equals the cone generated by actual lattice-point differences.
[status] statement; unproved [scope] the equality is derived from the lattice-polytope hypothesis. -/
def tangentConeLatticeGeneratorsStatement (P : Set (RealSpace n)) (m : Lattice n) : Prop :=
  LatticePolytope P →
    tangentCone P (realize m) =
      PointedCone.hull ℝ (realize '' ((fun m' : Lattice n => m' - m) '' LatticePoints P))

/-- [source] CLS2011 [locator] Exercise 2.2.12, p.74; Exercise 2.3.1, p.83.
[relation] the actual tangent cone at a vertex is strongly convex, rational polyhedral and of the same dimension.
[status] statement; unproved [scope] no full dimensionality is required for these three assertions. -/
def tangentConePropertiesStatement (P : Set (RealSpace n)) (m : Lattice n) : Prop :=
  LatticePolytope P → IsVertex P (realize m) →
    RationalPolyhedral (tangentCone P (realize m)) ∧
      StronglyConvex (tangentCone P (realize m)) ∧
      ConeFaceStatements.coneDimension (tangentCone P (realize m)) = polytopeDimension P

/-- [source] CLS2011 [locator] Definition 2.2.17, p.71; Exercise 2.2.12, p.74; Theorem 2.3.1, pp.75--76.
[relation] vertex-semigroup saturation is equivalent to containing every lattice point of its actual cone.
[status] statement; unproved [scope] this is the explicit bridge used by the later affine charts. -/
def vertexSaturationConeCriterionStatement (P : Set (RealSpace n)) (m : Lattice n) : Prop :=
  LatticePolytope P → IsVertex P (realize m) →
    (Toric.IsSaturated (vertexSemigroup P m) ↔
      vertexSemigroup P m = Toric.latticePoints (tangentCone P (realize m)))

end Toric.CLS.Chapter02.Polytopes
