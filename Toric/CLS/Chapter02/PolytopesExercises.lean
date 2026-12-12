module

public import Toric.CLS.Chapter02.Polytopes
public import Toric.CLS.Chapter02.ProjectiveToric
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Topology.Algebra.Projectivization

/-!
# CLS §2.2 examples, exercises and proof constructions

All statements use concrete polytopes, lattice sets and maps.  Source-literal
errors and author-withdrawn assertions remain explicitly marked proposition
definitions and are excluded from the ordinary proof backlog.  The author's
replacement for Exercise 2.2.9 is tracked separately from the first printing.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace Toric.CLS.Chapter02.PolytopesExercises

open Polytopes
open ProjectiveToric

variable {n : ℕ}

/-- [source] CLS2011 [locator] Example 2.2.2, p.64, doubly-stochastic matrices.
[relation] actual nonnegative matrices with every row and column sum equal to one.
[status] definition [scope] matrices are flattened by the fixed finProdFinEquiv coordinate equivalence. -/
def birkhoffPolytope (d : ℕ) : Set (RealSpace (d * d)) :=
  { x | (∀ i j : Fin d, 0 ≤ x (finProdFinEquiv (i, j))) ∧
      (∀ i : Fin d, (∑ j : Fin d, x (finProdFinEquiv (i, j))) = 1) ∧
      ∀ j : Fin d, (∑ i : Fin d, x (finProdFinEquiv (i, j))) = 1 }

/-- [source] CLS2011 [locator] Examples 2.2.2 and 2.2.5, pp.64,66, permutation matrices.
[relation] actual zero-one matrix with entry one at (i,σ(i)).
[status] definition [scope] the same flattening identifies integral matrices with the ambient lattice. -/
def permutationMatrixVector {d : ℕ} (σ : Equiv.Perm (Fin d)) : Lattice (d * d) :=
  fun k => if ((finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)).symm k).2 =
    σ ((finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)).symm k).1 then 1 else 0

/-- [source] CLS2011 [locator] Example 2.2.2, p.64, bounds on the matrix entries.
[relation] every doubly-stochastic coordinate lies between zero and one.
[status] statement; unproved [scope] all matrix sizes; positive size is not needed for this entrywise assertion. -/
def example_2_2_2_EntryBoundsStatement (d : ℕ) : Prop :=
  ∀ x ∈ birkhoffPolytope d, ∀ i : Fin (d * d), 0 ≤ x i ∧ x i ≤ 1

/-- [source] CLS2011 [locator] Example 2.2.2, p.64, Birkhoff--von Neumann polytope.
[relation] boundedness, polytope structure, exact vertices, vertex count and affine dimension.
[status] statement; unproved [scope] d is positive for the source matrix-size and dimension convention. -/
def example_2_2_2_Statement (d : ℕ) : Prop :=
  0 < d →
    IsBounded (birkhoffPolytope d) ∧ Polytope (birkhoffPolytope d) ∧
    vertices (birkhoffPolytope d) =
      Set.range (fun σ : Equiv.Perm (Fin d) => realize (permutationMatrixVector σ)) ∧
    (vertices (birkhoffPolytope d)).ncard = d.factorial ∧
    polytopeDimension (birkhoffPolytope d) = (d - 1) ^ 2

/-- [source] CLS2011 [locator] §2.2, p.64, the Platonic-solid examples.
[relation] actual golden-ratio constant in standard real coordinates for two solids.
[status] definition [scope] used only to specify explicit finite sets, not to assume combinatorial properties. -/
def goldenRatio : ℝ := (1 + Real.sqrt 5) / 2

/-- [source] CLS2011 [locator] §2.2, p.64, icosahedron.
[relation] actual convex hull of the twelve standard icosahedral coordinate vectors.
[status] definition [scope] every sign is explicitly constrained to plus or minus one. -/
def regularIcosahedron : Set (RealSpace 3) :=
  convexHull ℝ { x | ∃ a b : ℝ, (a = -1 ∨ a = 1) ∧ (b = -1 ∨ b = 1) ∧
    (x = ![0, a, b * goldenRatio] ∨ x = ![a, b * goldenRatio, 0] ∨
      x = ![b * goldenRatio, 0, a]) }

/-- [source] CLS2011 [locator] §2.2, p.64, dodecahedron.
[relation] actual convex hull of the twenty standard dodecahedral coordinate vectors.
[status] definition [scope] eight cube corners and twelve golden-ratio vectors are specified explicitly. -/
def regularDodecahedron : Set (RealSpace 3) :=
  convexHull ℝ { x | (∀ i, x i = -1 ∨ x i = 1) ∨
    ∃ a b : ℝ, (a = -1 ∨ a = 1) ∧ (b = -1 ∨ b = 1) ∧
      (x = ![0, a / goldenRatio, b * goldenRatio] ∨
        x = ![a / goldenRatio, b * goldenRatio, 0] ∨
        x = ![b * goldenRatio, 0, a / goldenRatio]) }

/-- [source] CLS2011 [locator] §2.2, p.64, examples after Definition 2.2.3.
[relation] the five named solids have the stated simplex, simplicial or simple property.
[status] statement; unproved [scope] each name refers to the concrete coordinate polytope defined here. -/
def platonicSolidExamplesStatement : Prop :=
  (IsSimplex (standardSimplex 3) ∧ polytopeDimension (standardSimplex 3) = 3) ∧
    Simplicial (crossPolytope 3) ∧ Simplicial regularIcosahedron ∧
    Simple (symmetricCube 3) ∧ Simple regularDodecahedron

/-- [source] CLS2011 [locator] Example 2.2.4, p.66, standard simplex coordinates.
[relation] actual ordered zero-and-standard-basis configuration.
[status] definition [scope] coordinate zero is the zero vertex; later indices are the corresponding basis vectors. -/
def standardSimplexConfiguration (n : ℕ) : Fin (n + 1) → Lattice n :=
  fun i => if h : i.val = 0 then 0 else
    basisVector ⟨i.val - 1, by have := i.isLt; omega⟩

/-- [source] CLS2011 [locator] Example 2.2.4, p.66.
[relation] the standard and displayed height-three simplices are actual lattice simplices of the claimed dimensions.
[status] statement; unproved [scope] their combinatorial equivalence does not assert integral affine equivalence. -/
def example_2_2_4_Statement (d : ℕ) : Prop :=
  LatticePolytope (standardSimplex d) ∧ IsSimplex (standardSimplex d) ∧
    FullDimensional (standardSimplex d) ∧
    LatticePolytope reeveSimplex ∧ IsSimplex reeveSimplex ∧ FullDimensional reeveSimplex ∧
    CombinatoriallyEquivalent (standardSimplex 3) reeveSimplex

/-- [source] CLS2011 [locator] Example 2.2.5, p.66.
[relation] the Birkhoff polytope is a lattice polytope in the actual integer-matrix lattice.
[status] statement; unproved [scope] matrix size zero gives the zero-dimensional point and is also valid. -/
def example_2_2_5_Statement (d : ℕ) : Prop := LatticePolytope (birkhoffPolytope d)

/-- [source] CLS2011 [locator] Example 2.2.6, p.67, square facet normals.
[relation] the actual four inward primitive normal vectors of the square.
[status] definition [scope] order is e1, -e1, e2, -e2. -/
def squareFacetNormals : Fin 4 → Lattice 2 :=
  ![basisVector 0, -basisVector 0, basisVector 1, -basisVector 1]

/-- [source] CLS2011 [locator] Example 2.2.6, p.67.
[relation] explicit square inequalities, polar and integral polar vertices.
[status] statement; unproved [scope] the common facet offset is one. -/
def example_2_2_6_Statement : Prop :=
  symmetricCube 2 = { x | ∀ i : Fin 4, -(1 : ℝ) ≤ realPairing (realize (squareFacetNormals i)) x } ∧
    (∀ i : Fin 4, FacetNormalData (symmetricCube 2)
      (symmetricCube 2 ∩ affineHyperplane (realize (squareFacetNormals i)) (-1))
      (realize (squareFacetNormals i)) 1) ∧
    polar (symmetricCube 2) = crossPolytope 2 ∧ LatticePolytope (polar (symmetricCube 2))

/-- [source] CLS2011 [locator] Example 2.2.7, p.67; Exercise 2.2.3(a), p.73.
[relation] the four actual integral facet normals of the height-three simplex.
[status] definition [scope] the final normal points inward from its sloping facet. -/
def reeveFacetNormals : Fin 4 → Lattice 3 :=
  ![basisVector 2, (3 : ℕ) • basisVector 0 - basisVector 2,
    (3 : ℕ) • basisVector 1 - basisVector 2,
    -((3 : ℕ) • basisVector 0) - (3 : ℕ) • basisVector 1 + basisVector 2]

/-- [source] CLS2011 [locator] Example 2.2.7, p.67, facet constants.
[relation] actual integral offsets in the inward convention pairing at least -a.
[status] definition [scope] the first three offsets vanish and the final offset is three. -/
def reeveFacetOffsets : Fin 4 → ℤ := ![0, 0, 0, 3]

/-- [source] CLS2011 [locator] Example 2.2.7, p.67; Exercise 2.2.3(a), p.73.
[relation] exact defining inequalities and exhaustiveness of the four actual facets.
[status] statement; unproved [scope] primitive-normal and facet conditions are conclusions. -/
def reeveFacetPresentationStatement : Prop :=
  reeveSimplex = { x | ∀ i : Fin 4,
      -(reeveFacetOffsets i : ℝ) ≤ realPairing (realize (reeveFacetNormals i)) x } ∧
    (∀ i : Fin 4, ConeFaceStatements.PrimitiveLatticeVector (reeveFacetNormals i) ∧
      FacetNormalData reeveSimplex
        (reeveSimplex ∩ affineHyperplane (realize (reeveFacetNormals i)) (-(reeveFacetOffsets i : ℝ)))
        (realize (reeveFacetNormals i)) (reeveFacetOffsets i : ℝ)) ∧
    Set.range (fun i : Fin 4 => reeveSimplex ∩
      affineHyperplane (realize (reeveFacetNormals i)) (-(reeveFacetOffsets i : ℝ))) =
        { F | IsFacet F reeveSimplex }

/-- [source] CLS2011 [locator] Example 2.2.7, p.67, replacing the last right-hand side by -1.
[relation] the new integral inequalities cut out one third of the simplex, which has nonintegral vertices.
[status] statement; unproved [scope] demonstrates that integral inequalities alone do not imply lattice vertices. -/
def example_2_2_7_NonLatticeDilateStatement : Prop :=
  dilate (1 / 3 : ℝ) reeveSimplex =
    { x | 0 ≤ realPairing (realize (reeveFacetNormals 0)) x ∧
      0 ≤ realPairing (realize (reeveFacetNormals 1)) x ∧
      0 ≤ realPairing (realize (reeveFacetNormals 2)) x ∧
      -(1 : ℝ) ≤ realPairing (realize (reeveFacetNormals 3)) x } ∧
    ¬ LatticePolytope (dilate (1 / 3 : ℝ) reeveSimplex)

/-- [source] CLS2011 [locator] Example 2.2.8, p.67; Exercise 2.2.3(b), p.73.
[relation] both displayed simplices have only their four vertices as lattice points.
[status] statement; unproved [scope] the two complete lattice-point configurations are fixed actual maps. -/
def example_2_2_8_LatticePointsStatement : Prop :=
  IsLatticePointConfiguration (standardSimplex 3) (standardSimplexConfiguration 3) ∧
    IsLatticePointConfiguration reeveSimplex reeveVertices ∧
    vertices reeveSimplex = Set.range (fun i => realize (reeveVertices i))

/-- [source] CLS2011 [locator] Example 2.2.8, p.67, nonzero vertices and integral bases.
[relation] the standard vertices form an integral basis but the three nonzero height-three vertices do not.
[status] statement; unproved [scope] both basis conclusions concern actual lattice maps. -/
def example_2_2_8_BasisDifferenceStatement : Prop :=
  (∃ b : Module.Basis (Fin 3) ℤ (Lattice 3), ∀ i, b i = basisVector i) ∧
    ¬ ∃ b : Module.Basis (Fin 3) ℤ (Lattice 3),
      b 0 = reeveVertices 1 ∧ b 1 = reeveVertices 2 ∧ b 2 = reeveVertices 3

/-- [source] CLS2011 [locator] Example 2.2.8, p.67.
[relation] both actual four-coordinate projective monomial closures are all of projective three-space.
[status] statement; unproved [scope] equality is in the shared ProjectivePoint 4 model from §2.0--2.1, with the displayed actual configurations. -/
def example_2_2_8_ProjectiveStatement : Prop :=
  projectiveMonomialClosure (standardSimplexConfiguration 3) =
      (Set.univ : Set (ProjectivePoint 4)) ∧
    projectiveMonomialClosure reeveVertices = (Set.univ : Set (ProjectivePoint 4))

/-- [source] CLS2011 [locator] Example 2.2.11, p.68.
[relation] actual degree-two hole e1+e2+e3.
[status] definition [scope] this point is used in the same displayed simplex and in its Hilbert basis. -/
def reeveHole : Lattice 3 := basisVector 0 + basisVector 1 + basisVector 2

/-- [source] CLS2011 [locator] Example 2.2.11, p.68.
[relation] the displayed degree-two point lies in 2P but has no decomposition into two lattice points of P.
[status] statement; unproved [scope] nonnormality and nonbasicness are conclusions for the actual simplex. -/
def example_2_2_11_Statement : Prop :=
  reeveHole ∈ LatticePoints (dilate 2 reeveSimplex) ∧
    reeveHole ∉ minkowskiSum (LatticePoints reeveSimplex) (LatticePoints reeveSimplex) ∧
    ¬ Normal reeveSimplex ∧ ¬ Basic reeveSimplex

/-- [source] CLS2011 [locator] Example 2.2.11, p.68, displayed convex combination.
[relation] exact arithmetic of the source convex coefficients.
[status] statement; unproved [scope] terms are evaluated in the fixed real realization. -/
def reeveHoleConvexCombinationStatement : Prop :=
  realize reeveHole =
    (1 / 6 : ℝ) • (2 • realize (reeveVertices 0)) +
    (1 / 3 : ℝ) • (2 • realize (reeveVertices 1)) +
    (1 / 3 : ℝ) • (2 • realize (reeveVertices 2)) +
    (1 / 6 : ℝ) • (2 • realize (reeveVertices 3))

/-- [source] CLS2011 [locator] Example 2.2.15, p.70.
[relation] actual six integral generators displayed for the homogenized cone.
[status] definition [scope] the last two elements have height two, with third spatial coordinate one and two. -/
def reeveHilbertVectors : Fin 6 → Lattice 4 :=
  ![heightLift (reeveVertices 0) 1, heightLift (reeveVertices 1) 1,
    heightLift (reeveVertices 2) 1, heightLift (reeveVertices 3) 1,
    heightLift reeveHole 2,
    heightLift (basisVector 0 + basisVector 1 + (2 : ℕ) • basisVector 2) 2]

/-- [source] CLS2011 [locator] Example 2.2.15, p.70; Exercise 2.2.3(d), p.73.
[relation] exact Hilbert basis, its maximum height, and the valid normality assertion for 2P.
[status] statement; unproved [scope] 2P normal follows from Theorem 2.2.12, independently of the withdrawn Lemma 2.2.16(b). -/
def example_2_2_15_Statement : Prop :=
  polytopeHilbertBasis reeveSimplex = Set.range reeveHilbertVectors ∧
    maxHilbertHeight reeveSimplex = 2 ∧ Normal (dilate 2 reeveSimplex)

/-- [source] CLS2011 [locator] Example 2.2.20, p.72, the ten three-subsets.
[relation] actual ordered zero-one integral configuration from the source.
[status] definition [scope] source indices 1,...,6 are represented by coordinates 0,...,5. -/
def projectivePlaneConfiguration : Fin 10 → Lattice 6 :=
  ![![1,1,1,0,0,0], ![1,1,0,1,0,0], ![1,0,1,0,1,0], ![1,0,0,1,0,1],
    ![1,0,0,0,1,1], ![0,1,1,0,0,1], ![0,1,0,1,1,0], ![0,1,0,0,1,1],
    ![0,0,1,1,1,0], ![0,0,1,1,0,1]]

/-- [source] CLS2011 [locator] Example 2.2.20, p.72.
[relation] actual convex hull of the ten specified vectors.
[status] definition [scope] the ambient rank is six but the polytope has affine dimension five. -/
def projectivePlanePolytope : Set (RealSpace 6) :=
  convexHull ℝ (Set.range (fun i => realize (projectivePlaneConfiguration i)))

/-- [source] CLS2011 [locator] Example 2.2.20, p.72, the degree-two hole.
[relation] actual all-ones lattice vector.
[status] definition [scope] fixed in the same rank-six lattice as the displayed polytope. -/
def projectivePlaneHole : Lattice 6 := fun _ => 1

/-- [source] CLS2011 [locator] Example 2.2.20, p.72; Exercise 2.2.10(a), p.74.
[relation] the ten given points are exactly the lattice points and vertices, and all coordinate sums equal three.
[status] statement; unproved [scope] dimension five is stated rather than replaced by ambient rank six. -/
def example_2_2_20_ConfigurationStatement : Prop :=
  IsLatticePointConfiguration projectivePlanePolytope projectivePlaneConfiguration ∧
    vertices projectivePlanePolytope = Set.range (fun i => realize (projectivePlaneConfiguration i)) ∧
    polytopeDimension projectivePlanePolytope = 5 ∧
    ∀ x ∈ projectivePlanePolytope, (∑ i : Fin 6, x i) = 3

/-- [source] CLS2011 [locator] Example 2.2.20, p.72, averaging calculation and nonnormality.
[relation] exact average, degree-two membership and failed two-point decomposition.
[status] statement; unproved [scope] nonnormality is for the displayed ambient lattice. -/
def example_2_2_20_HoleStatement : Prop :=
  realize projectivePlaneHole =
      (1 / 5 : ℝ) • (∑ i : Fin 10, realize (projectivePlaneConfiguration i)) ∧
    projectivePlaneHole ∈ LatticePoints (dilate 2 projectivePlanePolytope) ∧
    projectivePlaneHole ∉ minkowskiSum (LatticePoints projectivePlanePolytope)
      (LatticePoints projectivePlanePolytope) ∧ ¬ Normal projectivePlanePolytope

/-- [source] CLS2011 [locator] Example 2.2.20, p.72, Hilbert basis computation.
[relation] exact height-one generators plus the single degree-two hole.
[status] statement; unproved [scope] expresses the mathematical computation independently of the named external software. -/
def example_2_2_20_HilbertBasisStatement : Prop :=
  polytopeHilbertBasis projectivePlanePolytope =
    heightOneGenerators projectivePlanePolytope ∪ {heightLift projectivePlaneHole 2}

/-- [source] CLS2011 [locator] Example 2.2.20, pp.72--73; Exercise 2.2.10(b), p.74.
[relation] explicit indices for all ten missing three-summand decompositions.
[status] definition [scope] each tuple specifies actual source vertices; no equality is assumed as data. -/
def projectivePlaneTripleWitnesses : Fin 10 → Fin 10 × Fin 10 × Fin 10 :=
  ![(1,2,5), (0,3,6), (0,4,8), (1,4,9), (2,3,7),
    (0,7,9), (1,7,8), (4,5,6), (2,6,9), (3,5,8)]

/-- [source] CLS2011 [locator] Example 2.2.20, pp.72--73; Exercise 2.2.10(b), p.74.
[relation] the ten exact identities put the degree-two hole into each vertex semigroup.
[status] statement; unproved [scope] includes the source displayed identity when the vertex index is zero. -/
def example_2_2_20_VertexDecompositionsStatement : Prop :=
  ∀ i : Fin 10,
    projectivePlaneHole + projectivePlaneConfiguration i =
      projectivePlaneConfiguration (projectivePlaneTripleWitnesses i).1 +
      projectivePlaneConfiguration (projectivePlaneTripleWitnesses i).2.1 +
      projectivePlaneConfiguration (projectivePlaneTripleWitnesses i).2.2

/-- [source] CLS2011 [locator] Example 2.2.20, pp.72--73; Exercise 2.2.10(b), p.74.
[relation] the actual polytope is very ample despite not being normal.
[status] statement; unproved [scope] saturation is asserted in the full rank-six ambient lattice. -/
def example_2_2_20_VeryAmpleStatement : Prop :=
  VeryAmple projectivePlanePolytope ∧ ¬ Normal projectivePlanePolytope

/-- [source] CLS2011 [locator] Example 2.2.20, p.73, five-dimensional zero-one coordinates.
[relation] actual ordered ten-point configuration printed in the source.
[status] definition [scope] this is kept distinct from the rank-six configuration. -/
def fiveDimensionalConfiguration : Fin 10 → Lattice 5 :=
  ![![0,0,0,0,0], ![0,0,0,0,1], ![0,0,1,1,0], ![0,1,0,1,1], ![0,1,1,1,0],
    ![1,0,1,0,1], ![1,0,1,1,1], ![1,1,0,0,0], ![1,1,0,1,1], ![1,1,1,0,0]]

/-- [source] CLS2011 [locator] Example 2.2.20, p.73.
[relation] actual convex hull of the printed zero-one coordinates.
[status] definition [scope] affine equivalence with the earlier rank-six presentation is a separate target. -/
def fiveDimensionalPolytope : Set (RealSpace 5) :=
  convexHull ℝ (Set.range (fun i => realize (fiveDimensionalConfiguration i)))

/-- [source] CLS2011 [locator] Example 2.2.20, p.73, affine-equivalent five-dimensional coordinates.
[relation] explicit affine coordinate formula realizing the displayed equivalence.
[status] definition [scope] on the hyperplane with coordinate sum three, the map is bijective onto R^5. -/
def projectivePlaneAffineCoordinates (x : RealSpace 6) : RealSpace 5 :=
  ![1 - x 0, x 5, x 4, 1 - x 1, x 3]

/-- [source] CLS2011 [locator] Example 2.2.20, p.73, correspondence of the two vertex lists.
[relation] explicit permutation matching the two printed orders under the fixed affine coordinate map.
[status] definition [scope] this is a concrete index function; bijectivity and matching are asserted separately. -/
def projectivePlaneVertexReindex : Fin 10 → Fin 10 := ![0,1,2,3,4,7,5,9,6,8]

/-- [source] CLS2011 [locator] Example 2.2.20, p.73, affine equivalence.
[relation] an actual affine linear map is bijective on the original affine hull and maps P onto the printed five-dimensional polytope.
[status] statement; unproved [scope] no impossible ambient equivalence between dimensions six and five is asserted. -/
def example_2_2_20_AffineEquivalenceStatement : Prop :=
  ∃ (L : RealSpace 6 →ₗ[ℝ] RealSpace 5) (b : RealSpace 5),
    (∀ x, L x + b = projectivePlaneAffineCoordinates x) ∧
      Set.BijOn projectivePlaneAffineCoordinates
        (affineSpan ℝ projectivePlanePolytope : Set (RealSpace 6)) Set.univ ∧
      projectivePlaneAffineCoordinates '' projectivePlanePolytope = fiveDimensionalPolytope ∧
      Function.Bijective projectivePlaneVertexReindex ∧
      ∀ i, projectivePlaneAffineCoordinates (realize (projectivePlaneConfiguration i)) =
        realize (fiveDimensionalConfiguration (projectivePlaneVertexReindex i))

/-- [source] CLS2011 [locator] Example 2.2.20, p.73, two-neighborliness.
[relation] every pair of distinct actual vertices spans an edge.
[status] definition [scope] convexHull of the two points is the actual candidate edge. -/
def TwoNeighborly (P : Set (RealSpace n)) : Prop :=
  ∀ v ∈ vertices P, ∀ w ∈ vertices P, v ≠ w → IsEdge (convexHull ℝ {v, w}) P

/-- [source] CLS2011 [locator] Example 2.2.20, p.73, 10 vertices, 45 edges and two-neighborliness.
[relation] the valid numerical and face-incidence properties of the displayed polytope.
[status] statement; unproved [scope] the separate false global maximality sentence is not part of this assertion. -/
def example_2_2_20_EdgesStatement : Prop :=
  FullDimensional fiveDimensionalPolytope ∧
    vertices fiveDimensionalPolytope = Set.range (fun i => realize (fiveDimensionalConfiguration i)) ∧
    (vertices fiveDimensionalPolytope).ncard = 10 ∧
    { E : Set (RealSpace 5) | IsEdge E fiveDimensionalPolytope }.ncard = 45 ∧
    TwoNeighborly fiveDimensionalPolytope

/-- [source] CLS2011 [locator] Example 2.2.20, p.73, global maximum-edge sentence.
[relation] literal global assertion that all five-dimensional zero-one polytopes have at most 45 edges.
[status] source_literal_known_false; excluded from proof backlog [scope] the five-dimensional unit cube has 80 edges; no missing source qualification is guessed. -/
def example_2_2_20_MaximumEdgesSourceLiteralStatement : Prop :=
  ∀ Q : Set (RealSpace 5), Polytope Q → FullDimensional Q →
    vertices Q ⊆ { x | ∀ i, x i = 0 ∨ x i = 1 } →
      { E : Set (RealSpace 5) | IsEdge E Q }.ncard ≤ 45

/-- [source] CLS2011 [locator] Example 2.2.20, p.73, counterexample to the printed global maximum.
[relation] explicit mathematical certificate for the independently identified source error.
[status] statement; unproved [scope] this records the actual five-dimensional cube, not an invented correction of the source claim. -/
def fiveCubeCounterexampleStatement : Prop :=
  Polytope (unitCube 5) ∧ FullDimensional (unitCube 5) ∧
    vertices (unitCube 5) = { x | ∀ i, x i = 0 ∨ x i = 1 } ∧
    { E : Set (RealSpace 5) | IsEdge E (unitCube 5) }.ncard = 80

/-- [source] CLS2011 [locator] Exercise 2.2.1(a), p.73.
[relation] positive facet offsets and the exact vertex-hull formula for the polar.
[status] statement; unproved [scope] actual supporting pairs are supplied for the actual facets; positive rank excludes the empty-facet convention for a point. -/
def exercise_2_2_1a_Statement (P : Set (RealSpace n)) : Prop :=
  Polytope P → FullDimensional P → 0 < n → (0 : RealSpace n) ∈ interior P →
    ∀ (u : { F : Set (RealSpace n) // IsFacet F P } → RealSpace n)
      (a : { F : Set (RealSpace n) // IsFacet F P } → ℝ),
      (∀ F, FacetNormalData P F.val (u F) (a F)) →
        (∀ F, 0 < a F) ∧
          polar P = convexHull ℝ (Set.range (fun F => (a F)⁻¹ • u F))

/-- [source] CLS2011 [locator] Exercise 2.2.1(b), p.73.
[relation] polarity interchanges simple and simplicial polytopes in both directions.
[status] statement; unproved [scope] source full dimensionality and the interior-origin condition are explicit. -/
def exercise_2_2_1b_Statement (P : Set (RealSpace n)) : Prop :=
  Polytope P → FullDimensional P → (0 : RealSpace n) ∈ interior P →
    (Simplicial P ↔ Simple (polar P)) ∧ (Simple P ↔ Simplicial (polar P))

/-- [source] CLS2011 [locator] Exercise 2.2.1(c), p.73.
[relation] the polar of a positive dilation is the inverse dilation of the polar.
[status] statement; unproved [scope] strict positivity is retained exactly. -/
def exercise_2_2_1c_Statement (P : Set (RealSpace n)) (r : ℝ) : Prop :=
  Polytope P → FullDimensional P → (0 : RealSpace n) ∈ interior P → 0 < r →
    polar (dilate r P) = dilate r⁻¹ (polar P)

/-- [source] CLS2011 [locator] Exercise 2.2.1(d), p.73.
[relation] concrete counterexample: the integral interval [-2,2] has nonintegral polar endpoints.
[status] statement; unproved [scope] all requested properties refer to one fixed actual polytope. -/
def exercise_2_2_1d_Statement : Prop :=
  LatticePolytope (dilate 2 (symmetricCube 1)) ∧
    FullDimensional (dilate 2 (symmetricCube 1)) ∧
    (0 : RealSpace 1) ∈ interior (dilate 2 (symmetricCube 1)) ∧
    ¬ LatticePolytope (polar (dilate 2 (symmetricCube 1)))

/-- [source] CLS2011 [locator] Exercise 2.2.2(a), p.73.
[relation] exact lattice-vertex criterion, shared with the source main-text claim.
[status] statement; unproved [scope] alias of the same complete proposition, not an independent assumption. -/
def exercise_2_2_2a_Statement (P : Set (RealSpace n)) : Prop :=
  latticeVerticesCriterionStatement P

/-- [source] CLS2011 [locator] Exercise 2.2.2(b), p.73.
[relation] a polytope is lattice precisely when it is the real convex hull of all of its lattice points.
[status] statement; unproved [scope] the actual embedding of its lattice points is shown explicitly. -/
def exercise_2_2_2b_Statement (P : Set (RealSpace n)) : Prop :=
  Polytope P → (LatticePolytope P ↔ P = convexHull ℝ (realize '' LatticePoints P))

/-- [source] CLS2011 [locator] Exercise 2.2.2(c), p.73.
[relation] faces of lattice polytopes remain lattice polytopes.
[status] statement; unproved [scope] includes the actual empty and improper faces. -/
def exercise_2_2_2c_Statement (P Q : Set (RealSpace n)) : Prop :=
  LatticePolytope P → IsFace Q P → LatticePolytope Q

/-- [source] CLS2011 [locator] Exercise 2.2.2(d), p.73.
[relation] lattice polytopes are closed under actual Minkowski sums and integral scalar images.
[status] statement; unproved [scope] negative integral multiples are also valid, although the main-text dilation discussion uses nonnegative scalars. -/
def exercise_2_2_2d_Statement (P Q : Set (RealSpace n)) (k : ℤ) : Prop :=
  LatticePolytope P → LatticePolytope Q →
    LatticePolytope (minkowskiSum P Q) ∧ LatticePolytope (dilate (k : ℝ) P)

/-- [source] CLS2011 [locator] Exercise 2.2.3(a), p.73.
[relation] complete facet calculation requested for the specified Reeve simplex.
[status] statement; unproved [scope] includes primitive normals and all facets, not only the displayed inequalities. -/
def exercise_2_2_3a_Statement : Prop := reeveFacetPresentationStatement

/-- [source] CLS2011 [locator] Exercise 2.2.3(b), p.73.
[relation] the exact lattice points are its four displayed vertices.
[status] statement; unproved [scope] actual set equality, not a cardinality-only assertion. -/
def exercise_2_2_3b_Statement : Prop :=
  LatticePoints reeveSimplex = Set.range reeveVertices ∧
    vertices reeveSimplex = Set.range (fun i => realize (reeveVertices i))

/-- [source] CLS2011 [locator] Exercise 2.2.3(c), p.73.
[relation] the specified simplex's lattice-point configuration gives the whole actual projective three-space.
[status] statement; unproved [scope] the literal configuration is used, and the target is set equality in ProjectivePoint 4. -/
def exercise_2_2_3c_Statement : Prop :=
  projectiveMonomialClosure reeveVertices = (Set.univ : Set (ProjectivePoint 4))

/-- [source] CLS2011 [locator] Exercise 2.2.3(d), p.73.
[relation] exact Hilbert-basis set requested in the exercise.
[status] statement; unproved [scope] every displayed generator belongs to the same actual homogenized cone lattice. -/
def exercise_2_2_3d_Statement : Prop :=
  polytopeHilbertBasis reeveSimplex = Set.range reeveHilbertVectors

/-- [source] CLS2011 [locator] Exercise 2.2.4, p.73.
[relation] every one-dimensional lattice polytope is normal.
[status] statement; unproved [scope] the ambient lattice rank may exceed one. -/
def exercise_2_2_4_Statement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → polytopeDimension P = 1 → Normal P

/-- [source] CLS2011 [locator] Exercise 2.2.5(a), p.73.
[relation] the basis-of-differences condition is independent of the chosen vertex.
[status] statement; unproved [scope] uses the literal translation-invariant basic definition, so no lattice-vertex premise is needed. -/
def exercise_2_2_5a_Statement (P : Set (RealSpace n)) : Prop :=
  Basic P → ∀ v ∈ vertices P, BasicAt P v

/-- [source] CLS2011 [locator] Exercise 2.2.5(b), p.73.
[relation] the actual standard simplex is basic in every finite rank.
[status] statement; unproved [scope] includes the point in rank zero. -/
def exercise_2_2_5b_Statement (d : ℕ) : Prop := Basic (standardSimplex d)

/-- [source] CLS2011 [locator] Exercise 2.2.5(c), p.73; Definition 2.2.10, p.68.
[relation] normality of a basic simplex with the necessary lattice-context qualification.
[status] statement; unproved [scope] the unqualified literal implication is preserved separately as basicNormalSourceLiteralStatement. -/
def exercise_2_2_5c_Statement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → Basic P → Normal P

/-- [source] CLS2011 [locator] Equation (2.2.3), pp.68--69; Exercise 2.2.6, p.74.
[relation] the concrete consecutive-height lattice decomposition property.
[status] definition [scope] this predicate records the equation itself and contains no asserted normality conclusion. -/
def ConsecutiveSliceDecomposition (P : Set (RealSpace n)) (k₀ : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k →
    minkowskiSum (LatticePoints (dilate (k : ℝ) P)) (LatticePoints P) =
      LatticePoints (dilate ((k + 1 : ℕ) : ℝ) P)

/-- [source] CLS2011 [locator] Exercise 2.2.6(a), p.74.
[relation] consecutive decomposition yields the stated equality for every second summand height.
[status] statement; unproved [scope] all nonnegative heights, including ell = 0. -/
def exercise_2_2_6a_Statement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → FullDimensional P → ConsecutiveSliceDecomposition P (n - 1) →
    ∀ k l : ℕ, n - 1 ≤ k →
      minkowskiSum (LatticePoints (dilate (k : ℝ) P)) (LatticePoints (dilate (l : ℝ) P)) =
        LatticePoints (dilate ((k + l : ℕ) : ℝ) P)

/-- [source] CLS2011 [locator] Exercise 2.2.6(b), p.74.
[relation] the equation hypothesis implies normality of every indicated dilation.
[status] statement; unproved [scope] the normality conclusion is not assumed as a parameter. -/
def exercise_2_2_6b_Statement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → FullDimensional P → ConsecutiveSliceDecomposition P (n - 1) →
    ∀ k : ℕ, n - 1 ≤ k → Normal (dilate (k : ℝ) P)

/-- [source] CLS2011 [locator] Theorem 2.2.12 proof, p.69; Exercise 2.2.7, p.74.
[relation] the actual ambient interior contains no lattice point.
[status] definition [scope] all uses in the simplex-cover argument are full-dimensional. -/
def NoInteriorLatticePoints (P : Set (RealSpace n)) : Prop :=
  ∀ m : Lattice n, realize m ∉ interior P

/-- [source] CLS2011 [locator] Theorem 2.2.12 proof, p.69, Carathéodory's theorem.
[relation] each point of a finite convex hull lies in a simplex spanned by dimension-plus-one affinely independent generators.
[status] statement; unproved [scope] nonempty hull avoids the empty-family dimension convention. -/
def caratheodorySimplexCoverStatement {r : ℕ} (A : Fin r → RealSpace n) : Prop :=
  (Set.range A).Nonempty → ∀ x ∈ convexHull ℝ (Set.range A),
    ∃ B : Fin (polytopeDimension (convexHull ℝ (Set.range A)) + 1) → RealSpace n,
      AffineIndependent ℝ B ∧ Set.range B ⊆ Set.range A ∧ x ∈ convexHull ℝ (Set.range B)

/-- [source] CLS2011 [locator] Theorem 2.2.12 proof, p.69, star subdivision at an interior point.
[relation] the actual simplex obtained by replacing one vertex by the given interior lattice point.
[status] definition [scope] vertices are the finite family A; the index selects the omitted vertex. -/
def simplexSubdivisionPiece (A : Fin (n + 1) → Lattice n) (v : Lattice n)
    (i : Fin (n + 1)) : Set (RealSpace n) :=
  convexHull ℝ (insert (realize v)
    ((Set.range (fun j => realize (A j))) \ {realize (A i)}))

/-- [source] CLS2011 [locator] Theorem 2.2.12 proof, p.69, subdivision and termination.
[relation] the subdivisions cover the original simplex, remain full-dimensional lattice simplices and have strictly fewer interior lattice points.
[status] statement; unproved [scope] positive dimension, actual affine independence and an actual interior lattice point are explicit; the source application has n at least two. -/
def simplexSubdivisionStatement (A : Fin (n + 1) → Lattice n) (v : Lattice n) : Prop :=
  0 < n → AffineIndependent ℝ (fun i => realize (A i)) →
    realize v ∈ interior (convexHull ℝ (Set.range (fun i => realize (A i)))) →
      convexHull ℝ (Set.range (fun i => realize (A i))) = (⋃ i, simplexSubdivisionPiece A v i) ∧
      ∀ i, LatticePolytope (simplexSubdivisionPiece A v i) ∧
        IsSimplex (simplexSubdivisionPiece A v i) ∧ FullDimensional (simplexSubdivisionPiece A v i) ∧
        (LatticePoints (interior (simplexSubdivisionPiece A v i))).ncard <
          (LatticePoints (interior (convexHull ℝ (Set.range (fun i => realize (A i)))))).ncard

/-- [source] CLS2011 [locator] Exercise 2.2.7(a), p.74, literal unrestricted dimension.
[relation] the printed finite-cover assertion without a positive-dimensional qualification.
[status] source_literal_boundary_failure; excluded from proof backlog [scope] in rank zero a point is its own interior and cannot be covered by zero-dimensional lattice simplices with no interior lattice points. -/
def exercise_2_2_7a_SourceLiteralStatement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → FullDimensional P →
    ∃ (r : ℕ) (Q : Fin r → Set (RealSpace n)),
      (∀ i, LatticePolytope (Q i) ∧ IsSimplex (Q i) ∧
        FullDimensional (Q i) ∧ NoInteriorLatticePoints (Q i)) ∧ P = ⋃ i, Q i

/-- [source] CLS2011 [locator] Exercise 2.2.7(a), p.74; Theorem 2.2.12 proof, p.69.
[relation] the finite empty-interior simplex cover in positive dimension.
[status] statement; unproved [scope] positive dimension is explicit and is satisfied in the source theorem, where n is at least two. -/
def exercise_2_2_7a_Statement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → FullDimensional P → 0 < n →
    ∃ (r : ℕ) (Q : Fin r → Set (RealSpace n)),
      (∀ i, LatticePolytope (Q i) ∧ IsSimplex (Q i) ∧
        FullDimensional (Q i) ∧ NoInteriorLatticePoints (Q i)) ∧ P = ⋃ i, Q i

/-- [source] CLS2011 [locator] Theorem 2.2.12 proof, p.69, first simplex case.
[relation] consecutive-slice decomposition for a full-dimensional simplex with no interior lattice points.
[status] statement; unproved [scope] source dimension at least two and actual simplex hypotheses are explicit. -/
def emptyInteriorSimplexDecompositionStatement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → FullDimensional P → IsSimplex P →
    NoInteriorLatticePoints P → 2 ≤ n → ConsecutiveSliceDecomposition P (n - 1)

/-- [source] CLS2011 [locator] Exercise 2.2.7(b), p.74.
[relation] the simplex-cover argument gives the same equation for the original full-dimensional lattice polytope.
[status] statement; unproved [scope] n at least two is the dimension regime of the theorem being completed. -/
def exercise_2_2_7b_Statement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → FullDimensional P → 2 ≤ n → ConsecutiveSliceDecomposition P (n - 1)

/-- [source] CLS2011 [locator] Exercise 2.2.8, p.74.
[relation] the complete degree-one semigroup criterion from Lemma 2.2.14.
[status] statement; unproved [scope] alias of the actual object-level equivalence, not an independent assumption. -/
def exercise_2_2_8_Statement (P : Set (RealSpace n)) : Prop := lemma_2_2_14_Statement P

/-- [source] CLS2011 first printing [locator] Exercise 2.2.9(a), p.74.
[relation] literal claimed union of the original semigroup and its Hilbert-generator translates.
[status] source_literal_known_false_and_author_withdrawn; excluded from proof backlog [scope] A={3} in Z has Hilbert basis {1}, but the union misses 2. -/
def exercise_2_2_9a_SourceLiteralStatement {r : ℕ} (A : Fin r → Lattice n) : Prop :=
  StronglyConvex (coneOf A) →
    (Toric.latticePoints (coneOf A) : Set (Lattice n)) =
      (generatedSemigroup A : Set (Lattice n)) ∪
        { x | ∃ h ∈ Chapter01.Cones.hilbertBasis (Toric.latticePoints (coneOf A)),
          ∃ a ∈ generatedSemigroup A, h + a = x }

/-- [source] CLS2011 [locator] Exercise 2.2.9(a), p.74, explicit counterexample to the first printing.
[relation] exact concrete counterexample showing the omitted residue class.
[status] statement; unproved [scope] an independently checked arithmetic certificate, not a replacement of the author's correction. -/
def exercise_2_2_9a_CounterexampleStatement : Prop :=
  let A : Fin 1 → Lattice 1 := fun _ _ => 3
  let two : Lattice 1 := fun _ => 2
  StronglyConvex (coneOf A) ∧
    Chapter01.Cones.hilbertBasis (Toric.latticePoints (coneOf A)) = {fun _ => 1} ∧
    two ∈ Toric.latticePoints (coneOf A) ∧
    two ∉ ((generatedSemigroup A : Set (Lattice 1)) ∪
      { x | ∃ h ∈ Chapter01.Cones.hilbertBasis (Toric.latticePoints (coneOf A)),
        ∃ a ∈ generatedSemigroup A, h + a = x })

/-- [source] CLS2011 [locator] Gordan's Lemma proof, pp.30--31; Exercise 2.2.9(a), p.74.
[relation] actual lattice points in the half-open bounded coefficient parallelepiped.
[status] definition [scope] this finite remainder set is generally larger than the Hilbert basis. -/
def fundamentalLatticeRemainders {r : ℕ} (A : Fin r → Lattice n) : Set (Lattice n) :=
  { m | ∃ c : Fin r → ℝ, (∀ i, 0 ≤ c i ∧ c i < 1) ∧
    ∑ i, c i • realize (A i) = realize m }

/-- [source] CLS2011 [locator] Gordan's Lemma proof, pp.30--31; auxiliary repair of the invalid mechanism in Exercise 2.2.9(a), p.74.
[relation] the correct finite-remainder translate decomposition with the actual bounded coefficient remainder set.
[status] statement; unproved [scope] this is explicitly an auxiliary corrected formula, not the author's replacement exercise and not the false Hilbert-basis formula. -/
def finiteRemainderDecompositionStatement {r : ℕ} (A : Fin r → Lattice n) : Prop :=
  (fundamentalLatticeRemainders A).Finite ∧
    (Toric.latticePoints (coneOf A) : Set (Lattice n)) =
      { x | ∃ h ∈ fundamentalLatticeRemainders A, ∃ a ∈ generatedSemigroup A, h + a = x }

/-- [source] CLS2011 first printing; author errata at dacox.people.amherst.edu/toric/typos.pdf
[locator] Exercise 2.2.9(b), p.74; entire exercise replaced in author errata, PDF p.5.
[relation] literal first-printing union assertion for the homogenized polytope semigroup.
[status] source_literal_withdrawn; excluded from proof backlog [scope] author withdrawal is recorded without inferring that this special case is false merely from the failure of part (a). -/
def exercise_2_2_9b_SourceLiteralStatement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → FullDimensional P → 2 ≤ n →
    (coneLatticePoints P : Set (Lattice (n + 1))) =
      (degreeOneSemigroup P : Set (Lattice (n + 1))) ∪
        { x | ∃ h ∈ polytopeHilbertBasis P, ∃ a ∈ degreeOneSemigroup P, h + a = x }

/-- [source] CLS2011 first printing; author errata at dacox.people.amherst.edu/toric/typos.pdf
[locator] Exercise 2.2.9(c), p.74; entire exercise replaced in author errata, PDF p.5.
[relation] literal first-printing consecutive-decomposition bound by maximum Hilbert height.
[status] source_literal_withdrawn; excluded from proof backlog [scope] this is distinct from the valid dimension-minus-one bound. -/
def exercise_2_2_9c_SourceLiteralStatement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → FullDimensional P → 2 ≤ n →
    ConsecutiveSliceDecomposition P (maxHilbertHeight P)

/-- [source] CLS2011 author errata at dacox.people.amherst.edu/toric/typos.pdf
[locator] replacement Exercise 2.2.9, original p.74; errata PDF p.5, height definition.
[relation] actual coefficient sums of all nonnegative representations using an independent full-rank subfamily.
[status] definition [scope] nonnegative coefficients express the cone-decomposition convention; ambient rank determines the number of independent vectors. -/
def generatorHeightValues {r : ℕ} (A : Fin r → Lattice n) (m : Lattice n) : Set ℝ :=
  { h | ∃ I : Fin n → Fin r, Function.Injective I ∧
      LinearIndependent ℝ (fun j => realize (A (I j))) ∧
      ∃ c : Fin n → ℝ, (∀ j, 0 ≤ c j) ∧
        (∑ j, c j • realize (A (I j))) = realize m ∧ (∑ j, c j) = h }

/-- [source] CLS2011 author errata at dacox.people.amherst.edu/toric/typos.pdf
[locator] replacement Exercise 2.2.9, original p.74; errata PDF p.5.
[relation] actual supremum of the explicitly defined coefficient-height set.
[status] definition [scope] finiteness, nonemptiness and attainment are separate well-definedness obligations. -/
def generatorHeight {r : ℕ} (A : Fin r → Lattice n) (m : Lattice n) : ℝ :=
  sSup (generatorHeightValues A m)

/-- [source] CLS2011 author errata at dacox.people.amherst.edu/toric/typos.pdf
[locator] replacement Exercise 2.2.9, original p.74; errata PDF p.5, maximum in the height definition.
[relation] the actual height supremum is a finite attained maximum under the source cone hypotheses.
[status] statement; unproved [scope] a full-dimensional strongly convex cone generated by nonzero primitive lattice vectors. -/
def generatorHeightWellDefinedStatement {r : ℕ} (A : Fin r → Lattice n) (m : Lattice n) : Prop :=
  StronglyConvex (coneOf A) → ConeFaceStatements.coneDimension (coneOf A) = n →
    (∀ i, ConeFaceStatements.PrimitiveLatticeVector (A i)) → m ∈ Toric.latticePoints (coneOf A) →
      (generatorHeightValues A m).Finite ∧
        generatorHeight A m ∈ generatorHeightValues A m ∧
        ∀ h ∈ generatorHeightValues A m, h ≤ generatorHeight A m

/-- [source] CLS2011 author errata at dacox.people.amherst.edu/toric/typos.pdf; reference [187].
[locator] replacement Exercise 2.2.9 preamble, original p.74; errata PDF p.5.
[relation] the stated general Hilbert-basis height bound for the explicitly defined height.
[status] statement; unproved [scope] full-dimensional strongly convex cone, primitive nonzero generators and dimension at least three. -/
def generalHilbertHeightBoundStatement {r : ℕ} (A : Fin r → Lattice n) : Prop :=
  StronglyConvex (coneOf A) → ConeFaceStatements.coneDimension (coneOf A) = n →
    (∀ i, ConeFaceStatements.PrimitiveLatticeVector (A i)) → 3 ≤ n →
      ∀ m ∈ Chapter01.Cones.hilbertBasis (Toric.latticePoints (coneOf A)),
        generatorHeight A m < (n : ℝ) - 1

/-- [source] CLS2011 author errata at dacox.people.amherst.edu/toric/typos.pdf
[locator] replacement Exercise 2.2.9(a), original p.74; errata PDF p.5.
[relation] for an actual height-one lattice-point configuration, the general height is precisely the last coordinate.
[status] statement; unproved [scope] the enumeration covers every lattice point and the polytope is full dimensional. -/
def exercise_2_2_9a_CorrectedStatement (P : Set (RealSpace n)) {r : ℕ}
    (A : Fin r → Lattice n) : Prop :=
  LatticePolytope P → FullDimensional P → IsLatticePointConfiguration P A →
    ∀ m ∈ coneLatticePoints P,
      generatorHeight (fun i => heightLift (A i) 1) m = (m (Fin.last n) : ℝ)

/-- [source] CLS2011 author errata at dacox.people.amherst.edu/toric/typos.pdf
[locator] replacement Exercise 2.2.9(b), original p.74; corrected Lemma 2.2.16, errata PDF p.5.
[relation] the valid integer height bound that the replacement exercise derives from the general cone result.
[status] statement; unproved [scope] aliases only the retained part of the lemma, never the withdrawn dilation-normality assertion. -/
def exercise_2_2_9b_CorrectedStatement (P : Set (RealSpace n)) : Prop := lemma_2_2_16a_Statement P

/-- [source] CLS2011 [locator] Exercise 2.2.10(a), p.74.
[relation] the exact ten-point lattice set requested for the exceptional very-ample polytope.
[status] statement; unproved [scope] fixes the actual source configuration, not merely its size. -/
def exercise_2_2_10a_Statement : Prop :=
  LatticePoints projectivePlanePolytope = Set.range projectivePlaneConfiguration

/-- [source] CLS2011 [locator] Exercise 2.2.10(b), p.74.
[relation] all ten explicit identities, membership of every shifted hole and very ampleness.
[status] statement; unproved [scope] supplies every vertex case omitted after the displayed first identity. -/
def exercise_2_2_10b_Statement : Prop :=
  example_2_2_20_VertexDecompositionsStatement ∧
    (∀ i : Fin 10, projectivePlaneHole - (2 : ℕ) • projectivePlaneConfiguration i ∈
      vertexSemigroup projectivePlanePolytope (projectivePlaneConfiguration i)) ∧
    VeryAmple projectivePlanePolytope

/-- [source] CLS2011 [locator] Exercise 2.2.11, p.74.
[relation] every proper face of a simplicial polytope is a simplex.
[status] statement; unproved [scope] the empty face is the -1-simplex in the explicitly documented face convention. -/
def exercise_2_2_11_Statement (P Q : Set (RealSpace n)) : Prop :=
  Simplicial P → IsProperFace Q P → IsSimplex Q

/-- [source] CLS2011 [locator] Exercise 2.2.12, p.74, eventual very ampleness.
[relation] all sufficiently large integral dilations of the actual lattice polytope are very ample.
[status] statement; unproved [scope] all lattice polytopes, including lower-dimensional ones; a strictly positive threshold is an existential conclusion. -/
def exercise_2_2_12_Statement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P →
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k : ℕ, k₀ ≤ k → VeryAmple (dilate (k : ℝ) P)

/-- [source] CLS2011 [locator] Exercise 2.2.12, p.74, tangent-cone scaling hint.
[relation] literal all-natural-number scaling identity from the printed hint.
[status] source_literal_known_false; excluded from proof backlog [scope] at k = 0 a positive-dimensional polytope becomes a point with zero tangent cone. -/
def tangentConeScalingSourceLiteralStatement (P : Set (RealSpace n)) (m : Lattice n) : Prop :=
  LatticePolytope P → IsVertex P (realize m) →
    ∀ k : ℕ, tangentCone (dilate (k : ℝ) P) (realize (k • m)) = tangentCone P (realize m)

/-- [source] CLS2011 [locator] Exercise 2.2.12, p.74, corrected scaling hint.
[relation] the actual tangent cone is invariant under a positive integral dilation about the corresponding vertex.
[status] statement; unproved [scope] the necessary positive-scalar restriction is explicit. -/
def tangentConeScalingStatement (P : Set (RealSpace n)) (m : Lattice n) : Prop :=
  LatticePolytope P → IsVertex P (realize m) →
    ∀ k : ℕ, 0 < k →
      tangentCone (dilate (k : ℝ) P) (realize (k • m)) = tangentCone P (realize m)

/-- [source] CLS2011 [locator] Exercise 2.2.12, p.74, Hilbert-basis containment hint.
[relation] all tangent-cone Hilbert generators eventually occur among actual translated lattice points of kP.
[status] statement; unproved [scope] the threshold is existential and strictly positive; no abstract generating set replaces the Hilbert basis. -/
def eventualTangentHilbertContainmentStatement (P : Set (RealSpace n)) (m : Lattice n) : Prop :=
  LatticePolytope P → IsVertex P (realize m) →
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      Chapter01.Cones.hilbertBasis (Toric.latticePoints (tangentCone P (realize m))) ⊆
        ((fun m' : Lattice n => m' - k • m) '' LatticePoints (dilate (k : ℝ) P))

/-- [source] CLS2011 [locator] Exercise 2.2.13(a), p.74.
[relation] actual inward facet normals labeled to satisfy the printed weighted relation.
[status] definition [scope] u0 is the sloping normal; u1,u2,u3 are the positive coordinate vectors. -/
def weightedFacetNormals (a : ℕ) : Fin 4 → Lattice 3 :=
  ![-basisVector 0 - basisVector 1 - a • basisVector 2,
    basisVector 0, basisVector 1, basisVector 2]

/-- [source] CLS2011 [locator] Exercise 2.2.13(a), p.74.
[relation] actual source-offset vector for the weighted simplex.
[status] definition [scope] only the sloping inequality has nonzero offset. -/
def weightedFacetOffsets (a : ℕ) : Fin 4 → ℤ := ![(a : ℤ), 0, 0, 0]

/-- [source] CLS2011 [locator] Exercise 2.2.13(a), p.74.
[relation] exact facet presentation, primitive normals, exhaustive facets and weighted normal relation.
[status] statement; unproved [scope] the source positive-integer hypothesis on a is explicit. -/
def exercise_2_2_13a_Statement (a : ℕ) : Prop :=
  1 ≤ a →
    weightedSimplex a = { x | ∀ i : Fin 4,
      -(weightedFacetOffsets a i : ℝ) ≤ realPairing (realize (weightedFacetNormals a i)) x } ∧
    (∀ i : Fin 4, ConeFaceStatements.PrimitiveLatticeVector (weightedFacetNormals a i) ∧
      FacetNormalData (weightedSimplex a)
        (weightedSimplex a ∩ affineHyperplane (realize (weightedFacetNormals a i))
          (-(weightedFacetOffsets a i : ℝ)))
        (realize (weightedFacetNormals a i)) (weightedFacetOffsets a i : ℝ)) ∧
    Set.range (fun i : Fin 4 => weightedSimplex a ∩
      affineHyperplane (realize (weightedFacetNormals a i)) (-(weightedFacetOffsets a i : ℝ))) =
      { F | IsFacet F (weightedSimplex a) } ∧
    weightedFacetNormals a 0 + weightedFacetNormals a 1 + weightedFacetNormals a 2 +
      a • weightedFacetNormals a 3 = 0

/-- [source] CLS2011 [locator] Exercise 2.2.13(b), p.74.
[relation] the actual weighted simplex is normal and satisfies the suggested consecutive-slice equality at every height.
[status] statement; unproved [scope] both the requested result and the exact hint equation are retained. -/
def exercise_2_2_13b_Statement (a : ℕ) : Prop :=
  1 ≤ a → Normal (weightedSimplex a) ∧
    ∀ k : ℕ, minkowskiSum (LatticePoints (weightedSimplex a))
      (LatticePoints (dilate (k : ℝ) (weightedSimplex a))) =
      LatticePoints (dilate ((k + 1 : ℕ) : ℝ) (weightedSimplex a))

/-- [source] CLS2011 [locator] Exercise 2.2.13 and its final sentence, p.74.
[relation] the complete integral coordinate inequalities needed for the actual weighted-projective embedding.
[status] statement; unproved [scope] gives every lattice point, not merely the four vertices. -/
def weightedSimplexLatticePointsStatement (a : ℕ) : Prop :=
  1 ≤ a → ∀ m : Lattice 3,
    m ∈ LatticePoints (weightedSimplex a) ↔
      (0 ≤ m 0 ∧ 0 ≤ m 1 ∧ m 2 = 0 ∧ m 0 + m 1 ≤ (a : ℤ)) ∨ m = basisVector 2

/-- [source] CLS2011 [locator] Exercise 2.2.13, p.74, final weighted-projective-space identification.
[relation] actual weight vector (1,1,1,a).
[status] definition [scope] positive a is imposed by all geometric assertions. -/
def weights111a (a : ℕ) : Fin 4 → ℕ := ![1,1,1,a]

/-- [source] CLS2011 [locator] Exercise 2.2.13, p.74, weighted homogeneous coordinates.
[relation] actual monomial exponents (a-i-j-a*k,i,j,k) attached to a lattice vector (i,j,k).
[status] definition [scope] nonnegativity and absence of toNat truncation for lattice points of P are explicit separate targets. -/
def weightedSimplexExponents (a : ℕ) (m : Lattice 3) : Fin 4 → ℕ :=
  ![((a : ℤ) - m 0 - m 1 - (a : ℤ) * m 2).toNat,
    (m 0).toNat, (m 1).toNat, (m 2).toNat]

/-- [source] CLS2011 [locator] Exercise 2.2.13, p.74, well-defined weighted monomial construction.
[relation] all displayed integer exponents are nonnegative and the weighted degree is exactly a.
[status] statement; unproved [scope] explicitly rules out silently truncating negative integer exponents. -/
def weightedSimplexExponentsWellDefinedStatement (a : ℕ) : Prop :=
  1 ≤ a → ∀ m ∈ LatticePoints (weightedSimplex a),
    (∀ j : Fin 4,
      (weightedSimplexExponents a m j : ℤ) =
        (![(a : ℤ) - m 0 - m 1 - (a : ℤ) * m 2, m 0, m 1, m 2] j)) ∧
    (∑ j : Fin 4, weights111a a j * weightedSimplexExponents a m j) = a

/-- [source] CLS2011 [locator] Exercise 2.2.13, p.74, concrete weighted-projective realization.
[relation] actual monomial coordinate vector indexed by the complete lattice-point configuration.
[status] definition [scope] uses only the specified coordinates, integral exponents and finite products. -/
def weightedSimplexCoordinates {s : ℕ} (a : ℕ) (A : Fin s → Lattice 3)
    (x : Fin 4 → ℂ) : Fin s → ℂ :=
  fun i => ∏ j : Fin 4, x j ^ weightedSimplexExponents a (A i) j

/-- [source] CLS2011 [locator] Exercise 2.2.13, p.74, weighted quotient-map well-definedness.
[relation] actual nonzero vectors stay nonzero and weighted scaling multiplies every target coordinate by one common scalar.
[status] statement; unproved [scope] the same explicit monomial vector will be used by the isomorphism statement. -/
def weightedSimplexCoordinatesWellDefinedStatement {s : ℕ}
    (a : ℕ) (A : Fin s → Lattice 3) : Prop :=
  1 ≤ a → IsLatticePointConfiguration (weightedSimplex a) A →
    (∀ x : Fin 4 → ℂ, x ≠ 0 → weightedSimplexCoordinates a A x ≠ 0) ∧
    ∀ (t : ℂˣ) (x : Fin 4 → ℂ),
      weightedSimplexCoordinates a A (fun j => (t : ℂ) ^ weights111a a j * x j) =
        fun i => (t : ℂ) ^ a * weightedSimplexCoordinates a A x i

/-- [source] CLS2011 [locator] Exercise 2.2.13, p.74, final sentence.
[relation] the actual projective monomial closure is isomorphic to the actual weighted quotient P(1,1,1,a), with the specified monomial map.
[status] statement; unproved [scope] the geometric isomorphism uses regularity in both directions from WeightedProjectiveIso and is tied to the same coordinate formula on every representative. -/
def weightedSimplexProjectiveIdentificationStatement {s : ℕ}
    (a : ℕ) (A : Fin s → Lattice 3) : Prop :=
  1 ≤ a → IsLatticePointConfiguration (weightedSimplex a) A →
    ∃ e : WeightedProjectiveIso (weights111a a) (projectiveMonomialClosure A),
      ∀ (x : Fin 4 → ℂ) (hx : x ≠ 0),
        ∃ hy : weightedSimplexCoordinates a A x ≠ 0,
          (e.toEquiv (weightedProjectiveMk (weights111a a) x hx)).val =
            projectiveMk (weightedSimplexCoordinates a A x) hy

/-- [source] CLS2011 [locator] §2.2, p.67, construction of X_(P intersect M).
[relation] enumerating the same actual lattice-point set gives the same geometric model after the specified coordinate permutation.
[status] statement; unproved [scope] one finite-index equivalence simultaneously matches lattice points, the projective subsets and the regular isomorphism. -/
def latticePointProjectiveEnumerationStatement {s t : ℕ}
    (P : Set (RealSpace n)) (A : Fin s → Lattice n) (B : Fin t → Lattice n) : Prop :=
  IsLatticePointConfiguration P A → IsLatticePointConfiguration P B →
    ∃ e : Fin s ≃ Fin t,
      (∀ i, B (e i) = A i) ∧
        reindexProjectivePoint e '' projectiveMonomialClosure A = projectiveMonomialClosure B ∧
        ∃ φ : ProjectiveIso (projectiveMonomialClosure A) (projectiveMonomialClosure B),
          ∀ p, (φ.toEquiv p).val = reindexProjectivePoint e p.val

/-- [source] CLS2011 [locator] Example 2.2.20, p.72, triangulation of the real projective plane; reference [52].
[relation] actual geometric realization of the ten triangular facets in the standard five-simplex.
[status] definition [scope] barycentric coordinates have nonnegative entries, sum one and support contained in one of the ten specified triples. -/
def projectivePlaneTriangulationSpace : Set (RealSpace 6) :=
  { x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
      ∃ j : Fin 10, ∀ i : Fin 6, projectivePlaneConfiguration j i = 0 → x i = 0 }

/-- [source] CLS2011 [locator] Example 2.2.20, p.72, triangulation interpretation; reference [52].
[relation] the concrete triangular realization is homeomorphic to the actual real projective plane.
[status] statement; unproved [scope] uses Mathlib Projectivization with its quotient topology; this bibliographic topological identification is separate from all toric semigroup conclusions. -/
def projectivePlaneTriangulationStatement : Prop :=
  Nonempty (projectivePlaneTriangulationSpace ≃ₜ Projectivization ℝ (RealSpace 3))

end Toric.CLS.Chapter02.PolytopesExercises
