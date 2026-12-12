module

public import Toric.FullBook.ToricPositivity
public import Toric.FullBook.Polyhedra

/-! # CLS 7.2.1--7.2.3: divisor polyhedra with convex fan support -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.PolytopeSupportStatements Toric.FanSchemeStatements
open Toric.ToricCartierStatements
open Toric.ToricBoundaryStatements
open scoped Pointwise

namespace Toric.FullBook.ToricRelativeConvexity

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)
variable (a : DivisorCoefficients R)

/-- [source] CLS2011 [locator] Lemma 7.2.1(a), dual of the actual fan support.
[relation] all real vectors pairing nonnegatively with every point of the support.
[status] construction [scope] the fan support is not silently replaced by all of N_R. -/
def supportDual : Set (RealSpace n) :=
  {m | ∀ u ∈ fanSupport fan, 0 ≤ realPairing m u}

/-- [source] CLS2011 [locator] Lemma 7.2.1(a)--(c).
[relation] recession cone, nonempty finite vertex set and Minkowski decomposition of the specified divisor polyhedron.
[status] statement; unproved [scope] convex full-dimensional support and a nonempty polyhedron are explicit. -/
def recessionVerticesStatement : Prop := ToricPositivity.ConvexFullSupport fan →
  (coefficientPolyhedron R a).Nonempty →
  Polyhedra.recessionDirections (coefficientPolyhedron R a) = supportDual (fan := fan) ∧
  (Toric.CLS.Chapter02.Polytopes.vertices (coefficientPolyhedron R a)).Nonempty ∧
  (Toric.CLS.Chapter02.Polytopes.vertices (coefficientPolyhedron R a)).Finite ∧
  coefficientPolyhedron R a =
    convexHull ℝ (Toric.CLS.Chapter02.Polytopes.vertices (coefficientPolyhedron R a)) + supportDual (fan := fan)

variable (data : LocalCartierData fan R a)
variable (hX : HasColimit (chartDiagram ℂ fan))
variable [IsIntegral (gluedFanScheme ℂ fan hX)]
variable [IsOpenImmersion (fanTorusInclusion ℂ fan hX)]
variable (ho : chartOpenImmersionStatement ℂ fan hX) (hc : chartCoverStatement ℂ fan hX)
variable (hu : localEquationsUnitOnOverlapStatement ℂ fan hX R a data ho)

/-- [source] CLS2011 [locator] Theorem 7.2.2, all seven clauses and the lattice conclusion.
[relation] actual basepoint freeness is equivalent to each local-part, minimum, convexity and recession-polyhedron criterion.
[status] statement; unproved [scope] the Minkowski sum retains the nonzero recession cone; no completeness assumption is added. -/
def convexityStatement : Prop := ToricPositivity.ConvexFullSupport fan →
  (ToricPositivity.BasepointFree data hX ho hc hu ↔ ToricPositivity.LocalPartsInPolyhedron data) ∧
  (ToricPositivity.BasepointFree data hX ho hc hu ↔ ToricPositivity.MinimumOfLocalParts data) ∧
  (ToricPositivity.BasepointFree data hX ho hc hu ↔
    ToricPositivity.SourceConvex (fanSupport fan) (chosenSupportFunction data)) ∧
  (ToricPositivity.BasepointFree data hX ho hc hu ↔
    coefficientPolyhedron R a = convexHull ℝ (ToricPositivity.maximalPartSet data) + supportDual (fan := fan)) ∧
  (ToricPositivity.BasepointFree data hX ho hc hu ↔
    Toric.CLS.Chapter02.Polytopes.vertices (coefficientPolyhedron R a) = ToricPositivity.maximalPartSet data) ∧
  (ToricPositivity.BasepointFree data hX ho hc hu ↔ ToricPositivity.MinimumOnPolyhedron data) ∧
  (ToricPositivity.BasepointFree data hX ho hc hu → Polyhedra.LatticePolyhedron (coefficientPolyhedron R a))

/-- [source] CLS2011 [locator] Proposition 7.2.3(a),(b).
[relation] strict convexity gives a full-dimensional lattice polyhedron and exactly the original normal fan.
[status] statement; unproved [scope] this is a conclusion about the independently defined polyhedron and its full face-closed normal fan. -/
def strictConvexityStatement : Prop := ToricPositivity.ConvexFullSupport fan →
  ToricPositivity.StrictlyConvexSupport data →
  Polyhedra.LatticePolyhedron (coefficientPolyhedron R a) ∧
  Toric.CLS.Chapter02.Polytopes.FullDimensional (coefficientPolyhedron R a) ∧
  (fan.cones : Set (Cone n)) = Polyhedra.normalFan (coefficientPolyhedron R a)

end Toric.FullBook.ToricRelativeConvexity
