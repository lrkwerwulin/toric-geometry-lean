module

public import Toric.FullBook.PolytopeDivisors
public import Toric.FullBook.SheafFoundations

/-!
# CLS 6.1: convex support functions and global generation

The book calls an upper-concave function convex. The inequality below follows
that convention explicitly. Every local linear part comes from the existing
Cartier ray equations, and the geometric criterion uses the actual divisor
sheaf and its stalks. Ample and very ample criteria are not defined by these
combinatorial conclusions.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.PolytopeSupportStatements
open Toric.FanSchemeStatements Toric.ToricBoundaryStatements
open Toric.ToricCartierStatements Toric.ConeFaceStatements

namespace Toric.FullBook.ToricPositivity

variable {n : ℕ}

/-- [source] CLS2011 [locator] Definition 6.1.4.
[relation] literal Jensen inequality with the book's upper-concave sign convention.
[status] definition [scope] convexity of the domain is included; subtype membership is explicit. -/
def SourceConvex (S : Set (RealSpace n)) (f : S → ℝ) : Prop :=
  Convex ℝ S ∧ ∀ (u v : S) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
    ∀ huv : a • u.val + b • v.val ∈ S,
      a * f u + b * f v ≤ f ⟨a • u.val + b • v.val, huv⟩

/-- [source] CLS2011 [locator] convex support of full dimension, before Lemma 6.1.5.
[relation] convexity and full real span of the actual union of cones.
[status] definition [scope] full dimension does not mean completeness. -/
def ConvexFullSupport (fan : FiniteRationalFan n) : Prop :=
  Convex ℝ (fanSupport fan) ∧
    Module.finrank ℝ (Submodule.span ℝ (fanSupport fan)) = n

/-- [source] CLS2011 [locator] hypothesis of Proposition 6.1.1.
[relation] every maximal cone has ambient dimension.
[status] definition [scope] the fan need not be complete or convex. -/
def FullDimensionalMaximalCones (fan : FiniteRationalFan n) : Prop :=
  ∀ C : ConeIndex fan, IsMaximalCone fan C.val → coneDimension C.val = n

/-- [source] CLS2011 [locator] equation (6.1.3).
[relation] full-dimensional convex support implies purity of the maximal cones.
[status] statement; unproved [scope] actual cone dimensions, not an assumed list of top-dimensional charts. -/
def maximalConesFullDimensionStatement (fan : FiniteRationalFan n) : Prop :=
  ConvexFullSupport fan → FullDimensionalMaximalCones fan

variable {fan : FiniteRationalFan n} {R : RayEnumeration fan}
variable {a : DivisorCoefficients R} (data : LocalCartierData fan R a)

/-- [source] CLS2011 [locator] Proposition 6.1.1(b), Theorem 6.1.7(b).
[relation] each maximal local Cartier exponent lies in the actual ray-inequality polyhedron.
[status] definition [scope] only maximal cones are tested. -/
def LocalPartsInPolyhedron : Prop :=
  ∀ C : ConeIndex fan, IsMaximalCone fan C.val →
    realize (data.linearPart C) ∈ coefficientPolyhedron R a

/-- [source] CLS2011 [locator] Lemma 6.1.5(b).
[relation] every maximal local linear form bounds the fixed support function from above.
[status] definition [scope] source sign convention retained. -/
def LocalUpperBounds : Prop :=
  ∀ C : ConeIndex fan, IsMaximalCone fan C.val → ∀ x : fanSupport fan,
    chosenSupportFunction data x ≤ realPairing (realize (data.linearPart C)) x.val

/-- [source] CLS2011 [locator] Lemma 6.1.5(c), Theorem 6.1.7(c).
[relation] the minimum over maximal local linear forms is attained and equals the specified support function.
[status] definition [scope] written as lower bounds plus a realizing cone, avoiding a default value for an empty minimum. -/
def MinimumOfLocalParts : Prop :=
  LocalUpperBounds data ∧ ∀ x : fanSupport fan,
    ∃ C : ConeIndex fan, IsMaximalCone fan C.val ∧
      chosenSupportFunction data x = realPairing (realize (data.linearPart C)) x.val

/-- [source] CLS2011 [locator] wall preceding Lemma 6.1.5.
[relation] two distinct maximal cones meeting along a codimension-one face.
[status] definition [scope] facehood follows from the actual fan incidence axioms. -/
def AdjacentMaximalCones (C D : ConeIndex fan) : Prop :=
  C ≠ D ∧ IsMaximalCone fan C.val ∧ IsMaximalCone fan D.val ∧
    coneDimension (C.val ⊓ D.val) + 1 = n

/-- [source] CLS2011 [locator] Lemma 6.1.5(d).
[relation] at each oriented wall there is a point of the other cone satisfying the weak comparison.
[status] definition [scope] the point is outside the first cone, exactly as in the source. -/
def WallUpperBounds : Prop :=
  ∀ C D : ConeIndex fan, AdjacentMaximalCones C D →
    ∃ x : fanSupport fan, x.val ∈ D.val ∧ x.val ∉ C.val ∧
      chosenSupportFunction data x ≤ realPairing (realize (data.linearPart C)) x.val

/-- [source] CLS2011 [locator] Lemma 6.1.5(a)--(d).
[relation] all four convex-support characterizations for the specified local Cartier data.
[status] statement; unproved [scope] full-dimensional convex support is an explicit hypothesis. -/
def convexityCriteriaStatement : Prop :=
  ConvexFullSupport fan →
    (SourceConvex (fanSupport fan) (chosenSupportFunction data) ↔ LocalUpperBounds data) ∧
    (SourceConvex (fanSupport fan) (chosenSupportFunction data) ↔ MinimumOfLocalParts data) ∧
    (SourceConvex (fanSupport fan) (chosenSupportFunction data) ↔ WallUpperBounds data)

/-- [source] CLS2011 [locator] Lemma 6.1.6.
[relation] the ray polyhedron equals the set of ambient forms lying above the support function everywhere.
[status] statement; unproved [scope] arbitrary finite rational fans, without completeness or convex support assumptions. -/
def supportPolyhedronStatement : Prop :=
  coefficientPolyhedron R a = {m : RealSpace n | ∀ x : fanSupport fan,
    chosenSupportFunction data x ≤ realPairing m x.val}

/-- [source] CLS2011 [locator] Definition 6.1.12.
[relation] convex support with precisely the specified maximal cones as equality regions.
[status] definition [scope] equality, rather than inequality alone, fixes the linearity regions. -/
def StrictlyConvexSupport : Prop :=
  SourceConvex (fanSupport fan) (chosenSupportFunction data) ∧
    ∀ C : ConeIndex fan, IsMaximalCone fan C.val → ∀ x : fanSupport fan,
      (chosenSupportFunction data x = realPairing (realize (data.linearPart C)) x.val ↔
        x.val ∈ C.val)

/-- [source] CLS2011 [locator] Lemma 6.1.13(b).
[relation] strict upper bounds away from each maximal cone.
[status] definition [scope] no strict inequality is imposed on that cone. -/
def StrictLocalUpperBounds : Prop :=
  ∀ C : ConeIndex fan, IsMaximalCone fan C.val → ∀ x : fanSupport fan,
    x.val ∉ C.val →
      chosenSupportFunction data x < realPairing (realize (data.linearPart C)) x.val

/-- [source] CLS2011 [locator] Lemma 6.1.13(c).
[relation] strict comparison at one point across each oriented wall.
[status] definition [scope] actual adjacent cones and support points. -/
def StrictWallUpperBounds : Prop :=
  ∀ C D : ConeIndex fan, AdjacentMaximalCones C D →
    ∃ x : fanSupport fan, x.val ∈ D.val ∧ x.val ∉ C.val ∧
      chosenSupportFunction data x < realPairing (realize (data.linearPart C)) x.val

/-- [source] CLS2011 [locator] Lemma 6.1.13(d).
[relation] convexity and unequal local linear forms across every wall.
[status] definition [scope] lattice exponents, not merely their chosen real evaluations, are compared. -/
def DistinctAdjacentParts : Prop :=
  SourceConvex (fanSupport fan) (chosenSupportFunction data) ∧
    ∀ C D : ConeIndex fan, AdjacentMaximalCones C D → data.linearPart C ≠ data.linearPart D

/-- [source] CLS2011 [locator] Lemma 6.1.13(e).
[relation] convexity and pairwise distinct maximal local linear forms.
[status] definition [scope] all distinct maximal cones are compared, not only adjacent ones. -/
def DistinctMaximalParts : Prop :=
  SourceConvex (fanSupport fan) (chosenSupportFunction data) ∧
    ∀ C D : ConeIndex fan, IsMaximalCone fan C.val → IsMaximalCone fan D.val →
      C ≠ D → data.linearPart C ≠ data.linearPart D

/-- [source] CLS2011 [locator] Lemma 6.1.13(f).
[relation] strict integer ray inequalities off each maximal cone.
[status] definition [scope] the sign is minus the divisor coefficient. -/
def StrictRayInequalities : Prop :=
  ∀ C : ConeIndex fan, IsMaximalCone fan C.val → ∀ i : Fin R.count,
    realize (R.vector i) ∉ C.val → -a i < pairing (data.linearPart C) (R.vector i)

/-- [source] CLS2011 [locator] Lemma 6.1.13(g).
[relation] strict superadditivity when the two vectors belong to no common cone.
[status] definition [scope] sum membership is explicit; convex fan support supplies it in the criterion. -/
def StrictSuperadditivity : Prop :=
  ∀ u v : fanSupport fan,
    (¬ ∃ C : ConeIndex fan, u.val ∈ C.val ∧ v.val ∈ C.val) →
    ∀ huv : u.val + v.val ∈ fanSupport fan,
      chosenSupportFunction data u + chosenSupportFunction data v <
        chosenSupportFunction data ⟨u.val + v.val, huv⟩

/-- [source] CLS2011 [locator] Lemma 6.1.13(a)--(g).
[relation] all seven strict-convexity characterizations of the same support data.
[status] statement; unproved [scope] full-dimensional convex support is required, not assumed as a conclusion. -/
def strictConvexityCriteriaStatement : Prop :=
  ConvexFullSupport fan →
    (StrictlyConvexSupport data ↔ StrictLocalUpperBounds data) ∧
    (StrictlyConvexSupport data ↔ StrictWallUpperBounds data) ∧
    (StrictlyConvexSupport data ↔ DistinctAdjacentParts data) ∧
    (StrictlyConvexSupport data ↔ DistinctMaximalParts data) ∧
    (StrictlyConvexSupport data ↔ StrictRayInequalities data) ∧
    (StrictlyConvexSupport data ↔ StrictSuperadditivity data)

/-- [source] CLS2011 [locator] Theorem 6.1.7(e),(f).
[relation] the actual set of real maximal local Cartier exponents.
[status] construction [scope] repeated exponents give a single point of this set. -/
def maximalPartSet : Set (RealSpace n) :=
  {m | ∃ C : ConeIndex fan, IsMaximalCone fan C.val ∧ realize (data.linearPart C) = m}

/-- [source] CLS2011 [locator] Theorem 6.1.7(g).
[relation] the minimum over the whole divisor polyhedron is attained and equals the support function.
[status] definition [scope] explicit attainment excludes an empty polyhedron. -/
def MinimumOnPolyhedron : Prop :=
  ∀ x : fanSupport fan, ∃ m ∈ coefficientPolyhedron R a,
    chosenSupportFunction data x = realPairing m x.val ∧
      ∀ m' ∈ coefficientPolyhedron R a, chosenSupportFunction data x ≤ realPairing m' x.val

section Geometric

variable (h : HasColimit (chartDiagram ℂ fan))
variable [IsIntegral (gluedFanScheme ℂ fan h)]
variable [IsOpenImmersion (fanTorusInclusion ℂ fan h)]
variable (ho : chartOpenImmersionStatement ℂ fan h) (hc : chartCoverStatement ℂ fan h)
variable (hu : localEquationsUnitOnOverlapStatement ℂ fan h R a data ho)

/-- [source] CLS2011 [locator] Proposition 6.1.1(a), Definition 6.0.12.
[relation] global sections generate every stalk of the actual Cartier divisor sheaf.
[status] definition [scope] assembled from rational character equations and their overlap units; global generation is not part of the input. -/
def BasepointFree : Prop :=
  SheafFoundations.GeneratedByGlobals (gluedFanScheme ℂ fan h)
    (CartierSheafStatements.cartierSheaf (gluedFanScheme ℂ fan h)
      (toricCartierDivisor ℂ fan h R a data ho hc hu))

/-- [source] CLS2011 [locator] Proposition 6.1.1(a),(b).
[relation] actual global generation iff all maximal local exponents belong to the divisor polyhedron.
[status] statement; unproved [scope] only the source's full-dimensional maximal-cone assumption, without completeness. -/
def maximalConeBasepointFreeStatement : Prop :=
  FullDimensionalMaximalCones fan →
    (BasepointFree data h ho hc hu ↔ LocalPartsInPolyhedron data)

/-- [source] CLS2011 [locator] Theorem 6.1.7(a)--(d).
[relation] actual global generation, local polyhedron membership, the minimum formula, and source-convexity are equivalent.
[status] statement; unproved [scope] full-dimensional convex support, which is weaker than completeness. -/
def convexBasepointFreeStatement : Prop :=
  ConvexFullSupport fan →
    (BasepointFree data h ho hc hu ↔ LocalPartsInPolyhedron data) ∧
    (BasepointFree data h ho hc hu ↔ MinimumOfLocalParts data) ∧
    (BasepointFree data h ho hc hu ↔ SourceConvex (fanSupport fan) (chosenSupportFunction data))

/-- [source] CLS2011 [locator] Theorem 6.1.7(e)--(g).
[relation] under completeness, actual global generation has the convex-hull, vertex-set and attained-minimum characterizations.
[status] statement; unproved [scope] fan support is then all the ambient space; equality of vertex sets permits repeated Cartier data. -/
def completePolytopeCriteriaStatement : Prop :=
  IsComplete fan →
    (BasepointFree data h ho hc hu ↔
      coefficientPolyhedron R a = convexHull ℝ (maximalPartSet data)) ∧
    (BasepointFree data h ho hc hu ↔
      CLS.Chapter02.Polytopes.vertices (coefficientPolyhedron R a) = maximalPartSet data) ∧
    (BasepointFree data h ho hc hu ↔ MinimumOnPolyhedron data)

end Geometric
end Toric.FullBook.ToricPositivity
