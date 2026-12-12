module

public import Toric.FullBook.MinkowskiNormalFans
public import Toric.FullBook.ToricPositivity
public import Toric.FullBook.ToricAmbientVarieties

/-! # The actual normal fan of a basepoint-free invariant Cartier divisor

The complete-fan context immediately preceding Proposition6.2.5 is retained.
All unions use the ORIGINAL n-dimensional cones and their ORIGINAL Cartier
characters. Geometric global generation is tested on the actual Cartier sheaf,
not defined by the desired polyhedral conclusion.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements
open Toric.PolytopeSupportStatements Toric.ToricCartierStatements

namespace Toric.FullBook.BasepointFreeNormalFans

variable {n : ℕ} (fan : FiniteRationalFan n) (R : RayEnumeration fan)
variable (a : DivisorCoefficients R) (d : LocalCartierData fan R a)

/-- [source] CLS2011 [locator] P_D in Proposition6.2.5.
[relation] the ACTUAL original coefficient half-space polyhedron.
[status] construction reuse [scope] it is not assumed to be nonempty, lattice-polytopal or full dimensional. -/
abbrev polyhedron : Set (RealSpace n) := coefficientPolyhedron R a

/-- [source] CLS2011 [locator] the union in Proposition6.2.5(a).
[relation] ALL ORIGINAL n-dimensional cones whose ORIGINAL local Cartier character equals the specified actual vertex.
[status] construction [scope] uses ambient cone dimension n, retaining repeated local exponents and all original cones in each fiber. -/
def equalCharacterUnion (v : RealSpace n) : Set (RealSpace n) :=
  { x | ∃ σ : ConeIndex fan, ConeFaceStatements.coneDimension σ.val = n ∧
    realize (d.linearPart σ) = v ∧ x ∈ σ.val }

/-- [source] CLS2011 [locator] Proposition6.2.5(a),(b), with Theorem6.1.7 context.
[relation] actual lattice/nonempty polytope, EXACT union for EVERY actual vertex, and original fan refinement of its generalized normal fan.
[status] definition of the target property [scope] the normal fan permits lineality; no full-dimensionality assumption is inserted. -/
def Coarsening : Prop :=
  CLS.Chapter02.Polytopes.LatticePolytope (polyhedron fan R a) ∧
  (polyhedron fan R a).Nonempty ∧
  (∀ v : RealSpace n, CLS.Chapter02.Polytopes.IsVertex (polyhedron fan R a) v →
    (DegenerateNormalFans.vertexNormalCone (polyhedron fan R a) v : Set (RealSpace n)) =
      equalCharacterUnion fan R a d v) ∧
  MinkowskiNormalFans.Refines (fan.cones : Set (Cone n))
    (DegenerateNormalFans.normalFan (polyhedron fan R a))

/-- [source] CLS2011 [locator] equation6.2.1 and Exercise6.2.3.
[relation] intersecting ACTUAL ambient interiors of an original n-cone and a vertex normal cone force equality of their ORIGINAL Cartier character and vertex.
[status] definition of the target property [scope] no relative interior or only selected cone is substituted. -/
def InteriorCriterion : Prop :=
  ∀ (σ : ConeIndex fan) (v : RealSpace n),
    ConeFaceStatements.coneDimension σ.val = n →
    CLS.Chapter02.Polytopes.IsVertex (polyhedron fan R a) v →
    (interior (σ.val : Set (RealSpace n)) ∩
      interior (DegenerateNormalFans.vertexNormalCone (polyhedron fan R a) v :
        Set (RealSpace n))).Nonempty → realize (d.linearPart σ) = v

/-- [source] CLS2011 [locator] Exercise6.2.3: Proposition6.2.5(a) follows from equation6.2.1.
[relation] the ACTUAL ambient-interior criterion implies the EXACT union formula for EVERY actual vertex under the original complete/local-parts context.
[status] statement; unproved [scope] explicitly states the requested implication, rather than merely listing the interior criterion and the union separately. -/
def interiorImpliesUnionStatement : Prop := IsComplete fan →
  ToricPositivity.LocalPartsInPolyhedron d → InteriorCriterion fan R a d →
    ∀ v : RealSpace n, CLS.Chapter02.Polytopes.IsVertex (polyhedron fan R a) v →
      (DegenerateNormalFans.vertexNormalCone (polyhedron fan R a) v : Set (RealSpace n)) =
        equalCharacterUnion fan R a d v

/-- [source] CLS2011 [locator] Proposition6.2.5 and the proof using Theorem6.1.7.
[relation] the local-parts consequence of geometric basepoint freeness implies the full actual normal-fan coarsening and interior criterion.
[status] statement; unproved [scope] completeness is retained from the preceding paragraph; it is NOT claimed explicitly repeated in the proposition's printed first line. -/
def localPartsStatement : Prop := IsComplete fan →
  ToricPositivity.LocalPartsInPolyhedron d →
    Coarsening fan R a d ∧ InteriorCriterion fan R a d

/-- [source] CLS2011 [locator] Proposition6.2.5(a),(b) and Exercise6.2.3, on the ORIGINAL toric variety.
[relation] the actual ORIGINAL Cartier sheaf's geometric global generation implies ALL source normal-fan conclusions, with original scheme/geometry/overlap witnesses concluded.
[status] statement; unproved [scope] original fan, ray coefficients and local Cartier data are the only mathematical inputs. ALL affine dimensions of P_D are allowed; basepoint freeness is NOT defined by local exponent inequalities. -/
def originalInputStatement : Prop := IsComplete fan →
  ∃ h : HasColimit (chartDiagram ℂ fan),
    ∃ G : ToricAmbientVarieties.Geometry fan h,
      letI := G.integralNormal.1
      letI := G.torusOpen
      ∃ hu : localEquationsUnitOnOverlapStatement ℂ fan h R a d G.charts,
        Toric.CartierAmplenessStatements.GloballyGenerated (gluedFanScheme ℂ fan h)
          (Toric.CartierSheafStatements.cartierSheaf (gluedFanScheme ℂ fan h)
            (toricCartierDivisor ℂ fan h R a d G.charts G.cover hu)) →
          Coarsening fan R a d ∧ InteriorCriterion fan R a d ∧
            interiorImpliesUnionStatement fan R a d

end Toric.FullBook.BasepointFreeNormalFans
