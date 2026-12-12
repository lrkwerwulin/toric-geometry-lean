module

public import Toric.FullBook.MinkowskiNormalFans
public import Toric.FullBook.ToricPositivity
public import Toric.FullBook.ToricAmbientVarieties

/-! # Integer Minkowski summands as actual basepoint-free invariant divisors

Both directions of Corollary6.2.15 use the ACTUAL original polytope fan and
Cartier sheaf. The proof's vertex choices, ray coefficients, ALL local Cartier
parts, exact polyhedron equality and global generation are separately tied
to these objects. Geometric generation is not defined by those inequalities.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements
open Toric.PolytopeSupportStatements Toric.ToricCartierStatements

namespace Toric.FullBook.MinkowskiDivisorSummands

open CLS.Chapter02.Polytopes

variable {n : ℕ} {P : Set (RealSpace n)} (A : PolytopeDivisors.Data P)
variable (Q : Set (RealSpace n))

/-- [source] CLS2011 [locator] chosen vertices in the proof of Corollary6.2.15.
[relation] an ORIGINAL lattice vertex of Q whose ACTUAL vertex normal cone contains each original cone of the polytope fan.
[status] structure definition [scope] no Cartier divisor, polyhedron equality, global generation or desired geometric conclusion is a field. ALL cones, not only maximal cones, are included. -/
structure VertexChoices where
  vertex : ConeIndex A.fan → Lattice n
  isVertex : ∀ σ, IsVertex Q (realize (vertex σ))
  contains : ∀ σ, σ.val ≤ DegenerateNormalFans.vertexNormalCone Q (realize (vertex σ))

/-- [source] CLS2011 [locator] refinement and vertex choice in the proof of Corollary6.2.15.
[relation] a positive-INTEGER Minkowski summand admits the actual integral vertex choices on ALL original fan cones.
[status] statement; unproved [scope] Q need not have full dimension; its lattice/nonempty properties are part of the actual integer summand predicate. -/
def choicesExistStatement : Prop :=
  MinkowskiNormalFans.NMinkowskiSummand Q P → Nonempty (VertexChoices A Q)

variable (V : VertexChoices A Q)

/-- [source] CLS2011 [locator] a_rho=-pairing(v,u_rho) in the proof of Corollary6.2.15.
[relation] exact integer coefficients from the original chosen vertex at EACH native original ray cone.
[status] construction [scope] no arbitrary rounding, abstract divisor class or altered normal fan is used. -/
def coefficients : DivisorCoefficients A.rays := fun i =>
  -pairing (V.vertex (ToricBoundaryStatements.rayIndex A.fan A.rays i)) (A.rays.vector i)

/-- [source] CLS2011 [locator] local Cartier data in the proof of Corollary6.2.15.
[relation] ALL source ray equations admit native local Cartier data with each original local part EXACTLY the corresponding chosen original lattice vertex.
[status] statement; unproved [scope] compatibility is an output for EVERY vertex choice; no geometric Cartierness is assumed as a result field. -/
def localDataStatement : Prop :=
  MinkowskiNormalFans.NMinkowskiSummand Q P →
  ∃ d : LocalCartierData A.fan A.rays (coefficients A Q V),
    ∀ σ, d.linearPart σ = V.vertex σ

/-- [source] CLS2011 [locator] Exercise6.2.7(a), used in the proof of Corollary6.2.15.
[relation] intersection of the ACTUAL original lattice tangent cones translated by EVERY actual vertex recovers Q exactly.
[status] statement; unproved [scope] ALL nonempty lattice polytopes, including lower-dimensional ones. Membership x-v in C_v expresses the actual translated cone, not a substituted supporting inequality. -/
def tangentIntersectionStatement (Q : Set (RealSpace n)) : Prop :=
  LatticePolytope Q → Q.Nonempty →
    {x | ∀ v : RealSpace n, IsVertex Q v →
      x - v ∈ DegenerateNormalFans.latticeTangentCone Q v} = Q

variable (h : HasColimit (chartDiagram ℂ A.fan))
variable (G : ToricAmbientVarieties.Geometry A.fan h)

/-- [source] CLS2011 [locator] conclusion P_D=Q and basepoint freeness in Corollary6.2.15 and Exercise6.2.7(b).
[relation] EVERY original vertex choice gives native Cartier data, exact original coefficient polyhedron Q and geometric global generation of the ACTUAL assembled Cartier sheaf.
[status] statement; unproved [scope] the integer-summand premise is explicit; source overlap and all local parts are outputs. Q may be degenerate. Actual P_D equality contains BOTH inclusions, including the exercise's Q subset P_D. -/
def constructionStatement : Prop :=
  MinkowskiNormalFans.NMinkowskiSummand Q P →
  letI := G.integralNormal.1
  letI := G.torusOpen
  ∃ d : LocalCartierData A.fan A.rays (coefficients A Q V),
    (∀ σ, d.linearPart σ = V.vertex σ) ∧
    ∃ hu : localEquationsUnitOnOverlapStatement ℂ A.fan h A.rays
      (coefficients A Q V) d G.charts,
      coefficientPolyhedron A.rays (coefficients A Q V) = Q ∧
      Toric.CartierAmplenessStatements.GloballyGenerated (gluedFanScheme ℂ A.fan h)
        (Toric.CartierSheafStatements.cartierSheaf (gluedFanScheme ℂ A.fan h)
          (toricCartierDivisor ℂ A.fan h A.rays (coefficients A Q V) d G.charts G.cover hu))

/-- [source] CLS2011 [locator] actual invariant basepoint-free divisor with Q=P_D in Corollary6.2.15.
[relation] existence of ORIGINAL invariant Cartier local equations and actual assembled sheaf, geometrically generated, with EXACT original half-space polyhedron Q.
[status] definition [scope] actual global evaluation is used; local exponent inequalities alone do not define this property. -/
def HasBasepointFreeDivisor : Prop :=
  letI := G.integralNormal.1
  letI := G.torusOpen
  ∃ (a : DivisorCoefficients A.rays) (d : LocalCartierData A.fan A.rays a)
    (hu : localEquationsUnitOnOverlapStatement ℂ A.fan h A.rays a d G.charts),
    coefficientPolyhedron A.rays a = Q ∧
    Toric.CartierAmplenessStatements.GloballyGenerated (gluedFanScheme ℂ A.fan h)
      (Toric.CartierSheafStatements.cartierSheaf (gluedFanScheme ℂ A.fan h)
        (toricCartierDivisor ℂ A.fan h A.rays a d G.charts G.cover hu))

/-- [source] CLS2011 [locator] Corollary6.2.15, BOTH directions, on the original X_P.
[relation] positive-INTEGER Minkowski summand iff an ACTUAL geometrically basepoint-free invariant Cartier divisor has EXACT polyhedron Q.
[status] statement; unproved [scope] the full-dimensional lattice-polytope P and ORIGINAL fan/facet data are retained; Q can have ANY affine dimension. Quantifying all sets Q does not insert a lattice assumption into the printed polytope variable. -/
def equivalenceStatement : Prop :=
  MinkowskiNormalFans.NMinkowskiSummand Q P ↔ HasBasepointFreeDivisor A Q h G

/-- [source] CLS2011 [locator] Corollary6.2.15 and Exercise6.2.7 on the original full-dimensional lattice polytope.
[relation] the ORIGINAL polytope gives its actual normal-fan/facet presentation and actual geometric scheme; BOTH corollary directions hold for EVERY Q, and EVERY exact original vertex choice realizes the actual divisor construction.
[status] statement; unproved [scope] ONLY original P with its printed lattice/full-dimension hypotheses is input; all native fan/scheme/geometry/local divisor witnesses are conclusions. -/
def originalInputStatement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → FullDimensional P →
    ∃ (A : PolytopeDivisors.Data P) (h : HasColimit (chartDiagram ℂ A.fan))
      (G : ToricAmbientVarieties.Geometry A.fan h),
      ∀ Q : Set (RealSpace n), equivalenceStatement A Q h G ∧
        (MinkowskiNormalFans.NMinkowskiSummand Q P →
          Nonempty (VertexChoices A Q) ∧ ∀ V : VertexChoices A Q, constructionStatement A Q V h G)

end Toric.FullBook.MinkowskiDivisorSummands
