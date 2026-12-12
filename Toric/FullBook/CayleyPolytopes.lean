module

public import Toric.FullBook.SplitProjectivePolytopes
public import Toric.FullBook.ProjectiveBundleFan

/-! # The Cayley polytope of an ample toric divisor family, Exercise 7.3.9 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric Toric.FanoMirrorStatements Toric.PolytopeSupportStatements

namespace Toric.FullBook.CayleyPolytopes

/-- [source] CLS2011 [locator] the convex hull construction in Exercise 7.3.9.
[relation] the actual Cayley hull of an arbitrary family of subsets in fixed character coordinates.
[status] construction [scope] each member is placed at its specified standard-simplex vertex. -/
def hullOf {n : ℕ} (r : ℕ) (P : Fin (r + 1) → Set (RealSpace n)) : Set (RealSpace (n + r)) :=
  convexHull ℝ (⋃ i, (fun x => BlockLattice.pack x
    (realize (SplitProjectivePolytopes.simplexVertex r i))) '' P i)

variable {n r : ℕ} (fan : FiniteRationalFan n) (R : RayEnumeration fan)
variable (a : Fin (r + 1) → DivisorCoefficients R)

/-- [source] CLS2011 [locator] P_i associated with D_i, Exercise 7.3.9.
[relation] the original coefficient polyhedron in the character lattice coordinates.
[status] construction [scope] the raw polytope/divisor equality is interpreted through P_i=P_(D_i), not as an equality of different types. -/
def component (i : Fin (r + 1)) : Set (RealSpace n) := coefficientPolyhedron R (a i)

/-- [source] CLS2011 [locator] P_i times e_i, Exercise 7.3.9.
[relation] embed the original polyhedron at its specified standard-simplex vertex.
[status] construction [scope] the ambient space is the character space times R^r; e_0 is zero here. -/
def layer (i : Fin (r + 1)) : Set (RealSpace (n + r)) :=
  (fun x => BlockLattice.pack x (realize (SplitProjectivePolytopes.simplexVertex r i))) '' component fan R a i

/-- [source] CLS2011 [locator] the displayed convex hull in Exercise 7.3.9.
[relation] the literal convex hull of all r+1 original polyhedron layers.
[status] construction [scope] no normality or very-ampleness assumption is built into this definition. -/
def polytope : Set (RealSpace (n + r)) := convexHull ℝ (⋃ i, layer fan R a i)

/-- [source] CLS2011 [locator] the original polytopes in Exercise 7.3.9.
[relation] the coefficient-polytope construction is the same literal Cayley hull.
[status] proved [scope] no geometric normal-fan theorem is used. -/
theorem polytope_eq_hullOf : polytope fan R a = hullOf r (component fan R a) := rfl

/-- [source] CLS2011 [locator] the relation to Exercise 7.3.8 requested at the end of Exercise 7.3.9.
[relation] the Cayley hull of the positively scaled standard simplices is exactly the previously constructed split-bundle polytope.
[status] statement; unproved [scope] the first scale is one and the remaining scales are a_i+1. -/
def splitSimplexComparisonStatement (s r : ℕ) (a : Fin r → ℤ) : Prop :=
  hullOf r (fun i => (fun x : RealSpace s => (ProjectiveTwistSums.positiveDegree r a i : ℝ) • x) ''
    convexHull ℝ (Set.range (fun j => realize (SplitProjectivePolytopes.simplexVertex s j)))) =
      SplitProjectivePolytopes.polytope s r a

/-- [source] CLS2011 [locator] the ample polytopes share normal fan Sigma, Exercise 7.3.9.
[relation] every original coefficient polyhedron is a full-dimensional lattice polytope with exactly the given normal fan.
[status] definition [scope] all faces of each normal fan are compared, not only its rays. -/
def CommonNormalFan : Prop := ∀ i,
  Toric.CLS.Chapter02.Polytopes.LatticePolytope (component fan R a i) ∧
  Toric.CLS.Chapter02.Polytopes.FullDimensional (component fan R a i) ∧
  (fan.cones : Set (Cone n)) = Polyhedra.normalFan (component fan R a i)

/-- [source] CLS2011 [locator] the Cayley facet inequalities in Exercise 7.3.9.
[relation] the lifted normals have coefficients a_i,rho-a_0,rho, with all original fiber normals.
[status] construction [scope] the base constants are a_0,rho and the only nonzero fiber constant is one at e_0. -/
def presentation : Polyhedra.HalfspacePresentation (n + r) :=
  ⟨R.count + (r + 1),
    Fin.addCases (fun ρ => realize (ProjectiveBundleCones.liftedRay fan R a ρ))
      (fun i => realize (ProjectiveBundleCones.verticalRay (n := n) i)),
    Fin.addCases (fun ρ => (a 0 ρ : ℝ)) (Fin.cases 1 (fun _ => 0))⟩

/-- [source] CLS2011 [locator] the Cayley construction in Exercise 7.3.9.
[relation] the independently constructed halfspaces equal the original convex hull.
[status] statement; unproved [scope] the common-normal-fan hypothesis is explicit. -/
def presentationStatement : Prop := CommonNormalFan fan R a →
  (presentation fan R a).carrier = polytope fan R a

/-- [source] CLS2011 [locator] Exercise 7.3.9, existence of a lattice polytope.
[relation] the Cayley hull is a full-dimensional lattice polytope.
[status] statement; unproved [scope] no very-ampleness or degree-one generation conclusion is asserted for a general singular fan. -/
def latticeStatement : Prop := CommonNormalFan fan R a →
  Toric.CLS.Chapter02.Polytopes.LatticePolytope (polytope fan R a) ∧
  Toric.CLS.Chapter02.Polytopes.FullDimensional (polytope fan R a)

/-- [source] CLS2011 [locator] the projective-bundle fan in Exercise 7.3.9.
[relation] the normal fan of the original Cayley hull is exactly the original toric projective-bundle fan.
[status] statement; unproved [scope] both fan constructions are fixed independently. -/
def normalFanStatement (A : ProjectiveBundleFan.Data fan R a) : Prop :=
  CommonNormalFan fan R a →
    (A.fan.cones : Set (Cone (n + r))) = Polyhedra.normalFan (polytope fan R a)

/-- [source] CLS2011 [locator] the full polytope presentation needed in Exercise 7.3.9.
[relation] original Cayley hull, exact halfspaces and original total fan supply a normal-fan presentation.
[status] structure definition [scope] these equalities are conclusions of the geometric comparison below, not changes to the input polytope. -/
structure PresentationData (A : ProjectiveBundleFan.Data fan R a) where
  carrier_eq : (presentation fan R a).carrier = polytope fan R a
  lattice : Polyhedra.LatticePolyhedron (presentation fan R a).carrier
  full : Toric.CLS.Chapter02.Polytopes.FullDimensional (presentation fan R a).carrier
  cones : (A.fan.cones : Set (Cone (n + r))) = Polyhedra.normalFan (presentation fan R a).carrier

/-- [source] CLS2011 [locator] the normal-fan scheme of the Cayley polytope.
[relation] the actual normal-fan interface keeps the original total fan.
[status] construction [scope] no replacement fan is chosen. -/
def normalData (A : ProjectiveBundleFan.Data fan R a) (D : PresentationData fan R a A) :
    PolyhedronFanProjection.Data (presentation fan R a) := ⟨D.lattice, D.full, A.fan, D.cones⟩

end Toric.FullBook.CayleyPolytopes
