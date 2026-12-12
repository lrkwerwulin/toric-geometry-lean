module

public import Toric.FullBook.QuarticResidues
public import Toric.FullBook.PolytopeHomogenization
public import Toric.FullBook.DiagonalGIT
public import Toric.CLS.Chapter02.SimplexQuotient

/-! # The rank-three polytopes and finite quotient in Exercise 5.4.10 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric Toric.FanoMirrorStatements Toric.CLS.Chapter02
open Toric.CLS.Chapter02.Polytopes Toric.CLS.Chapter02.NormalFans
open Toric.CLS.Chapter02.ProjectivePropertyExamples Toric.FullBook.QuarticLattices

namespace Toric.FullBook.QuarticGeometry

/-- [source] CLS2011 [locator] P=4 Delta_3-(1,1,1), Exercise 5.4.10.
[relation] reuse the actual rank-three anticanonical simplex.
[status] construction [scope] independent of its proposed vertex hull and fan descriptions. -/
abbrev primal : Set (RealSpace 3) := anticanonicalSimplex 3

/-- [source] CLS2011 [locator] the dual polytope in the quartic analogue.
[relation] the actual negative polar of the specified primal polytope.
[status] construction [scope] the convex-hull description is a separate target. -/
def dual : Set (RealSpace 3) := polar primal

/-- [source] CLS2011 [locator] primal geometry required by Exercise 5.4.10.
[relation] the existing rank-three vertex, facet, reflexivity and normal-fan targets.
[status] statement; unproved [scope] reuses the reviewed Chapter02 objects rather than constructing alternate simplices. -/
def primalStatement : Prop :=
  anticanonicalSimplexPresentationStatement 3 ∧ anticanonicalSimplexPropertiesStatement 3

/-- [source] CLS2011 [locator] primal toric variety in Exercise 5.4.10.
[relation] every specified polytope embedding of P is regularly isomorphic to P^3.
[status] statement; unproved [scope] reuses the actual Chapter02 projective-isomorphism target. -/
def primalVarietyStatement (E : PolytopeVarieties.PolytopeEmbeddingData primal) : Prop :=
  anticanonicalSimplexVarietyStatement 3 E

/-- [source] CLS2011 [locator] dual geometry in Exercise 5.4.10.
[relation] the polar has the four standard projective vertices and exactly those vertices plus the origin as lattice points.
[status] statement; unproved [scope] the polar was defined independently. -/
def dualStatement : Prop :=
  dual = convexHull ℝ (Set.range (fun i => realize (u i))) ∧ Reflexive dual ∧
    LatticePoints dual = insert 0 (Set.range u)

/-- [source] CLS2011 [locator] complete fan of the quartic quotient.
[relation] cones spanned by the proper subsets of the four v_i.
[status] construction [scope] the empty subset supplies the zero cone. -/
def cones : Set (Cone 3) :=
  {C | ∃ I : Finset (Fin 4), I ≠ Finset.univ ∧ C = coneOf (fun i : I => v i.val)}

/-- [source] CLS2011 [locator] the polar normal fan in Exercise 5.4.10.
[relation] the independently constructed polar has the specified proper-subset fan.
[status] statement; unproved [scope] the actual cone collection is fixed. -/
def dualFanStatement : Prop := normalFan dual = cones

/-- [source] CLS2011 [locator] uniqueness of the complete fan in the quartic analogue.
[relation] a complete finite rational fan with exactly the displayed rays has the specified cones.
[status] statement; unproved [scope] completeness and the exact ray set are explicit. -/
def fanUniquenessStatement : Prop :=
  ∀ F : FiniteRationalFan 3, ∀ R : RayEnumeration F,
    IsComplete F → Set.range R.vector = Set.range v → (F.cones : Set (Cone 3)) = cones

/-- [source] CLS2011 [locator] primitive facets and divisor D=sum D_i in the quartic analogue.
[relation] actual polytope data with the four v_i as inward primitive normals and all coefficients one.
[status] structure definition [scope] existence remains separate. -/
structure Presentation where
  polytope : PolytopeDivisors.Data dual
  index : Fin polytope.rays.count ≃ Fin 4
  ray_formula : ∀ i, polytope.rays.vector i = v (index i)
  coefficient_formula : ∀ i, polytope.coefficients i = 1

/-- [source] CLS2011 [locator] primitive-facet realization in Exercise 5.4.10.
[relation] existence of the specified polar presentation.
[status] statement; unproved [scope] no ray or class-group conclusion is silently assumed. -/
def presentationStatement : Prop := Nonempty Presentation

/-- [source] CLS2011 [locator] the order-sixteen group acting on P^3.
[relation] reuse the normalized diagonal group of fourth roots with product one.
[status] construction [scope] the zeroth homogeneous coordinate has multiplier one. -/
abbrev FiniteGroup := SimplexQuotient.simplexQuotientGroup 3

/-- [source] CLS2011 [locator] finite group in Exercise 5.4.10.
[relation] the actual normalized group has order sixteen and is isomorphic to the actual M/M_1.
[status] statement; unproved [scope] the isomorphism need not choose a canonical primitive fourth root. -/
def finiteGroupStatement : Prop :=
  Nat.card FiniteGroup = 16 ∧ Nonempty (FiniteGroup ≃* Multiplicative LatticeQuotient)

/-- [source] CLS2011 [locator] the explicit quotient action in the quartic analogue.
[relation] the existing projective diagonal action [x_0:g_1*x_1:g_2*x_2:g_3*x_3].
[status] construction [scope] acts on all points of actual projectivization. -/
abbrev act := SimplexQuotient.simplexQuotientAction 3

/-- [source] CLS2011 [locator] the five polar lattice points in Exercise 5.4.10.
[relation] the existing four-vertex-plus-origin configuration.
[status] construction [scope] the origin is the final coordinate. -/
abbrev configuration := SimplexQuotient.polarSimplexConfiguration 3

/-- [source] CLS2011 [locator] finite quotient map in Exercise 5.4.10.
[relation] actual projectivization of [x_0^4:x_1^4:x_2^4:x_3^4:x_0*x_1*x_2*x_3].
[status] construction [scope] uses the proved nonzero-vector construction from Chapter02. -/
abbrev quotientMap := SimplexQuotient.powerProductMap 3

/-- [source] CLS2011 [locator] polar variety as P^3/(M/M_1), Exercise 5.4.10.
[relation] the exact configuration, regular orbit-fiber quotient and homogeneous invariant-algebra targets are tied to the specified power-product map.
[status] statement; unproved [scope] no categorical scheme quotient or fan-scheme comparison is claimed constructed. -/
def quotientStatement : Prop :=
  Set.range configuration = LatticePoints dual ∧
  SimplexQuotient.simplexQuotientActionStatement 3 ∧
  SimplexQuotient.polarSimplexFiniteQuotientStatement 3 ∧
  SimplexQuotient.powerProductInvariantAlgebraStatement 3

/-- [source] CLS2011 [locator] G for the torsion-graded quartic Cox ring.
[relation] the actual complex-unit character group of the coefficient cokernel.
[status] construction [scope] includes the scalar torus, unlike FiniteGroup. -/
abbrev CoxGroup := DiagonalGIT.DiagonalGroup ClassGroup

/-- [source] CLS2011 [locator] Cox group inside the four-dimensional coordinate torus.
[relation] evaluate at the four actual coordinate-divisor classes.
[status] construction [scope] the group shape is stated separately. -/
def coxCoordinates (g : CoxGroup) : Torus ℂ 4 :=
  fun i => g (Multiplicative.ofAdd (classMap (Pi.single i 1)))

/-- [source] CLS2011 [locator] Cox group structure in the quartic analogue.
[relation] its image is scalar times determinant-one fourth-root tuples and it splits with the actual normalized finite group.
[status] statement; unproved [scope] retains torsion in ClassGroup. -/
def coxGroupStatement : Prop :=
  Function.Injective coxCoordinates ∧
  (∀ z : Torus ℂ 4, (∃ g : CoxGroup, coxCoordinates g = z) ↔
    ∃ a : ℂˣ, ∃ w : Torus ℂ 4,
      (∀ i, w i ^ 4 = 1) ∧ (∏ i, w i) = 1 ∧ ∀ i, z i = a * w i) ∧
  Nonempty (CoxGroup ≃* (ℂˣ × FiniteGroup))

end Toric.FullBook.QuarticGeometry
