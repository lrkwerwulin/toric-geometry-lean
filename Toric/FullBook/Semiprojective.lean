module

public import Toric.FullBook.FanGlobalFunctions
public import Toric.FullBook.PolyhedronFanProjection
public import Toric.FullBook.RelativeProjective

/-! # The literal semiprojective definition and CLS Proposition 7.2.9 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.Semiprojective

open FanoMirrorStatements FanSchemeStatements PolytopeSupportStatements

variable {n : ℕ} (fan : FiniteRationalFan n) (hX : HasColimit (chartDiagram ℂ fan))

/-- [source] CLS2011 [locator] definition immediately before Proposition 7.2.9.
[relation] the actual canonical affinization map is projective, and an actual torus-fixed complex point exists.
[status] definition [scope] neither quasiprojectivity nor full-dimensional cone existence is built into this definition. -/
def IsSemiprojective : Prop :=
  RelativeProjective.IsProjective (FanGlobalFunctions.affinization fan hX)
    (FanGlobalFunctions.affinizationBase fan hX) ∧ FanFixedPoints.HasFixedPoint fan hX

/-- [source] CLS2011 [locator] Proposition 7.2.9(c).
[relation] the actual fan is the normal fan of a full-dimensional lattice polyhedron.
[status] definition [scope] keeps the original lattice and toric fan, rather than allowing an arbitrary abstract scheme isomorphism. -/
def IsPolyhedral : Prop := ∃ H : Polyhedra.HalfspacePresentation n,
  Polyhedra.LatticePolyhedron H.carrier ∧ Toric.CLS.Chapter02.Polytopes.FullDimensional H.carrier ∧
    (fan.cones : Set (Cone n)) = Polyhedra.normalFan H.carrier

/-- [source] CLS2011 [locator] Proposition 7.2.9, all three equivalent clauses.
[relation] literal semiprojectivity agrees with quasiprojectivity plus convex full support and with polyhedral normal-fan origin.
[status] statement; unproved [scope] the fixed-point and affinization conditions are the independently defined left side. -/
def criterionStatement : Prop :=
  (IsSemiprojective fan hX ↔ RelativeProjective.IsQuasiprojective (gluedStructureMap ℂ fan hX) ∧
    ToricPositivity.ConvexFullSupport fan) ∧
  (IsSemiprojective fan hX ↔ IsPolyhedral fan)

/-- [source] CLS2011 [locator] Proposition 7.2.9 with the construction of X_Sigma included.
[relation] the actual fan colimit exists and satisfies the full criterion.
[status] statement; unproved [scope] no colimit-existence assumption is hidden in this version. -/
def fullExistenceStatement : Prop :=
  ∃ hX : HasColimit (chartDiagram ℂ fan), criterionStatement fan hX

/-- [source] CLS2011 [locator] the paragraph after Proposition 7.2.9 and the proof of Theorem 7.2.10.
[relation] the normal-fan scheme of a full-dimensional lattice polyhedron is semiprojective in the literal definition.
[status] statement; unproved [scope] the canonical affinization map and torus action are fixed by the constructed fan scheme. -/
def polyhedronStatement {H : Polyhedra.HalfspacePresentation n} (A : PolyhedronFanProjection.Data H)
    (hX : HasColimit (chartDiagram ℂ A.fan)) : Prop := IsSemiprojective A.fan hX

end Toric.FullBook.Semiprojective
