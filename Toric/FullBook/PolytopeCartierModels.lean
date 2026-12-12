module

public import Toric.FullBook.PolytopeDivisors
public import Toric.FullBook.ToricAmbientVarieties
public import Toric.ToricCartierStatements

/-! # Canonical polytope Cartier divisors and their ACTUAL module sheaves -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.PolytopeSupportStatements

namespace Toric.FullBook.PolytopeCartierModels

variable {n : ℕ} {P : Set (RealSpace n)} (A : PolytopeDivisors.Data P)

/-- [source] CLS2011 [locator] canonical D_P of4.2/4.3, used inExercise6.2.10.
[relation] actual original normal-fan/facet coefficient data have native chart geometry, ALL-face local Cartier characters and actual unit overlap proofs.
[status] structure definition [scope] no ampleness, sheaf pullback comparison, orbit isomorphism or desired divisor/sheaf equality is a field. Every model is existential output in source existence statements. -/
structure Model where
  colimit : HasColimit (chartDiagram ℂ A.fan)
  geometry : ToricAmbientVarieties.Geometry A.fan colimit
  localData : LocalCartierData A.fan A.rays A.coefficients
  overlap :
    letI := geometry.integralNormal.1
    letI := geometry.torusOpen
    ToricCartierStatements.localEquationsUnitOnOverlapStatement ℂ A.fan colimit
      A.rays A.coefficients localData geometry.charts

variable (M : Model A)

/-- [source] CLS2011 [locator] actual X_P carrying canonical D_P.
[relation] native chart colimit of the SAME original polytope normal fan.
[status] construction [scope] no arbitrary geometric replacement. -/
abbrev space : Scheme := gluedFanScheme ℂ A.fan M.colimit

/-- [source] CLS2011 [locator] canonical invariant Cartier divisor D_P inExercise6.2.10.
[relation] ACTUAL Cartier germ assembly from the original primitive facet coefficients and ALL-face local characters.
[status] construction [scope] not merely a coefficient vector or Picard class. -/
def divisor :=
  letI := M.geometry.integralNormal.1
  letI := M.geometry.torusOpen
  ToricCartierStatements.toricCartierDivisor ℂ A.fan M.colimit A.rays A.coefficients
    M.localData M.geometry.charts M.geometry.cover M.overlap

/-- [source] CLS2011; Stacks divisors [locator] ACTUAL O_XP(D_P) inExercise6.2.10.
[relation] native module sheaf of the SAME actual canonical Cartier divisor on its ORIGINAL scheme.
[status] construction [scope] actual quotient-germ Cartier sheaf, not an arbitrary supplied invertible sheaf. -/
def sheaf : (space A M).Modules :=
  letI := M.geometry.integralNormal.1
  CartierSheafStatements.cartierSheaf (space A M) (divisor A M)

/-- [source] CLS2011 [locator] actual canonical D_P construction needed byExercise6.2.10.
[relation] EVERY original primitive-facet/normal-fan presentation admits native actual Cartier and geometric models.
[status] statement; unproved [scope] original full lattice-polytope data only; all geometry/colimit/local/overlap witnesses outputs, including rankzero. -/
def modelExistenceStatement : Prop := Nonempty (Model A)

end Toric.FullBook.PolytopeCartierModels
