module

public import Toric.FullBook.PolytopeHomogenization
public import Mathlib.Tactic.FinCases

/-! # The five-facet polygon and eight monomials in CLS Example 5.4.5

The facet order is specified algebraically by the displayed monomial table.
This does not claim a visual check of the source figure, whose original PDF
is unavailable in this workspace.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric Toric.FanoMirrorStatements Toric.PolytopeSupportStatements
open Toric.CLS.Chapter02.Polytopes

namespace Toric.FullBook.PentagonHomogenization

/-- [source] CLS2011 [locator] the five listed vertices in Example 5.4.5.
[relation] the actual integer coordinate vectors, in the source order.
[status] construction [scope] no coordinates are read from the unavailable figure. -/
def vertices : Fin 5 → Lattice 2 :=
  ![![1, 1], ![-1, 1], ![-1, 0], ![0, -1], ![1, -1]]

/-- [source] CLS2011 [locator] polygon P in Example 5.4.5.
[relation] the actual convex hull of the five source vertices.
[status] construction [scope] the convex hull is taken in the specified real character space. -/
def polygon : Set (RealSpace 2) := convexHull ℝ (Set.range (fun i => realize (vertices i)))

/-- [source] CLS2011 [locator] the eight positions in the displayed monomial table, Example 5.4.5.
[relation] the lattice points are listed row by row from the upper left.
[status] construction [scope] the ordering is explicitly fixed for comparison with the table. -/
def points : Fin 8 → Lattice 2 :=
  ![![-1, 1], ![0, 1], ![1, 1], ![-1, 0], ![0, 0], ![1, 0], ![0, -1], ![1, -1]]

/-- [source] CLS2011 [locator] five facet variables in Example 5.4.5.
[relation] the primitive inward normals in the variable order determined by the displayed monomial exponents.
[status] construction [scope] the order is algebraic: x_1 through x_5 correspond to these five linear forms. -/
def normals : Fin 5 → Lattice 2 :=
  ![![1, 0], ![1, 1], ![0, 1], ![-1, 0], ![0, -1]]

/-- [source] CLS2011 [locator] a_1=...=a_5=1 in Example 5.4.5.
[relation] the actual convex-hull polygon has the five primitive inequalities with offset one.
[status] statement; unproved [scope] supplies an independent check of the algebraically specified facet order. -/
def facetPresentationStatement : Prop :=
  polygon = {m | ∀ i, -(1 : ℝ) ≤ realPairing m (realize (normals i))}

/-- [source] CLS2011 [locator] eight lattice points in Example 5.4.5.
[relation] the specified list exhausts the actual lattice points of the convex-hull polygon.
[status] statement; unproved [scope] equality excludes any additional lattice points. -/
def latticeEnumerationStatement : Prop := LatticePoints polygon = Set.range points

/-- [source] CLS2011 [locator] displayed P-monomials in Example 5.4.5.
[relation] the five exponent functions are a+1, a+b+1, b+1, 1-a and 1-b.
[status] construction [scope] toNat is a total extension outside the polygon. -/
def exponent (m : Lattice 2) : Fin 5 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    ![(m 0 + 1).toNat, (m 0 + m 1 + 1).toNat, (m 1 + 1).toNat,
      (1 - m 0).toNat, (1 - m 1).toNat]

/-- [source] CLS2011 [locator] displayed P-monomials in Example 5.4.5.
[relation] the actual polynomial with those primitive-facet exponents and coefficient one.
[status] construction [scope] variables zero through four denote source x_1 through x_5. -/
def monomial (m : Lattice 2) : MvPolynomial (Fin 5) ℂ := MvPolynomial.monomial (exponent m) 1

/-- [source] CLS2011 [locator] the literal eight monomials in Example 5.4.5.
[relation] the exponent rows encode exactly the source table, including omitted variables as exponent zero.
[status] construction [scope] the order is the same as points. -/
def tableExponent : Fin 8 → (Fin 5 →₀ ℕ) :=
  fun i => Finsupp.equivFunOnFinite.symm
    (![![0, 1, 2, 2, 0], ![1, 2, 2, 1, 0], ![2, 3, 2, 0, 0],
       ![0, 0, 1, 2, 1], ![1, 1, 1, 1, 1], ![2, 2, 1, 0, 1],
       ![1, 0, 0, 1, 2], ![2, 1, 0, 0, 2]] i)

/-- [source] CLS2011 [locator] monomial table in Example 5.4.5.
[relation] the explicit facet exponent formula evaluates to every listed monomial.
[status] proved [scope] this is an exact calculation in the polynomial ring, not a check of the source image. -/
theorem monomial_table (i : Fin 8) :
    monomial (points i) = MvPolynomial.monomial (tableExponent i) 1 := by
  fin_cases i <;> rfl

/-- [source] CLS2011 [locator] the actual normal-fan Cox presentation of Example 5.4.5.
[relation] the five variables correspond to the specified primitive facet normals and all divisor coefficients are one.
[status] definition [scope] uses the existing actual convex-hull polytope data; existence remains separate. -/
structure Presentation where
  polytope : PolytopeDivisors.Data polygon
  index : Fin polytope.rays.count ≃ Fin 5
  ray_formula : ∀ i, polytope.rays.vector i = normals (index i)
  coefficient_formula : ∀ i, polytope.coefficients i = 1

/-- [source] CLS2011 [locator] Example 5.4.5.
[relation] the specified primitive-facet and normal-fan presentation exists for the source polygon.
[status] statement; unproved [scope] no geometric fan data are assumed constructed by the literal table calculation. -/
def presentationStatement : Prop := Nonempty Presentation

/-- [source] CLS2011 [locator] facet variable order in Example 5.4.5.
[relation] the actual polynomial algebra isomorphism renaming the primitive-ray variables by the specified five indices.
[status] construction [scope] preserves coefficients in C. -/
def coordinateEquiv (D : Presentation) : CoxRing.Ring D.polytope.rays ≃ₐ[ℂ] MvPolynomial (Fin 5) ℂ :=
  MvPolynomial.renameEquiv ℂ D.index

/-- [source] CLS2011 [locator] P-homogenization in Example 5.4.5.
[relation] actual polytope Cox monomials are the displayed five-variable expressions after the specified renaming.
[status] statement; unproved [scope] binds the independently specified table to the general Cox construction. -/
def homogenizationFormulaStatement (D : Presentation) : Prop :=
  ∀ m : LatticePoints polygon,
    coordinateEquiv D (PolytopeHomogenization.monomial D.polytope m).val = monomial m.val

/-- [source] CLS2011 [locator] paragraph after Example 5.4.5.
[relation] zero is the unique interior lattice point of the source convex-hull polygon.
[status] statement; unproved [scope] interior is the actual ambient real interior. -/
def uniqueInteriorStatement : Prop := LatticePoints (interior polygon) = {0}

/-- [source] CLS2011 [locator] paragraph after Example 5.4.5.
[relation] among the polygon's monomials, only the zero character gives one divisible by all five variables.
[status] statement; unproved [scope] divisor is the literal product x_1 x_2 x_3 x_4 x_5. -/
def interiorDivisibilityStatement : Prop :=
  ∀ m ∈ LatticePoints polygon,
    (∏ i : Fin 5, MvPolynomial.X i) ∣ monomial m ↔ m = 0

end Toric.FullBook.PentagonHomogenization
