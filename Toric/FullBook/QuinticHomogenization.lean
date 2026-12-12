module

public import Toric.FullBook.QuinticClassGroup
public import Toric.FullBook.QuinticPolytopes
public import Toric.FullBook.ProjectiveHomogenization

/-! # The six P-polar monomials and the quintic mirror polynomial -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric Toric.FullBook.QuinticLattices Toric.FullBook.QuinticClassGroup
open Toric.CLS.Chapter02.Polytopes

namespace Toric.FullBook.QuinticHomogenization

/-- [source] CLS2011 [locator] the opening paragraph of Example 5.4.10.
[relation] the divisor of the primal translated simplex has class five and its monomials are the degree-five simplex homogenizations after the specified lattice translation.
[status] statement; unproved [scope] uses the actual projective Cox presentation and all actual section exponents. -/
def primalHomogenizationStatement (D : ProjectiveCoxPresentation.Data 4) : Prop :=
  Toric.PolytopeSupportStatements.sectionExponents D.rays (fun _ => 1) =
      LatticePoints QuinticPolytopes.primal ∧
  D.classEquiv (Toric.ToricClassStatements.coefficientClassMap D.rays (fun _ => 1)) = 5 ∧
  ∀ m : Toric.PolytopeSupportStatements.sectionExponents D.rays (fun _ => 1),
    ProjectiveCoxPresentation.coordinateEquiv 4 D
      (CoxHomogenization.monomial D.rays (fun _ => 1) m).val =
        ProjectiveHomogenization.monomial 4 5 (m.val + fun _ => 1)

/-- [source] CLS2011 [locator] S^circ=C[y_0,...,y_4], Example 5.4.10.
[relation] the actual polynomial ring on the five specified facet variables.
[status] construction [scope] the grading below uses the actual coefficient cokernel. -/
abbrev Ring := MvPolynomial (Fin 5) ℂ

instance : DecidableEq ClassGroup := Classical.decEq _

/-- [source] CLS2011 [locator] Cl(X_(P^circ)) grading in Example 5.4.10.
[relation] variable degrees are the classes of the five actual coordinate divisors.
[status] construction [scope] torsion is retained in the degree group. -/
def weight (i : Fin 5) : ClassGroup := classMap (Pi.single i 1)

/-- [source] CLS2011 [locator] the common degree of the six monomials in Example 5.4.10.
[relation] the degree is the class of D_0+...+D_4.
[status] construction [scope] this is not identified with ordinary degree five. -/
def degree : ClassGroup := classMap (fun _ => 1)

/-- [source] CLS2011 [locator] homogeneous pieces of S^circ in Example 5.4.10.
[relation] the actual weighted polynomial submodules for the coefficient-cokernel weights.
[status] construction [scope] arbitrary torsion degrees are allowed. -/
abbrev piece (a : ClassGroup) : Submodule ℂ Ring :=
  MvPolynomial.weightedHomogeneousSubmodule ℂ weight a

/-- [source] CLS2011 [locator] exponents <v_j,m>+1 in Example 5.4.10.
[relation] the literal five primitive-facet exponent functions.
[status] construction [scope] toNat extends the formula outside the polar; no outside membership is asserted. -/
def exponent (m : Lattice 4) : Fin 5 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (pairing (v j) m + 1).toNat)

/-- [source] CLS2011 [locator] the six P^circ monomials in Example 5.4.10.
[relation] the actual polynomial monomial with these five exponents.
[status] construction [scope] the coefficient is one. -/
def monomial (m : Lattice 4) : Ring := MvPolynomial.monomial (exponent m) 1

/-- [source] CLS2011 [locator] the origin monomial in Example 5.4.10.
[relation] all five exponents of the origin are one.
[status] proved [scope] literal equality of the exponent functions. -/
theorem exponent_zero (j : Fin 5) : exponent 0 j = 1 := by simp [exponent, pairing]

/-- [source] CLS2011 [locator] the five vertex monomials in Example 5.4.10.
[relation] the exponent vector at u_i has a single exponent five at i.
[status] proved [scope] uses the 25 exact lattice pairings. -/
theorem exponent_vertex (i : Fin 5) : exponent (u i) = Finsupp.single i 5 := by
  ext j
  by_cases h : i = j
  · subst j; simp [exponent, pairing_formula]
  · simp [exponent, pairing_formula, h, Ne.symm h]

/-- [source] CLS2011 [locator] y^(<u_i,D>)=y_i^5 in Example 5.4.10.
[relation] each of the five actual homogenized vertex monomials is the stated fifth power.
[status] proved [scope] equality holds in the actual five-variable polynomial ring. -/
theorem monomial_vertex (i : Fin 5) : monomial (u i) = MvPolynomial.X i ^ 5 := by
  rw [monomial, exponent_vertex, MvPolynomial.X_pow_eq_monomial]

/-- [source] CLS2011 [locator] y^(<0,D>)=y_0...y_4 in Example 5.4.10.
[relation] the actual homogenized origin monomial is the product of all five variables.
[status] proved [scope] equality is in the same polynomial ring as the vertex identities. -/
theorem monomial_zero : monomial 0 = ∏ i : Fin 5, MvPolynomial.X i := by
  have h : Finsupp.indicator (Finset.univ : Finset (Fin 5)) (fun _ _ => (1 : ℕ)) = exponent 0 := by
    ext i
    simp [exponent_zero]
  simpa only [monomial, pow_one, h] using
    (MvPolynomial.prod_X_pow (R := ℂ) (fun _ : Fin 5 => 1) Finset.univ).symm

/-- [source] CLS2011 [locator] one common class degree for the six P^circ monomials.
[relation] all six explicit monomials belong to the actual coefficient-class homogeneous piece.
[status] statement; unproved [scope] the common degree is the actual divisor class, including its torsion component. -/
def commonDegreeStatement : Prop :=
  monomial 0 ∈ piece degree ∧ ∀ i : Fin 5, monomial (u i) ∈ piece degree

/-- [source] CLS2011 [locator] comparison with P^circ homogenization in Example 5.4.10.
[relation] reindex the actual normal-fan Cox variables by the five displayed vertices.
[status] construction [scope] this is the specified coordinate algebra isomorphism. -/
def coordinateEquiv (D : QuinticPolytopes.Presentation) : CoxRing.Ring D.polytope.rays ≃ₐ[ℂ] Ring :=
  MvPolynomial.renameEquiv ℂ D.index

/-- [source] CLS2011 [locator] geometric class-group grading in Example 5.4.10.
[relation] a comparison with the actual Cox coefficient cokernel must preserve every coordinate-divisor class.
[status] statement; unproved [scope] it is fixed on all generators, not merely an abstract isomorphism. -/
def classComparisonStatement (D : QuinticPolytopes.Presentation) : Prop :=
  ∃ e : CoxRing.DegreeGroup D.polytope.rays ≃+ ClassGroup,
    ∀ i, e (CoxGrading.weight D.polytope.rays i) = weight (D.index i)

/-- [source] CLS2011 [locator] the six actual Cox monomials in Example 5.4.10.
[relation] the prescribed coordinate isomorphism identifies actual polytope homogenization with the explicit formulas.
[status] statement; unproved [scope] the lattice-point and primitive-facet comparison is not inferred from matching dimensions. -/
def homogenizationStatement (D : QuinticPolytopes.Presentation) : Prop :=
  ∀ m : LatticePoints QuinticPolytopes.dual,
    coordinateEquiv D (PolytopeHomogenization.monomial D.polytope m).val = monomial m.val

/-- [source] CLS2011 [locator] the hypersurface equation after Example 5.4.10.
[relation] the actual five pure quintic terms plus the product term with arbitrary complex coefficients.
[status] construction [scope] zero coefficients are allowed in the polynomial definition. -/
def familyPolynomial (c : Fin 5 → ℂ) (t : ℂ) : Ring :=
  (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i ^ 5) +
    MvPolynomial.C t * ∏ i : Fin 5, MvPolynomial.X i

/-- [source] CLS2011 [locator] the quintic mirror family following Example 5.4.10.
[relation] the actual normalized polynomial sum y_i^5 plus lambda times their product.
[status] construction [scope] no irreducibility or smoothness is assumed. -/
def mirrorPolynomial (t : ℂ) : Ring := familyPolynomial (fun _ => 1) t

/-- [source] CLS2011 [locator] common P^circ degree of the hypersurface equation.
[relation] every polynomial in the displayed family is homogeneous for the actual torsion-containing class grading.
[status] statement; unproved [scope] this is the algebraic homogeneity assertion, not a scheme descent theorem. -/
def familyHomogeneousStatement : Prop :=
  ∀ c t, familyPolynomial c t ∈ piece degree

end Toric.FullBook.QuinticHomogenization
