module

public import Toric.FullBook.QuarticGeometry
public import Toric.FullBook.ProjectiveHomogenization

/-! # Five polar monomials and the quartic family of Exercise 5.4.10 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric Toric.CLS.Chapter02 Toric.CLS.Chapter02.Polytopes
open Toric.FullBook.QuarticLattices

namespace Toric.FullBook.QuarticHomogenization

/-- [source] CLS2011 [locator] original simplex in Exercise 5.4.10.
[relation] the primal divisor has class four, and its monomials are degree-four projective homogenizations after translation by (1,1,1).
[status] statement; unproved [scope] uses the actual projective Cox presentation and section-exponent set. -/
def primalStatement (D : ProjectiveCoxPresentation.Data 3) : Prop :=
  Toric.PolytopeSupportStatements.sectionExponents D.rays (fun _ => 1) =
      LatticePoints QuarticGeometry.primal ∧
  D.classEquiv (Toric.ToricClassStatements.coefficientClassMap D.rays (fun _ => 1)) = 4 ∧
  ∀ m : Toric.PolytopeSupportStatements.sectionExponents D.rays (fun _ => 1),
    ProjectiveCoxPresentation.coordinateEquiv 3 D
      (CoxHomogenization.monomial D.rays (fun _ => 1) m).val =
        ProjectiveHomogenization.monomial 3 4 (m.val + fun _ => 1)

/-- [source] CLS2011 [locator] Cox ring in the quartic analogue.
[relation] the actual four-variable polynomial ring.
[status] construction [scope] class grading below retains the coefficient cokernel. -/
abbrev Ring := MvPolynomial (Fin 4) ℂ

instance : DecidableEq ClassGroup := Classical.decEq _

/-- [source] CLS2011 [locator] variable classes in the quartic analogue.
[relation] actual coordinate-divisor classes in the coefficient quotient.
[status] construction [scope] not identified with their ordinary integer degrees. -/
def weight (i : Fin 4) : ClassGroup := classMap (Pi.single i 1)

/-- [source] CLS2011 [locator] common degree of the five polar monomials.
[relation] the class of the sum of all four boundary divisors.
[status] construction [scope] the torsion component is retained. -/
def degree : ClassGroup := classMap (fun _ => 1)

/-- [source] CLS2011 [locator] homogeneous components of the quartic Cox ring.
[relation] actual weighted polynomial submodules for the coefficient-quotient grading.
[status] construction [scope] arbitrary class degrees are allowed. -/
abbrev piece (a : ClassGroup) : Submodule ℂ Ring := MvPolynomial.weightedHomogeneousSubmodule ℂ weight a

/-- [source] CLS2011 [locator] polar homogenization in Exercise 5.4.10.
[relation] the four exponent functions are <v_j,m>+1.
[status] construction [scope] truncation is only a total extension outside the polar. -/
def exponent (m : Lattice 3) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (pairing (v j) m + 1).toNat)

/-- [source] CLS2011 [locator] the five polar monomials in the quartic analogue.
[relation] the actual monomial with the specified four exponents.
[status] construction [scope] coefficient is one. -/
def monomial (m : Lattice 3) : Ring := MvPolynomial.monomial (exponent m) 1

/-- [source] CLS2011 [locator] polar vertex monomials in Exercise 5.4.10.
[relation] the exponent at u_i is four in coordinate i and zero elsewhere.
[status] proved [scope] uses all sixteen exact pairings. -/
theorem exponent_vertex (i : Fin 4) : exponent (u i) = Finsupp.single i 4 := by
  ext j
  by_cases h : i = j
  · subst j; simp [exponent, pairing_formula]
  · simp [exponent, pairing_formula, h, Ne.symm h]

/-- [source] CLS2011 [locator] origin monomial in the quartic analogue.
[relation] every exponent at the origin is one.
[status] proved [scope] literal exponent evaluation. -/
theorem exponent_zero (j : Fin 4) : exponent 0 j = 1 := by simp [exponent, pairing]

/-- [source] CLS2011 [locator] four pure powers in Exercise 5.4.10.
[relation] the actual polar vertex monomials are x_i^4.
[status] proved [scope] exact equality in the polynomial ring. -/
theorem monomial_vertex (i : Fin 4) : monomial (u i) = MvPolynomial.X i ^ 4 := by
  rw [monomial, exponent_vertex, MvPolynomial.X_pow_eq_monomial]

/-- [source] CLS2011 [locator] product monomial in Exercise 5.4.10.
[relation] the actual origin monomial is the product of all four variables.
[status] proved [scope] equality in the same polynomial ring as the pure powers. -/
theorem monomial_zero : monomial 0 = ∏ i : Fin 4, MvPolynomial.X i := by
  have h : Finsupp.indicator (Finset.univ : Finset (Fin 4)) (fun _ _ => (1 : ℕ)) = exponent 0 := by
    ext i; simp [exponent_zero]
  simpa only [monomial, pow_one, h] using
    (MvPolynomial.prod_X_pow (R := ℂ) (fun _ : Fin 4 => 1) Finset.univ).symm

/-- [source] CLS2011 [locator] common Cox degree of the five monomials.
[relation] all five explicit monomials have the actual coefficient class of the polar divisor.
[status] statement; unproved [scope] this is not merely equality of ordinary total degrees. -/
def commonDegreeStatement : Prop :=
  monomial 0 ∈ piece degree ∧ ∀ i : Fin 4, monomial (u i) ∈ piece degree

/-- [source] CLS2011 [locator] actual Cox coordinates in the quartic analogue.
[relation] rename the primitive-ray variables by their prescribed vertex indices.
[status] construction [scope] coefficients in C are preserved. -/
def coordinateEquiv (D : QuarticGeometry.Presentation) : CoxRing.Ring D.polytope.rays ≃ₐ[ℂ] Ring :=
  MvPolynomial.renameEquiv ℂ D.index

/-- [source] CLS2011 [locator] geometric class grading and homogenization in Exercise 5.4.10.
[relation] the actual coefficient class comparison fixes variable weights and actual P-polar monomials have the displayed formulas.
[status] statement; unproved [scope] fixes the coordinate isomorphism and all character inputs. -/
def comparisonStatement (D : QuarticGeometry.Presentation) : Prop :=
  (∃ e : CoxRing.DegreeGroup D.polytope.rays ≃+ ClassGroup,
    ∀ i, e (CoxGrading.weight D.polytope.rays i) = weight (D.index i)) ∧
  ∀ m : LatticePoints QuarticGeometry.dual,
    coordinateEquiv D (PolytopeHomogenization.monomial D.polytope m).val = monomial m.val

/-- [source] CLS2011 [locator] the mirror-family analogue in Exercise 5.4.10.
[relation] the four pure quartic terms plus the product term.
[status] construction [scope] all complex coefficients, including zero, are allowed. -/
def familyPolynomial (c : Fin 4 → ℂ) (t : ℂ) : Ring :=
  (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i ^ 4) +
    MvPolynomial.C t * ∏ i : Fin 4, MvPolynomial.X i

/-- [source] CLS2011 [locator] normalized mirror quartic in the analogue.
[relation] the actual sum of fourth powers plus lambda times the product.
[status] construction [scope] no smoothness or irreducibility assumption is built in. -/
def mirrorPolynomial (t : ℂ) : Ring := familyPolynomial (fun _ => 1) t

/-- [source] CLS2011 [locator] hypersurface in the five-coordinate polar variety.
[relation] the actual hyperplane equation whose pullback is the quartic family.
[status] construction [scope] the last coordinate corresponds to the origin. -/
def linearEquation (c : Fin 4 → ℂ) (t : ℂ) : MvPolynomial (Fin 5) ℂ :=
  (∑ i : Fin 4, MvPolynomial.C (c i) * MvPolynomial.X (i.castAdd 1)) +
    MvPolynomial.C t * MvPolynomial.X (Fin.natAdd 4 (0 : Fin 1))

/-- [source] CLS2011 [locator] hypersurface in the quotient variety, Exercise 5.4.10.
[relation] the actual hyperplane section of the specified projective monomial closure.
[status] construction [scope] this is the classical projective set; scheme comparison remains separate. -/
def hypersurface (c : Fin 4 → ℂ) (t : ℂ) : Set (ProjectivePoint 5) :=
  ProjectiveToric.projectiveMonomialClosure QuarticGeometry.configuration ∩
    projectiveZeroLocus (Ideal.span {linearEquation c t})

/-- [source] CLS2011 [locator] the quartic hypersurface before the finite quotient.
[relation] actual projective zero locus of the four-variable quartic family.
[status] construction [scope] the existing all-representatives zero-locus definition is used. -/
def upstairs (c : Fin 4 → ℂ) (t : ℂ) : Set (ProjectivePoint 4) :=
  projectiveZeroLocus (Ideal.span {familyPolynomial c t})

/-- [source] CLS2011 [locator] quotient hypersurface in Exercise 5.4.10.
[relation] the inverse image of the actual hyperplane section is the actual quartic zero locus.
[status] statement; unproved [scope] retains both the quotient-image and representative-independence obligations. -/
def inverseImageStatement : Prop :=
  ∀ c t, QuarticGeometry.quotientMap ⁻¹' hypersurface c t = upstairs c t

/-- [source] CLS2011 [locator] quartic pullback equation in the analogue.
[relation] the specified power-product substitution pulls the hyperplane equation back to the exact quartic family polynomial.
[status] proved [scope] equality of actual polynomials. -/
theorem pullback_linearEquation (c : Fin 4 → ℂ) (t : ℂ) :
    SimplexQuotient.powerProductPullback 3 (linearEquation c t) = familyPolynomial c t := by
  have hl : SimplexQuotient.powerProductForms 3 (Fin.natAdd 4 (0 : Fin 1)) =
      ∏ i : Fin 4, (MvPolynomial.X i : Ring) := by exact Fin.addCases_right _
  have hv (i : Fin 4) : SimplexQuotient.powerProductForms 3 (i.castAdd 1) =
      (MvPolynomial.X i : Ring) ^ 4 := by exact Fin.addCases_left _
  simp only [SimplexQuotient.powerProductPullback, linearEquation, map_add, map_sum,
    map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, hl, hv, familyPolynomial]
  rfl

/-- [source] CLS2011 [locator] diagonal normalization of the quartic family.
[relation] actual substitution x_i maps to z_i*x_i.
[status] construction [scope] all z_i are units. -/
def rescale (z : Torus ℂ 4) : Ring →ₐ[ℂ] Ring :=
  MvPolynomial.aeval fun i => MvPolynomial.C (z i : ℂ) * MvPolynomial.X i

/-- [source] CLS2011 [locator] diagonal normalization of the quartic family.
[relation] inverse-coordinate substitution yields the actual algebra automorphism.
[status] proved construction [scope] the map and its inverse are prescribed. -/
def rescaleEquiv (z : Torus ℂ 4) : Ring ≃ₐ[ℂ] Ring :=
  AlgEquiv.ofAlgHom (rescale z) (rescale z⁻¹)
    (by ext i; simp [rescale]) (by ext i; simp [rescale])

/-- [source] CLS2011 [locator] diagonal action on the five polar monomials.
[relation] pure powers scale by z_i^4 and the origin monomial scales by the product of z_i.
[status] construction [scope] the last coordinate is the product coordinate of the same quotient map. -/
def targetWeights (z : Torus ℂ 4) : Torus ℂ 5 :=
  fun j => Fin.addCases (motive := fun _ => ℂˣ)
    (fun i : Fin 4 => z i ^ 4) (fun _ : Fin 1 => ∏ i, z i) j

/-- [source] CLS2011 [locator] family of polar-divisor degree in the quartic analogue.
[relation] the displayed family is homogeneous for the actual coefficient-cokernel grading.
[status] statement; unproved [scope] torsion weights are retained. -/
def familyHomogeneousStatement : Prop := ∀ c t, familyPolynomial c t ∈ piece degree

/-- [source] CLS2011 [locator] normalized quartic family in Exercise 5.4.10.
[relation] nonzero pure-term coefficients permit the prescribed fourth-root rescaling to the normalized family.
[status] statement; unproved [scope] uses only a sufficient coefficient hypothesis, without an irreducibility necessity claim. -/
def normalFormStatement : Prop :=
  ∀ (c : Fin 4 → ℂ) (t : ℂ), (∀ i, c i ≠ 0) →
    ∃ (z : Torus ℂ 4) (a : ℂ),
      (∀ i, c i * (z i : ℂ) ^ 4 = 1) ∧ a = t * ∏ i, (z i : ℂ) ∧
      rescaleEquiv z (familyPolynomial c t) = mirrorPolynomial a ∧
      ProjectiveToric.diagonalProjectiveAction (targetWeights z) ''
        hypersurface (fun _ => 1) a = hypersurface c t

end Toric.FullBook.QuarticHomogenization
