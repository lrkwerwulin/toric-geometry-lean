module

public import Toric.FullBook.CoxGrading
public import Toric.DivisorialModuleStatements
public import Lean.Elab.Tactic.Omega

/-! # Divisor homogenization into the actual Cox polynomial grading -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric.FanoMirrorStatements Toric.PolytopeSupportStatements Toric.ToricClassStatements

namespace Toric.FullBook.CoxHomogenization

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)
variable (a : DivisorCoefficients R)

/-- [source] CLS2011 [locator] Proposition 5.4.1 and D-homogenization preceding it.
[relation] the actual nonnegative exponent vector of the divisor-homogenized character.
[status] construction [scope] m belongs to the existing lattice-point set cut out by every ray inequality. -/
def exponent (m : sectionExponents R a) : Fin R.count →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (pairing m.val (R.vector i) + a i).toNat)

/-- [source] CLS2011 [locator] exponent formula in Proposition 5.4.1.
[relation] the constructed natural exponent equals the literal integer pairing plus divisor coefficient.
[status] proved [scope] nonnegativity follows from the actual section-exponent inequalities. -/
theorem exponent_cast (m : sectionExponents R a) (i : Fin R.count) :
    (exponent R a m i : ℤ) = pairing m.val (R.vector i) + a i := by
  change ((pairing m.val (R.vector i) + a i).toNat : ℤ) = _
  exact Int.toNat_of_nonneg (by have h := m.property i; omega)

/-- [source] CLS2011 [locator] Proposition 5.4.1(a).
[relation] the class degree of the homogenized exponent vector is the divisor coefficient class.
[status] proved [scope] uses the actual quotient relation by principal character coefficients. -/
theorem exponent_degree (m : sectionExponents R a) :
    CoxRing.monomialDegree R (exponent R a m) = coefficientClassMap R a := by
  apply (coefficientClassMap_eq_iff R _ _).mpr
  refine ⟨m.val, ?_⟩
  funext i
  change (exponent R a m i : ℤ) - a i = pairing m.val (R.vector i)
  rw [exponent_cast]
  omega

/-- [source] CLS2011 [locator] Proposition 5.4.1(a).
[relation] the D-homogenization is an actual element of the specified homogeneous Cox module.
[status] proved construction [scope] the coefficient of the monomial is one. -/
def monomial (m : sectionExponents R a) : CoxGrading.piece R (coefficientClassMap R a) :=
  ⟨MvPolynomial.monomial (exponent R a m) 1,
    MvPolynomial.isWeightedHomogeneous_monomial (CoxGrading.weight R) (exponent R a m) 1
      ((CoxGrading.monomial_weight R _).trans (exponent_degree R a m))⟩

/-- [source] CLS2011 [locator] Proposition 5.4.1(b), extension from characters by linearity.
[relation] the actual linear map from finitely supported character coefficients to the homogeneous Cox piece.
[status] construction [scope] sends the canonical basis element indexed by m to its prescribed homogenized monomial. -/
def coefficientMap : (sectionExponents R a →₀ ℂ) →ₗ[ℂ] CoxGrading.piece R (coefficientClassMap R a) :=
  Finsupp.linearCombination ℂ (monomial R a)

/-- [source] CLS2011 [locator] Proposition 5.4.1(b).
[relation] the linear extension has the prescribed value on every character coefficient.
[status] proved [scope] includes arbitrary complex coefficients. -/
theorem coefficientMap_single (m : sectionExponents R a) (c : ℂ) :
    coefficientMap R a (Finsupp.single m c) = c • monomial R a m := by
  simp [coefficientMap]

/-- [source] CLS2011 [locator] Proposition 5.4.1(b), Laurent-section model.
[relation] the actual supported Laurent polynomial module maps to the actual homogeneous Cox component.
[status] construction [scope] uses the existing canonical coefficient equivalence for Laurent sections; the geometric section comparison remains separate. -/
def homogenize : DivisorialModuleStatements.sectionModule (k := ℂ) R a →ₗ[ℂ]
    CoxGrading.piece R (coefficientClassMap R a) :=
  (coefficientMap R a).comp (DivisorialModuleStatements.sectionCoefficientEquiv (k := ℂ) R a).toLinearMap

/-- [source] CLS2011 [locator] Proposition 5.4.1(b), algebraic part.
[relation] the prescribed homogenization map is a bijection between the actual Laurent-section module and the homogeneous Cox piece.
[status] statement; unproved [scope] retains the no-torus-factor hypothesis and fixes the map, not just an abstract isomorphism type. -/
def bijectiveStatement : Prop := CoxRing.NoTorusFactor R → Function.Bijective (homogenize R a)

/-- [source] CLS2011 [locator] Proposition 5.4.1(b), algebraic comparison.
[relation] the actual linear equivalence obtained once bijectivity of the prescribed homogenization map is established.
[status] construction [scope] the bijectivity proof is explicit and is not assumed globally. -/
def linearEquiv (h : Function.Bijective (homogenize R a)) :
    DivisorialModuleStatements.sectionModule (k := ℂ) R a ≃ₗ[ℂ]
      CoxGrading.piece R (coefficientClassMap R a) := LinearEquiv.ofBijective (homogenize R a) h

end Toric.FullBook.CoxHomogenization
