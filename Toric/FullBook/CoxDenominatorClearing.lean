module

public import Toric.FullBook.CoxLaurent

/-! # Literal Laurent denominator clearing and divisor homogenization -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric Toric.FanoMirrorStatements Toric.PolytopeSupportStatements
open Toric.ToricClassStatements

namespace Toric.FullBook.CoxDenominatorClearing

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)
variable (a : DivisorCoefficients R)

/-- [source] CLS2011 [locator] product x_rho^(a_rho), Exercise 5.4.8(b).
[relation] the actual Laurent monomial with divisor coefficients as exponents.
[status] construction [scope] it is allowed to have negative powers. -/
def factor : CoxLaurent.Ring R := chi a

/-- [source] CLS2011 [locator] clearing denominators in Exercise 5.4.8(b).
[relation] the prescribed factor multiplies the actual pulled-back character.
[status] construction [scope] only a section exponent will be asserted to give a polynomial. -/
def cleared (m : Lattice n) : CoxLaurent.Ring R := factor R a * CoxLaurent.characterPullback R (chi m)

/-- [source] CLS2011 [locator] Exercise 5.4.8(b),(c).
[relation] the product has exactly the integer exponent vector of the existing divisor homogenization.
[status] proved [scope] the section inequalities justify natural exponents without truncating negative values. -/
theorem cleared_eq_homogenization (m : sectionExponents R a) :
    cleared R a m.val = CoxLaurent.polynomialInclusion R (CoxHomogenization.monomial R a m).val := by
  change chi a * CoxLaurent.characterPullback R (chi m.val) =
    CoxLaurent.polynomialInclusion R (MvPolynomial.monomial (CoxHomogenization.exponent R a m) 1)
  rw [CoxLaurent.characterPullback_chi, ← chi_add, CoxLaurent.polynomialInclusion_monomial]
  congr 1
  ext i
  change a i + principalCoefficients R m.val i = (CoxHomogenization.exponent R a m i : ℤ)
  rw [CoxHomogenization.exponent_cast]
  simp [principalCoefficients, add_comm]

/-- [source] CLS2011 [locator] obtaining a monomial in S, Exercise 5.4.8(b).
[relation] the literal denominator-cleared character belongs to the image of the actual polynomial ring.
[status] proved [scope] an explicit polynomial preimage is the previously constructed homogenized monomial. -/
theorem cleared_is_polynomial (m : sectionExponents R a) :
    cleared R a m.val ∈ (CoxLaurent.polynomialInclusion R).range := by
  exact ⟨(CoxHomogenization.monomial R a m).val, (cleared_eq_homogenization R a m).symm⟩

/-- [source] CLS2011 [locator] identifying the monomial obtained in Exercise 5.4.8(c).
[relation] the homogenized polynomial is the unique polynomial whose Laurent image is the prescribed cleared character.
[status] proved [scope] uses the actual injective polynomial inclusion, so uniqueness is not only up to a scalar. -/
theorem unique_polynomial (m : sectionExponents R a) (p : CoxRing.Ring R) :
    CoxLaurent.polynomialInclusion R p = cleared R a m.val ↔
      p = (CoxHomogenization.monomial R a m).val := by
  rw [cleared_eq_homogenization]
  exact (CoxLaurent.polynomialInclusion_injective R).eq_iff

end Toric.FullBook.CoxDenominatorClearing
