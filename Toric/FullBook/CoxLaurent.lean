module

public import Toric.FullBook.CoxHomogenization
public import Toric.Torus

/-! # Polynomial and character maps into the Cox Laurent ring -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric Toric.FanoMirrorStatements Toric.PolytopeSupportStatements
open Toric.ToricClassStatements

namespace Toric.FullBook.CoxLaurent

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)

/-- [source] CLS2011 [locator] Laurent monomials in the x_rho, Exercise 5.4.8.
[relation] the actual complex group algebra of the ray-coordinate exponent lattice.
[status] construction [scope] negative exponents are allowed, including negative divisor coefficients. -/
abbrev Ring := AddMonoidAlgebra ℂ (Lattice R.count)

/-- [source] CLS2011 [locator] polynomial monomials inside the Laurent ring, Exercise 5.4.8(b).
[relation] cast every nonnegative exponent to the same integer exponent.
[status] construction [scope] no shift or quotient of exponent vectors is performed. -/
def exponentCast : (Fin R.count →₀ ℕ) →+ Lattice R.count where
  toFun e i := (e i : ℤ)
  map_zero' := by ext i; simp
  map_add' e f := by ext i; simp

/-- [source] CLS2011 [locator] S inside the ray Laurent ring in Exercise 5.4.8.
[relation] the actual monomial algebra map induced by natural-to-integer exponent inclusion.
[status] construction [scope] source is the existing Cox polynomial ring. -/
def polynomialInclusion : CoxRing.Ring R →ₐ[ℂ] Ring R := algebraMapOf (exponentCast R)

/-- [source] CLS2011 [locator] the Laurent interpretation of a polynomial monomial.
[relation] a coefficient-one polynomial monomial keeps its exact exponent vector.
[status] proved [scope] equality in the actual group algebra. -/
theorem polynomialInclusion_monomial (e : Fin R.count →₀ ℕ) :
    polynomialInclusion R (MvPolynomial.monomial e 1) = chi (exponentCast R e) :=
  algebraMapOf_chi (exponentCast R) e

/-- [source] CLS2011 [locator] S as a polynomial subring in Exercise 5.4.8.
[relation] the specified polynomial map into the Laurent ring is injective.
[status] proved [scope] follows from injectivity of the literal exponent inclusion. -/
theorem polynomialInclusion_injective : Function.Injective (polynomialInclusion R) := by
  apply algebraMapOf_injective
  intro e f h
  ext i
  have hi : (e i : ℤ) = (f i : ℤ) := congrFun h i
  exact_mod_cast hi

/-- [source] CLS2011 [locator] t^m as a Laurent monomial in x_rho, Exercise 5.4.8(a),(b).
[relation] the actual character-algebra map induced by all ray pairings.
[status] construction [scope] the map is fixed by the existing principal-coefficient homomorphism. -/
def characterPullback : AddMonoidAlgebra ℂ (Lattice n) →ₐ[ℂ] Ring R :=
  algebraMapOf (principalCoefficientHom R)

/-- [source] CLS2011 [locator] substitution of t^m in Exercise 5.4.8(b).
[relation] the Laurent character maps to the vector of actual ray pairings.
[status] proved [scope] applies to all positive and negative character exponents. -/
theorem characterPullback_chi (m : Lattice n) :
    characterPullback R (chi m) = chi (principalCoefficients R m) :=
  algebraMapOf_chi (principalCoefficientHom R) m

/-- [source] CLS2011 [locator] torus substitution in Exercise 5.4.8(a).
[relation] the jth torus coordinate is the product of x_rho raised to the jth ray coordinate.
[status] construction [scope] this is an actual homomorphism of complex-point tori. -/
def torusMap : Torus ℂ R.count →* Torus ℂ n where
  toFun p j := ∏ i, p i ^ (R.vector i j)
  map_one' := by ext j; simp
  map_mul' p q := by ext j; simp [mul_zpow, Finset.prod_mul_distrib]

/-- [source] CLS2011 [locator] the coordinate-basis pairings in Exercise 5.4.8(a).
[relation] pairing with the jth basis vector extracts the jth ray coordinate.
[status] proved [scope] uses the standard basis of the fixed coordinate lattice. -/
theorem basis_pairing (j : Fin n) (i : Fin R.count) :
    principalCoefficients R (Pi.single j 1) i = R.vector i j := by
  classical
  simp [principalCoefficients, pairing, Pi.single_apply, ite_mul]

/-- [source] CLS2011 [locator] t_j=product x_rho^(<e_j,u_rho>), Exercise 5.4.8(a).
[relation] the actual torus substitution equals evaluation of the pulled-back basis character.
[status] proved [scope] every coordinate and every point of the ray torus is included. -/
theorem basis_coordinate (p : Torus ℂ R.count) (j : Fin n) :
    torusMap R p j = character (principalCoefficients R (Pi.single j 1)) p := by
  simp only [torusMap, MonoidHom.coe_mk, OneHom.coe_mk, character_apply, basis_pairing]

/-- [source] CLS2011 [locator] all character monomials under the same substitution.
[relation] evaluating a pulled-back character equals evaluating the original character on the torus image.
[status] statement; unproved [scope] the two fixed maps are compared, rather than choosing an unspecified torus identification. -/
def characterCompatibilityStatement : Prop :=
  ∀ (p : Torus ℂ R.count) (m : Lattice n),
    character (principalCoefficients R m) p = character m (torusMap R p)

end Toric.FullBook.CoxLaurent
