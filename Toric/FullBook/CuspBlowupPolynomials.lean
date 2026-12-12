module

public import Toric.FullBook.PlaneOriginBlowup

/-! # Exact total and strict-transform polynomials for the cusp -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Toric.FullBook.CuspBlowupPolynomials

/-- [source] CLS2011 [locator] Example 5.2.11, affine plane coordinates.
[relation] the same two-variable coordinate ring used for the actual origin blowup.
[status] construction [scope] local variable names are explained at each chart formula. -/
abbrev Ring := PlaneOriginBlowup.CoordinateRing

/-- [source] CLS2011 [locator] Example 5.2.11, f(x,y)=x^3-y^2.
[relation] the actual source cusp polynomial.
[status] construction [scope] reuses the polynomial already used in homogenization. -/
abbrev cusp : Ring := BlowupHomogenization.cusp

/-- [source] CLS2011 [locator] Example 5.2.11, chart with z_2=z_1*v.
[relation] the actual polynomial pullback through the first blowup chart map.
[status] construction [scope] local coordinates are (z_1,v). -/
def firstTotal : Ring := PlaneOriginBlowup.firstCoordinates cusp

/-- [source] CLS2011 [locator] Example 5.2.11, proper transform t-y^2.
[relation] the specified polynomial z_1-v^2 after removing the exceptional factor.
[status] construction [scope] its identification with the geometric strict transform is separate. -/
def firstStrict : Ring := MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2

/-- [source] CLS2011 [locator] Example 5.2.11, chart with z_1=u*z_2.
[relation] the actual polynomial pullback through the second blowup chart map.
[status] construction [scope] local coordinates are (u,z_2). -/
def secondTotal : Ring := PlaneOriginBlowup.secondCoordinates cusp

/-- [source] CLS2011 [locator] Example 5.2.11, proper transform t*x^3-1.
[relation] the specified polynomial u^3*z_2-1 after removing the exceptional factor.
[status] construction [scope] the order is (u,z_2), so the source order (t,x) is reversed. -/
def secondStrict : Ring := MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 - 1

/-- [source] CLS2011 [locator] the first local factorization in Example 5.2.11, expressed in (z_1,v).
[relation] the total transform has the square of the exceptional coordinate as a factor.
[status] proved [scope] this is a polynomial identity, not yet the geometric saturation theorem. -/
theorem firstTotal_factor : firstTotal = MvPolynomial.X 0 ^ 2 * firstStrict := by
  simp [firstTotal, PlaneOriginBlowup.firstCoordinates, cusp, BlowupHomogenization.cusp,
    firstStrict, mul_sub, pow_succ, mul_assoc, mul_comm, mul_left_comm]

/-- [source] CLS2011 [locator] the second local factorization in Example 5.2.11, expressed in (u,z_2).
[relation] the total transform has the square of the second exceptional coordinate as a factor.
[status] proved [scope] source and local coordinates are explicitly distinguished. -/
theorem secondTotal_factor : secondTotal = MvPolynomial.X 1 ^ 2 * secondStrict := by
  simp [secondTotal, PlaneOriginBlowup.secondCoordinates, cusp, BlowupHomogenization.cusp,
    secondStrict, mul_sub, pow_succ, mul_assoc, mul_comm, mul_left_comm]

/-- [source] CLS2011 [locator] homogeneous proper transform t*x^3-y^2 in Example 5.2.11.
[relation] the literal polynomial in the three Cox variables t,x,y.
[status] construction [scope] it differs from the total transform by the exceptional factor t^2. -/
def homogeneousStrict : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 - MvPolynomial.X 2 ^ 2

/-- [source] CLS2011 [locator] homogeneous factorization in Example 5.2.11.
[relation] the actual homogenization of the cusp equals t^2 times the specified strict polynomial.
[status] proved [scope] no exceptional component is silently erased from the total transform. -/
theorem homogeneousTotal_factor :
    BlowupHomogenization.polynomialMap cusp = MvPolynomial.X 0 ^ 2 * homogeneousStrict := by
  rw [show cusp = BlowupHomogenization.cusp from rfl, BlowupHomogenization.polynomialMap_cusp]
  simp [homogeneousStrict, mul_sub, pow_succ, mul_assoc, mul_comm, mul_left_comm]

/-- [source] CLS2011 [locator] setting x=1 in the last paragraph of Example 5.2.11.
[relation] the actual substitution homomorphism (t,x,y) maps to (t,1,y).
[status] construction [scope] the remaining chart variables have indices zero and one. -/
def setXOne : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Ring :=
  MvPolynomial.aeval ![MvPolynomial.X 0, 1, MvPolynomial.X 1]

/-- [source] CLS2011 [locator] setting y=1 in the last paragraph of Example 5.2.11.
[relation] the actual substitution homomorphism (t,x,y) maps to (t,x,1).
[status] construction [scope] preserves the source's (t,x) variable order. -/
def setYOne : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Ring :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 1]

/-- [source] CLS2011 [locator] the local equation on U_sigma2 in Example 5.2.11.
[relation] setting the Cox variable x to one gives t-y^2.
[status] proved [scope] exact polynomial evaluation. -/
theorem setXOne_strict : setXOne homogeneousStrict = firstStrict := by
  simp [setXOne, homogeneousStrict, firstStrict]

/-- [source] CLS2011 [locator] the local equation on U_sigma1 in Example 5.2.11.
[relation] setting the Cox variable y to one gives t*x^3-1 in source coordinate order.
[status] proved [scope] does not confuse this order with the (u,z_2) order of secondStrict. -/
theorem setYOne_strict :
    setYOne homogeneousStrict = MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 - 1 := by
  simp [setYOne, homogeneousStrict]

/-- [source] CLS2011 [locator] degree of the homogeneous proper transform in Example 5.2.11.
[relation] the total transform has Cox degree zero and the strict polynomial has Cox degree two.
[status] statement; unproved [scope] the weights are exactly (-1,1,1). -/
def degreeStatement : Prop :=
  BlowupHomogenization.polynomialMap cusp ∈
      MvPolynomial.weightedHomogeneousSubmodule ℂ BlowupHomogenization.weight 0 ∧
    homogeneousStrict ∈ MvPolynomial.weightedHomogeneousSubmodule ℂ BlowupHomogenization.weight 2

/-- [source] CLS2011 [locator] smooth first chart of the proper transform, Example 5.2.11.
[relation] the exact polynomial parametrization z_1=s^2 and v=s.
[status] construction [scope] its kernel comparison is a separate target. -/
def firstParametrization : Ring →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval ![Polynomial.X ^ 2, Polynomial.X]

/-- [source] CLS2011 [locator] first chart of the proper transform, Example 5.2.11.
[relation] the kernel is precisely (z_1-v^2), and the parametrization is surjective.
[status] statement; unproved [scope] fixes the actual map, not an abstract dimension comparison. -/
def firstParametrizationStatement : Prop :=
  RingHom.ker firstParametrization.toRingHom = Ideal.span {firstStrict} ∧
    Function.Surjective firstParametrization

/-- [source] CLS2011 [locator] second chart of the proper transform, Example 5.2.11.
[relation] the exact Laurent parametrization u=s and z_2=s^(-3).
[status] construction [scope] Laurent exponents belong to the actual integer group. -/
def secondParametrization : Ring →ₐ[ℂ] AddMonoidAlgebra ℂ ℤ :=
  MvPolynomial.aeval ![AddMonoidAlgebra.single 1 1, AddMonoidAlgebra.single (-3) 1]

/-- [source] CLS2011 [locator] second chart of the proper transform, Example 5.2.11.
[relation] the actual Laurent parametrization identifies the chart ring with the one-variable Laurent ring.
[status] statement; unproved [scope] the specified kernel is (u^3*z_2-1). -/
def secondParametrizationStatement : Prop :=
  RingHom.ker secondParametrization.toRingHom = Ideal.span {secondStrict} ∧
    Function.Surjective secondParametrization

end Toric.FullBook.CuspBlowupPolynomials
