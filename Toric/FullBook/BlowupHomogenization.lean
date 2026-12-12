module

public import Toric.FullBook.CoxHomogenization

/-! # The explicit algebraic homogenization in CLS Example 5.4.4

The fan and grading data below are specified independently. Their geometric
identification with the blowup of A^2 at the origin is a separate obligation;
this module does not use the name of the blowup as a substitute for that
construction.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric.FanoMirrorStatements Toric.PolytopeSupportStatements

namespace Toric.FullBook.BlowupHomogenization

/-- [source] CLS2011 [locator] Examples 5.1.16, 5.2.3 and 5.4.4.
[relation] the ordered primitive ray vectors (1,1), (1,0), (0,1), corresponding to t,x,y.
[status] construction [scope] the coordinate lattice basis is fixed. -/
def ray : Fin 3 → Toric.Lattice 2 := ![![1, 1], ![1, 0], ![0, 1]]

/-- [source] CLS2011 [locator] the subdivision fan used in Example 5.4.4.
[relation] all faces of the two cones generated respectively by {u_0,u_1} and {u_0,u_2}.
[status] construction [scope] finite generator subsets include the empty subset. -/
def cones : Set (Toric.Cone 2) :=
  {C | ∃ I : Finset (Fin 3), (I ⊆ {0, 1} ∨ I ⊆ {0, 2}) ∧
    C = Toric.coneOf (fun i : I => ray i.val)}

/-- [source] CLS2011 [locator] degrees in Example 5.2.3, reused in 5.4.4.
[relation] t has degree -1 and x,y have degree 1.
[status] construction [scope] the grading takes values in the actual integer group. -/
def weight : Fin 3 → ℤ := ![-1, 1, 1]

/-- [source] CLS2011 [locator] the fan and coefficient-class presentation in Example 5.4.4.
[relation] actual fan and rays with the prescribed combinatorics and coefficient-class grading.
[status] definition [scope] identifying its glued scheme with a Rees-algebra blowup is not part of this algebraic data. -/
structure Data where
  fan : FiniteRationalFan 2
  cones_eq : (fan.cones : Set (Toric.Cone 2)) = cones
  rays : RayEnumeration fan
  index : Fin rays.count ≃ Fin 3
  ray_formula : ∀ i, rays.vector i = ray (index i)
  noTorus : CoxRing.NoTorusFactor rays
  classEquiv : CoxRing.DegreeGroup rays ≃+ ℤ
  class_variable : ∀ i, classEquiv (CoxGrading.weight rays i) = weight (index i)

/-- [source] CLS2011 [locator] ray presentation used in Example 5.4.4.
[relation] the specified fan and coefficient-class data exist.
[status] statement; unproved [scope] this is not the separate assertion that its glued scheme is the geometric blowup. -/
def existenceStatement : Prop := Nonempty Data

variable (D : Data)

/-- [source] CLS2011 [locator] S=C[t,x,y], Example 5.4.4.
[relation] the actual coordinate renaming from the specified ray variables to t,x,y.
[status] construction [scope] t,x,y have indices zero, one, two. -/
def coordinateEquiv : CoxRing.Ring D.rays ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.renameEquiv ℂ D.index

/-- [source] CLS2011 [locator] P_0 is the first quadrant, Example 5.4.4.
[relation] the actual coefficient polyhedron of the zero divisor is the first quadrant.
[status] statement; unproved [scope] this is an equality of real sets. -/
def quadrantStatement : Prop :=
  coefficientPolyhedron D.rays 0 = {m | 0 ≤ m 0 ∧ 0 ≤ m 1}

/-- [source] CLS2011 [locator] allowed lattice exponents in Example 5.4.4.
[relation] the integer character exponents in the first quadrant.
[status] construction [scope] no boundedness assumption is imposed. -/
def quadrantLattice : Set (Toric.Lattice 2) := {m | 0 ≤ m 0 ∧ 0 ≤ m 1}

/-- [source] CLS2011 [locator] t^(a+b) x^a y^b, Example 5.4.4.
[relation] the exact three exponents of the homogenized character.
[status] construction [scope] toNat is a total extension outside the first quadrant. -/
def exponent (m : Toric.Lattice 2) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![(m 0 + m 1).toNat, (m 0).toNat, (m 1).toNat]

/-- [source] CLS2011 [locator] displayed homogenized monomial in Example 5.4.4.
[relation] the actual polynomial monomial with the specified exponent vector.
[status] construction [scope] coefficient one in C[t,x,y]. -/
def monomial (m : Toric.Lattice 2) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.monomial (exponent m) 1

/-- [source] CLS2011 [locator] Example 5.4.4, use of the zero divisor.
[relation] the existing Cox homogenization for the zero coefficient vector is the specified monomial.
[status] statement; unproved [scope] the equality uses the actual ray-variable renaming. -/
def homogenizationFormulaStatement : Prop :=
  ∀ m : sectionExponents D.rays 0,
    coordinateEquiv D (CoxHomogenization.monomial D.rays 0 m).val = monomial m.val

/-- [source] CLS2011 [locator] t^(a+b)x^ay^b=(tx)^a(ty)^b, Example 5.4.4.
[relation] the exact factorization of the homogenized monomial through tx and ty.
[status] statement; unproved [scope] the original character coordinates are nonnegative. -/
def factorizationStatement : Prop :=
  ∀ m ∈ quadrantLattice,
    monomial m = ((MvPolynomial.X 0 * MvPolynomial.X 1) ^ (m 0).toNat) *
      ((MvPolynomial.X 0 * MvPolynomial.X 2) ^ (m 1).toNat)

/-- [source] CLS2011 [locator] polynomial homogenization in Example 5.4.4.
[relation] the actual algebra map t_1 maps to tx and t_2 maps to ty.
[status] construction [scope] the source and target coefficient fields are preserved. -/
def polynomialMap : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 2]

/-- [source] CLS2011 [locator] the cubic t_1^3-t_2^2 in Example 5.4.4.
[relation] the displayed affine plane polynomial before homogenization.
[status] construction [scope] this is the cusp polynomial, with source variables indexed zero and one. -/
def cusp : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 ^ 2

/-- [source] CLS2011 [locator] (tx)^3-(ty)^2 in Example 5.4.4.
[relation] the actual algebra map sends the cusp polynomial to the displayed homogeneous equation.
[status] proved [scope] this computes the polynomial; the geometry of the proper transform is a separate assertion. -/
theorem polynomialMap_cusp :
    polynomialMap cusp = (MvPolynomial.X 0 * MvPolynomial.X 1) ^ 3 -
      (MvPolynomial.X 0 * MvPolynomial.X 2) ^ 2 := by
  simp [polynomialMap, cusp]

/-- [source] CLS2011 [locator] degree zero for D=0 in Example 5.4.4.
[relation] each first-quadrant monomial has weight zero under (-1,1,1).
[status] statement; unproved [scope] the two summands in the cusp image both have this same degree. -/
def degreeZeroStatement : Prop :=
  ∀ m ∈ quadrantLattice, monomial m ∈ MvPolynomial.weightedHomogeneousSubmodule ℂ weight 0

end Toric.FullBook.BlowupHomogenization
