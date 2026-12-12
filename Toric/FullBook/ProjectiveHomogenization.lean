module

public import Toric.FullBook.ProjectiveCoxPresentation
public import Toric.FullBook.CoxHomogenization
public import Toric.CLS.Chapter02.Polytopes
public import Mathlib.RingTheory.Localization.Away.Basic

/-! # The specified simplex and projective homogenization in CLS 5.4.2 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric.FanoMirrorStatements Toric.PolytopeSupportStatements
open Toric.CLS.Chapter02.Polytopes
open scoped BigOperators

namespace Toric.FullBook.ProjectiveHomogenization

variable (n : ℕ) (D : ProjectiveCoxPresentation.Data n) (d : ℕ)

/-- [source] CLS2011 [locator] Example 5.4.2, the divisor d D_0.
[relation] the coefficient d is attached to the specified zeroth projective ray and all other coefficients are zero.
[status] construction [scope] uses the existing primitive-ray indexing, rather than choosing a new divisor presentation. -/
def coefficients : DivisorCoefficients D.rays :=
  fun i => if D.index i = 0 then (d : ℤ) else 0

/-- [source] CLS2011 [locator] Example 5.4.2, lattice points of d Delta_n.
[relation] the literal nonnegative integer coordinates whose sum is at most d.
[status] construction [scope] the identification with the convex-hull simplex and divisor inequalities is stated separately. -/
def simplexLattice : Set (Toric.Lattice n) :=
  {m | (∀ i, 0 ≤ m i) ∧ (∑ i, m i) ≤ (d : ℤ)}

/-- [source] CLS2011 [locator] P_(d D_0)=d Delta_n, Example 5.4.2.
[relation] the actual ray-inequality polyhedron equals the dilation of the previously defined convex-hull simplex.
[status] statement; unproved [scope] also permits d=0; the projective Cox presentation has positive dimension. -/
def polyhedronStatement : Prop :=
  coefficientPolyhedron D.rays (coefficients n D d) = dilate (d : ℝ) (standardSimplex n)

/-- [source] CLS2011 [locator] Example 5.4.2, allowed integer exponents.
[relation] the actual section inequalities give precisely the nonnegative coordinate simplex points.
[status] statement; unproved [scope] equality of subsets of the fixed character lattice. -/
def simplexExponentsStatement : Prop :=
  sectionExponents D.rays (coefficients n D d) = simplexLattice n d

/-- [source] CLS2011 [locator] d=[d D_0] at the end of Example 5.4.2.
[relation] the divisor coefficient class is d under the specified class-group generator.
[status] statement; unproved [scope] uses the same class isomorphism as the projective Cox presentation. -/
def classDegreeStatement : Prop :=
  D.classEquiv (Toric.ToricClassStatements.coefficientClassMap D.rays (coefficients n D d)) = (d : ℤ)

/-- [source] CLS2011 [locator] displayed monomial in Example 5.4.2.
[relation] the zeroth exponent is d minus the sum, and the successor exponents are the original character coordinates.
[status] construction [scope] toNat is used only as a total extension; the source domain is simplexLattice. -/
def exponent (m : Toric.Lattice n) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (Fin.cases (((d : ℤ) - ∑ i, m i).toNat) (fun i => (m i).toNat))

/-- [source] CLS2011 [locator] x_0^(d-sum b_i) x_1^b_1 ... x_n^b_n in Example 5.4.2.
[relation] the actual monomial with the prescribed projective exponent vector.
[status] construction [scope] the coefficient is exactly one. -/
def monomial (m : Toric.Lattice n) : MvPolynomial (Fin (n + 1)) ℂ :=
  MvPolynomial.monomial (exponent n d m) 1

/-- [source] CLS2011 [locator] polynomial formula in Example 5.4.2.
[relation] the explicit exponent monomial is the product of the indicated variable powers.
[status] statement; unproved [scope] the identity is polynomial, before any localization. -/
def variableProductStatement : Prop :=
  ∀ m ∈ simplexLattice n d,
    monomial n d m = MvPolynomial.X 0 ^ ((d : ℤ) - ∑ i, m i).toNat *
      ∏ i : Fin n, MvPolynomial.X i.succ ^ (m i).toNat

/-- [source] CLS2011 [locator] Example 5.4.2, specialization of Proposition 5.4.1.
[relation] the existing Cox homogenization becomes the specified projective monomial after the fixed variable renaming.
[status] statement; unproved [scope] the comparison fixes the divisor coefficients, ray enumeration and every input character. -/
def homogenizationFormulaStatement : Prop :=
  ∀ m : sectionExponents D.rays (coefficients n D d),
    ProjectiveCoxPresentation.coordinateEquiv n D
      (CoxHomogenization.monomial D.rays (coefficients n D d) m).val = monomial n d m.val

/-- [source] CLS2011 [locator] the degree assertion at the end of Example 5.4.2.
[relation] the explicit projective monomials lie in the actual standard homogeneous component of degree d.
[status] statement; unproved [scope] degree means the existing total-degree polynomial grading. -/
def degreeStatement : Prop :=
  ∀ m ∈ simplexLattice n d,
    monomial n d m ∈ ProjectiveGeometry.projectiveGrading ℂ n d

/-- [source] CLS2011 [locator] final monomial/lattice-point correspondence in Example 5.4.2.
[relation] every nonnegative exponent vector of total degree d has a unique prescribed simplex preimage.
[status] statement; unproved [scope] the correspondence is the explicit exponent function, not an unspecified bijection. -/
def monomialCorrespondenceStatement : Prop :=
  ∀ e : Fin (n + 1) →₀ ℕ, (∑ i, e i) = d ↔
    ∃! m : simplexLattice n d, exponent n d m.val = e

/-- [source] CLS2011 [locator] the x_0 chart used in Example 5.4.2.
[relation] the actual polynomial localization in which x_0 is invertible.
[status] construction [scope] only x_0 is inverted, not every nonzero polynomial. -/
abbrev ChartZero := Localization.Away (MvPolynomial.X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℂ)

/-- [source] CLS2011 [locator] x_0^d product (x_i/x_0)^b_i in Example 5.4.2.
[relation] the polynomial monomial has the displayed dehomogenization expression in the actual x_0 localization.
[status] statement; unproved [scope] the inverse is the actual localization inverse, and all character coordinates are nonnegative on the source domain. -/
def chartZeroFormulaStatement : Prop :=
  ∀ m ∈ simplexLattice n d,
    algebraMap (MvPolynomial (Fin (n + 1)) ℂ) (ChartZero n) (monomial n d m) =
      (algebraMap (MvPolynomial (Fin (n + 1)) ℂ) (ChartZero n) (MvPolynomial.X 0)) ^ d *
      ∏ i : Fin n,
        (algebraMap (MvPolynomial (Fin (n + 1)) ℂ) (ChartZero n) (MvPolynomial.X i.succ) *
          IsLocalization.Away.invSelf (MvPolynomial.X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℂ)) ^
            (m i).toNat

end Toric.FullBook.ProjectiveHomogenization
