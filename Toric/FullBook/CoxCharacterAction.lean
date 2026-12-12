module

public import Toric.FullBook.CoxGrading
public import Toric.FullBook.DiagonalSchemeAction

/-! # The contragredient character action on the Cox polynomial ring -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric.FanoMirrorStatements Toric.ToricClassStatements

namespace Toric.FullBook.CoxCharacterAction

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)

/-- [source] CLS2011 [locator] Exercise 5.3.1 and the class grading in section 5.1.
[relation] the actual quotient degree homomorphism of ray coefficients.
[status] construction [scope] this is the existing coefficient cokernel map, not a replacement degree group. -/
abbrev degreeMap : (Fin R.count → ℤ) →+ CoxRing.DegreeGroup R := coefficientClassMap R

/-- [source] CLS2011 [locator] Exercise 5.3.1.
[relation] evaluation of a character at an actual class degree.
[status] construction [scope] values are complex units, including for torsion degrees. -/
def character (g : CoxRing.QuotientGroup R) (a : CoxRing.DegreeGroup R) : ℂˣ :=
  g (Multiplicative.ofAdd a)

/-- [source] CLS2011 [locator] Exercise 5.3.1, induced action on functions.
[relation] the actual algebra-automorphism action sends a function p to p composed with the inverse point action.
[status] construction [scope] reuses the proved diagonal polynomial-action group laws. -/
def action : InvariantAlgebra.AlgebraAction (k := ℂ) (A := CoxRing.Ring R) (G := CoxRing.QuotientGroup R) :=
  DiagonalSchemeAction.polynomialAction (degreeMap R)

/-- [source] CLS2011 [locator] Exercise 5.3.1(a).
[relation] the action on a variable uses the inverse character of its class degree.
[status] proved [scope] explicitly fixes the inverse convention. -/
theorem action_X (g : CoxRing.QuotientGroup R) (i : Fin R.count) :
    action R g (MvPolynomial.X i) =
      MvPolynomial.C (((character R g (CoxGrading.weight R i))⁻¹ : ℂˣ) : ℂ) * MvPolynomial.X i := by
  simp [action, DiagonalSchemeAction.polynomialAction, DiagonalSchemeAction.rescaleEquiv,
    DiagonalSchemeAction.rescale, DiagonalGIT.coordinateWeight, degreeMap, CoxGrading.weight, character]

/-- [source] CLS2011 [locator] point action underlying Exercise 5.3.1.
[relation] the old Cox coordinate character agrees with the class degree of the corresponding variable.
[status] proved [scope] compares the original monomial-degree definition with the same quotient coefficient map. -/
theorem coordinate_character (g : CoxRing.QuotientGroup R) (i : Fin R.count) :
    CoxRing.quotientCoordinates R g i = character R g (CoxGrading.weight R i) := by
  unfold CoxRing.quotientCoordinates CoxRing.monomialDegree character CoxGrading.weight
  congr 2
  apply congrArg (coefficientClassMap R)
  funext j
  simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

/-- [source] CLS2011 [locator] induced function action in Exercise 5.3.1.
[relation] polynomial evaluation after acting agrees with evaluation at the inverse-transformed point.
[status] proved [scope] uses the existing point action and all polynomials. -/
theorem eval_action (g : CoxRing.QuotientGroup R) (p : Fin R.count → ℂ) (s : CoxRing.Ring R) :
    MvPolynomial.eval p (action R g s) = MvPolynomial.eval (CoxRing.diagonalAction R g⁻¹ p) s := by
  rw [show CoxRing.diagonalAction R g⁻¹ p = DiagonalGIT.act (degreeMap R) g⁻¹ p by
    funext i
    simp only [CoxRing.diagonalAction, DiagonalGIT.act, DiagonalGIT.coordinateWeight,
      coordinate_character, character, CoxGrading.weight, degreeMap]]
  exact DiagonalSchemeAction.eval_rescale (degreeMap R) g⁻¹ p s

/-- [source] CLS2011 [locator] Exercise 5.3.1(a).
[relation] the actual monomial is an eigenvector of inverse character equal to its actual class degree.
[status] statement; unproved [scope] arbitrary exponent vectors and coefficients, including the zero coefficient. -/
def monomialStatement : Prop :=
  ∀ (g : CoxRing.QuotientGroup R) (a : Fin R.count →₀ ℕ) (c : ℂ),
    action R g (MvPolynomial.monomial a c) =
      ((character R g (CoxRing.monomialDegree R a))⁻¹ : ℂˣ) • MvPolynomial.monomial a c

/-- [source] CLS2011 [locator] homogeneous-polynomial consequence of Exercise 5.3.1(a).
[relation] every class-homogeneous polynomial transforms by the same inverse character.
[status] statement; unproved [scope] includes zero and arbitrary degrees in the actual coefficient cokernel. -/
def homogeneousEigenStatement : Prop :=
  ∀ (a : CoxRing.DegreeGroup R) (s : CoxRing.Ring R), s ∈ CoxGrading.piece R a →
    ∀ g : CoxRing.QuotientGroup R, action R g s = ((character R g a)⁻¹ : ℂˣ) • s

/-- [source] CLS2011 [locator] character separation used in Exercise 5.3.1(b).
[relation] every nonzero class is detected by an actual complex-valued unit character.
[status] statement; unproved [scope] covers torsion and non-torsion degrees rather than only a free class group. -/
def characterSeparationStatement : Prop :=
  ∀ a : CoxRing.DegreeGroup R, a ≠ 0 → ∃ g : CoxRing.QuotientGroup R, character R g a ≠ 1

/-- [source] CLS2011 [locator] Exercise 5.3.1(b), S^G=S_0.
[relation] the actual fixed subalgebra and actual degree-zero polynomial submodule have the same carrier.
[status] statement; unproved [scope] both carry their inherited operations in the same polynomial ring. -/
def fixedEqualsZeroStatement : Prop :=
  (InvariantAlgebra.fixedAlgebra (action R) : Set (CoxRing.Ring R)) = (CoxGrading.piece R 0 : Set (CoxRing.Ring R))

end Toric.FullBook.CoxCharacterAction
