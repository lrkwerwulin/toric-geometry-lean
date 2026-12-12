module

public import Toric.FullBook.CurveIntersections
public import Toric.FullBook.WeilDivisors

/-! # Rational Cartier multiples and the literal rational intersection formula -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry
open Toric.CartierDivisorStatements Toric.CartierWeilStatements
open Toric.PrincipalDivisorStatements

namespace Toric.FullBook.RationalCurveIntersections

variable (X : CompleteCurves.Ambient)
local instance : IsIntegral X.scheme := X.integral
local instance : IsLocallyNoetherian X.scheme := CompleteCurves.locallyNoetherian X

/-- [source] CLS2011 [locator] Q-Cartier divisors preceding equation (6.3.1).
[relation] a strictly positive integer multiple of the ORIGINAL actual Weil divisor is locally principal.
[status] definition [scope] uses the existing actual Weil group and local rational equations; the zero multiple is excluded. -/
def IsQCartier (D : AlgebraicCycle.weilDivisors X.scheme ℤ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ WeilDivisors.IsCartier X.scheme (m • D)

/-- [source] CLS2011 [locator] the Cartier multiple ell D in equation (6.3.1).
[relation] an actual Cartier divisor has exactly the multiplied original Weil coefficients at EVERY original scheme point.
[status] structure definition [scope] no proposed intersection value or unrelated representative is part of the witness. -/
structure CartierMultiple (D : AlgebraicCycle.weilDivisors X.scheme ℤ) where
  multiplier : ℕ
  positive : 0 < multiplier
  divisor : CartierDivisor X.scheme
  coefficients : ∀ x : X.scheme,
    cartierCoefficient X.scheme divisor x = (multiplier : ℤ) * D.val x

/-- [source] CLS2011 [locator] the use of a Cartier multiple in equation (6.3.1).
[relation] every source Q-Cartier divisor admits an ACTUAL Cartier lift with all its prescribed Weil coefficients.
[status] statement; unproved [scope] representative existence is a conclusion, not assumed silently from a second Cartier model. -/
def liftExistenceStatement : Prop := ∀ D : AlgebraicCycle.weilDivisors X.scheme ℤ,
  IsQCartier X D → Nonempty (CartierMultiple X D)

variable (C : CompleteCurves.Curve X) (N : CompleteCurves.Normalization X C)

/-- [source] CLS2011 [locator] equation (6.3.1).
[relation] the rational number is the already DEFINED integer intersection of the actual Cartier lift divided by its positive multiplier.
[status] construction [scope] neither the numerator nor the denominator is an arbitrary supplied numerical pairing. -/
def number (D : AlgebraicCycle.weilDivisors X.scheme ℤ) (W : CartierMultiple X D) : ℚ :=
  (CurveIntersections.number X C N W.divisor : ℚ) / (W.multiplier : ℚ)

/-- [source] CLS2011 [locator] well-definedness after (6.3.1), Exercise 6.3.1.
[relation] ALL actual positive Cartier multiples of the SAME original Weil divisor give the same rational intersection.
[status] statement; unproved [scope] compares both different positive multiples and different exact Cartier lifts. -/
def wellDefinedStatement : Prop := ∀ (D : AlgebraicCycle.weilDivisors X.scheme ℤ)
  (W V : CartierMultiple X D), number X C N D W = number X C N D V

/-- [source] CLS2011 [locator] Exercise 6.3.1 and Proposition 6.3.7(a).
[relation] the rational formula adds for every pair of original Q-Cartier divisors and every choice of exact Cartier multiples of them and their sum.
[status] statement; unproved [scope] an existence target for all Q-Cartier lifts is recorded separately. -/
def additivityStatement : Prop := ∀ (D E : AlgebraicCycle.weilDivisors X.scheme ℤ)
  (W : CartierMultiple X D) (V : CartierMultiple X E) (U : CartierMultiple X (D + E)),
  number X C N (D + E) U = number X C N D W + number X C N E V

/-- [source] CLS2011 [locator] Exercise 6.3.1 and Proposition 6.3.7(b).
[relation] the rational formula is unchanged when the difference of the original Weil divisors has the EXACT order coefficients of a nonzero original rational function.
[status] statement; unproved [scope] expresses actual Weil linear equivalence without an additional assumed principal-support certificate. -/
def linearEquivalenceStatement : Prop := ∀ (D E : AlgebraicCycle.weilDivisors X.scheme ℤ)
  (W : CartierMultiple X D) (V : CartierMultiple X E),
  (∃ f : X.scheme.functionFieldˣ, ∀ x : X.scheme, D.val x - E.val x = orderFunction f x) →
    number X C N D W = number X C N E V

/-- [source] CLS2011 [locator] the extension of the original intersection product by equation (6.3.1).
[relation] if the original Weil divisor has the coefficients of an actual Cartier divisor, its rational value equals that original Cartier intersection cast into Q.
[status] statement; unproved [scope] fixes the Cartier/Weil bridge point by point, not by an arbitrary equivalence between the two models. -/
def cartierCompatibilityStatement : Prop := ∀ (D : AlgebraicCycle.weilDivisors X.scheme ℤ)
  (W : CartierMultiple X D) (A : CartierDivisor X.scheme),
  (∀ x : X.scheme, cartierCoefficient X.scheme A x = D.val x) →
    number X C N D W = (CurveIntersections.number X C N A : ℚ)

/-- [source] CLS2011 [locator] equation (6.3.1), its following assertion and Exercise 6.3.1.
[relation] all source Q-Cartier divisors have exact lifts, and the literal rational expression is independent of those lifts, additive, linearly invariant and extends the original Cartier product.
[status] statement; unproved [scope] no arbitrary rational pairing is an input and the required lift-existence assertion is retained. Native normalization existence is the separate 6.3.5/6.3.6 target. -/
def fullStatement : Prop := liftExistenceStatement X ∧ wellDefinedStatement X C N ∧
  additivityStatement X C N ∧ linearEquivalenceStatement X C N ∧
    cartierCompatibilityStatement X C N

end Toric.FullBook.RationalCurveIntersections
