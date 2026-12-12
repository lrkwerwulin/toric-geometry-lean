module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Algebra.Group.Prod
public import Mathlib.LinearAlgebra.Prod

/-!
# Continued fractions for toric surface singularities

Source: CLS2011, §10.1--10.2, especially equations (10.2.4)--(10.2.8)
and (10.2.11)--(10.2.12). The arithmetic assertions below are separate
from the geometric assertion that the associated fan morphism resolves
the singularity. The source TeX for this chapter is an automatic draft;
the formulas used here are also checked against their displayed recursive
definitions and small exact rational examples.
-/

@[expose] public section
namespace Toric.FullBook.SurfaceArithmetic

/-- [source] CLS2011 [locator] §10.1, normal form of a surface cone.
[status] definition [scope] primitive boundary ray (d,-k), with the
source's normalization 0 ≤ k < d and gcd(d,k)=1; d=1,k=0 is allowed. -/
structure CyclicConeData where
  d : ℕ
  k : ℕ
  positive : 0 < d
  reduced : k < d
  coprime : Nat.Coprime d k

/-- [source] CLS2011 [locator] Proposition 10.1.1.
[status] definition [scope] the first primitive ray in the chosen lattice basis. -/
def firstRay : ℤ × ℤ := (0, 1)

/-- [source] CLS2011 [locator] Proposition 10.1.1.
[status] definition [scope] the second ray is d e₁ - k e₂, with the minus sign. -/
def secondRay (c : CyclicConeData) : ℤ × ℤ := (c.d, -(c.k : ℤ))

/-- [source] CLS2011 [locator] §10.1, determinant in a lattice basis.
[status] definition [scope] oriented determinant of the two actual column vectors. -/
def latticeDeterminant (v w : ℤ × ℤ) : ℤ := v.1 * w.2 - w.1 * v.2

/-- [source] CLS2011 [locator] Proposition 10.1.1.
[status] statement [scope] any two linearly independent primitive integral
ray generators admit the stated normal form by an actual integral linear
equivalence. The nonzero determinant is the full-dimensional condition. -/
def normalFormExistenceStatement (v w : ℤ × ℤ) : Prop :=
  Int.gcd v.1 v.2 = 1 → Int.gcd w.1 w.2 = 1 → latticeDeterminant v w ≠ 0 →
    ∃ (c : CyclicConeData) (e : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ)),
      e v = firstRay ∧ e w = secondRay c

/-- [source] CLS2011 [locator] Proposition 10.1.3, lattice equivalence.
[status] definition [scope] an invertible integral linear map takes the
primitive boundary rays to the other pair, allowing their permutation. -/
def LatticeEquivalent (c c' : CyclicConeData) : Prop :=
  ∃ e : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ),
    (e firstRay = firstRay ∧ e (secondRay c) = secondRay c') ∨
    (e firstRay = secondRay c' ∧ e (secondRay c) = firstRay)

/-- [source] CLS2011 [locator] Proposition 10.1.2.
[status] definition [scope] an x^a y^b monomial has μ_d weight a+k b;
invariance is the literal divisibility condition, not an unspecified action. -/
def IsInvariantMonomial (c : CyclicConeData) (a b : ℕ) : Prop :=
  c.d ∣ a + c.k * b

/-- [source] CLS2011 [locator] Proposition 10.1.3.
[status] statement [scope] arithmetic classification conclusion once two
normal forms are identified by an integral lattice equivalence. This predicate
does not itself assert that a lattice equivalence exists. -/
def SameNormalFormClass (c c' : CyclicConeData) : Prop :=
  c.d = c'.d ∧ (c.k = c'.k ∨ (c.d : ℤ) ∣ (c.k : ℤ) * c'.k - 1)

/-- [source] CLS2011 [locator] Proposition 10.1.3.
[status] statement [scope] the hypothesis is an actual lattice equivalence,
and the conclusion includes equality of d and the modular alternative for k. -/
def normalFormClassificationStatement (c c' : CyclicConeData) : Prop :=
  LatticeEquivalent c c' → SameNormalFormClass c c'

/-- [source] CLS2011 [locator] Proposition 8.2.12; Proposition 10.1.6.
[status] definition [scope] there is an integral covector taking value one
on both primitive boundary rays. This is the polyhedral criterion; its
equivalence with a Gorenstein local ring is a separate geometric statement. -/
def HasIntegralHeightOne (c : CyclicConeData) : Prop :=
  ∃ a b : ℤ, b = 1 ∧ a * c.d - b * c.k = 1

/-- [source] CLS2011 [locator] Proposition 10.1.6, arithmetic criterion.
[status] statement [scope] k=d-1 is written as k+1=d to avoid truncated
natural-number subtraction at the boundary of the normal form. -/
def heightOneCriterionStatement (c : CyclicConeData) : Prop :=
  HasIntegralHeightOne c ↔ c.k + 1 = c.d

/-- [source] CLS2011 [locator] §10.2, Hirzebruch--Jung continued fraction.
[status] definition [scope] finite negative continued fraction; the empty
list has value zero only as a recursion convention and is excluded below. -/
def negativeContinuedFraction : List ℤ → ℚ
  | [] => 0
  | [a] => a
  | a :: b :: tail => (a : ℚ) - 1 / negativeContinuedFraction (b :: tail)

/-- [source] CLS2011 [locator] §10.2, ordinary continued fraction.
[status] definition [scope] finite positive continued fraction; the empty
list is a recursion convention, not an expansion of a positive slope. -/
def ordinaryContinuedFraction : List ℤ → ℚ
  | [] => 0
  | [a] => a
  | a :: b :: tail => (a : ℚ) + 1 / ordinaryContinuedFraction (b :: tail)

/-- [source] CLS2011 [locator] Proposition 10.2.2, equations (10.2.4)--(10.2.5).
[status] definition [scope] actual numerator and denominator recursion,
including P₀=1,Q₀=0 and P₁=b₁,Q₁=1. List index zero denotes b₁. -/
def negativeConvergent (b : List ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (b.getD 0 0, 1)
  | i + 2 =>
      let prev := negativeConvergent b (i + 1)
      let prevprev := negativeConvergent b i
      (b.getD (i + 1) 0 * prev.1 - prevprev.1,
       b.getD (i + 1) 0 * prev.2 - prevprev.2)

/-- [source] CLS2011 [locator] Proposition 10.2.10, equations (10.2.11)--(10.2.12).
[status] definition [scope] ordinary convergents use addition in both recurrences. -/
def ordinaryConvergent (a : List ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (a.getD 0 0, 1)
  | i + 2 =>
      let prev := ordinaryConvergent a (i + 1)
      let prevprev := ordinaryConvergent a i
      (a.getD (i + 1) 0 * prev.1 + prevprev.1,
       a.getD (i + 1) 0 * prev.2 + prevprev.2)

/-- [source] CLS2011 [locator] §10.2, d/k=[[b₁,...,bᵣ]].
[status] definition [scope] nonempty expansion, bᵢ≥2, and exact rational
equality; k>0 excludes the smooth cone whose ratio d/k is undefined. -/
def IsHJExpansion (c : CyclicConeData) (b : List ℤ) : Prop :=
  0 < c.k ∧ b ≠ [] ∧ (∀ x ∈ b, 2 ≤ x) ∧
    negativeContinuedFraction b = (c.d : ℚ) / c.k

/-- [source] CLS2011 [locator] Proposition 10.2.2(a).
[status] statement [scope] increasing numerators and denominators, including
the specified index-zero initial values. -/
def hjIncreasingStatement (c : CyclicConeData) (b : List ℤ) : Prop :=
  IsHJExpansion c b → ∀ i < b.length,
    (negativeConvergent b i).1 < (negativeConvergent b (i + 1)).1 ∧
    (negativeConvergent b i).2 < (negativeConvergent b (i + 1)).2

/-- [source] CLS2011 [locator] Proposition 10.2.2(b).
[status] statement [scope] exact value of each nonempty prefix. -/
def hjPrefixStatement (c : CyclicConeData) (b : List ℤ) : Prop :=
  IsHJExpansion c b → ∀ i, 1 ≤ i → i ≤ b.length →
    negativeContinuedFraction (b.take i) =
      ((negativeConvergent b i).1 : ℚ) / (negativeConvergent b i).2

/-- [source] CLS2011 [locator] Proposition 10.2.2(c).
[status] statement [scope] oriented unimodular determinant identity. -/
def hjDeterminantStatement (c : CyclicConeData) (b : List ℤ) : Prop :=
  IsHJExpansion c b → ∀ i, 1 ≤ i → i ≤ b.length →
    (negativeConvergent b (i - 1)).1 * (negativeConvergent b i).2 -
      (negativeConvergent b i).1 * (negativeConvergent b (i - 1)).2 = 1

/-- [source] CLS2011 [locator] Proposition 10.2.2(d).
[status] statement [scope] strict decrease between consecutive nonempty
prefixes; all denominators are positive by part (a). -/
def hjDecreasingStatement (c : CyclicConeData) (b : List ℤ) : Prop :=
  IsHJExpansion c b → ∀ i, 1 ≤ i → i < b.length →
    ((negativeConvergent b (i + 1)).1 : ℚ) / (negativeConvergent b (i + 1)).2 <
      ((negativeConvergent b i).1 : ℚ) / (negativeConvergent b i).2

/-- [source] CLS2011 [locator] Theorem 10.2.3, endpoint of the constructed rays.
[status] statement [scope] reduced positive ratio identifies the final
numerator and denominator with the given coprime d and k. -/
def hjEndpointStatement (c : CyclicConeData) (b : List ℤ) : Prop :=
  IsHJExpansion c b → negativeConvergent b b.length = ((c.d : ℤ), (c.k : ℤ))

/-- [source] CLS2011 [locator] Theorem 10.2.3, ray construction.
[status] definition [scope] actual integral vectors u₀=e₂ and
uᵢ=Pᵢ₋₁e₁-Qᵢ₋₁e₂; the meaningful range is 0 through length+1. -/
def resolutionRay (b : List ℤ) : ℕ → ℤ × ℤ
  | 0 => firstRay
  | i + 1 => ((negativeConvergent b i).1, -(negativeConvergent b i).2)

/-- [source] CLS2011 [locator] Theorem 10.2.3(a), arithmetic part.
[status] statement [scope] determinant -1 in the ordered lattice basis.
The separate cone/fan construction is not claimed by this arithmetic assertion. -/
def adjacentRaysUnimodularStatement (c : CyclicConeData) (b : List ℤ) : Prop :=
  IsHJExpansion c b → ∀ i ≤ b.length,
    (resolutionRay b i).1 * (resolutionRay b (i + 1)).2 -
      (resolutionRay b (i + 1)).1 * (resolutionRay b i).2 = -1

/-- [source] CLS2011 [locator] Theorem 10.2.5, equation (10.2.8).
[status] statement [scope] the integral relation giving exceptional
self-intersection coefficients, without assuming an intersection pairing. -/
def rayRelationStatement (c : CyclicConeData) (b : List ℤ) : Prop :=
  IsHJExpansion c b → ∀ i, 1 ≤ i → i ≤ b.length →
    resolutionRay b (i - 1) + resolutionRay b (i + 1) =
      b.getD (i - 1) 0 • resolutionRay b i

/-- [source] CLS2011 [locator] Proposition 10.2.6.
[status] statement [scope] reversing the negative continued fraction
corresponds to the multiplicative inverse of k modulo d. -/
def reversedHJStatement (c c' : CyclicConeData) (b : List ℤ) : Prop :=
  c.d = c'.d → (c.d : ℤ) ∣ (c.k : ℤ) * c'.k - 1 →
    IsHJExpansion c b → IsHJExpansion c' b.reverse

/-- [source] CLS2011 [locator] Proposition 10.2.10(a).
[status] statement [scope] every positive ordinary continued-fraction
prefix is its recursively computed numerator divided by denominator. -/
def ordinaryPrefixStatement (a : List ℤ) : Prop :=
  (∀ x ∈ a, 1 ≤ x) → ∀ i, 1 ≤ i → i ≤ a.length →
    ordinaryContinuedFraction (a.take i) =
      ((ordinaryConvergent a i).1 : ℚ) / (ordinaryConvergent a i).2

/-- [source] CLS2011 [locator] Proposition 10.2.10(b).
[status] statement [scope] alternating determinant, with index one
giving -1 for p₁q₀-p₀q₁. -/
def ordinaryDeterminantStatement (a : List ℤ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ a.length →
    (ordinaryConvergent a i).1 * (ordinaryConvergent a (i - 1)).2 -
      (ordinaryConvergent a (i - 1)).1 * (ordinaryConvergent a i).2 = (-1 : ℤ) ^ i

end Toric.FullBook.SurfaceArithmetic
