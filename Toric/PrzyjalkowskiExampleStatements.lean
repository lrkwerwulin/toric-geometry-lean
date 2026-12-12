module
public import Toric.PrzyjalkowskiPeriodStatements
public import Toric.PrzyjalkowskiNewtonStatements
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Concrete Laurent examples from Przyjalkowski's survey

Example 3.8 of arXiv:1809.09230v2 displays two four-variable Laurent
polynomials associated there with a cubic fourfold. This file constructs
those exact polynomials and states their algebraic evaluation, support,
Newton-polytope and constant-term formulas. Their shared formal coefficient
series is not introduced as an unspecified period or Gromov--Witten object.

For the first polynomial, a zero exponent in a power forces the numbers of
occurrences of its three outer summands to be equal. For the second, the
two disjoint variable blocks each contribute the usual three-term balance.
Consequently, only degrees 3d contribute, and the coefficient is
((3d)!)^2/(d!)^6. These formulas are derived algebraic targets, not quoted
as separately numbered theorems in the survey.

The standard projective-space exponent family is also instantiated in every
dimension. Dimension zero is permitted: its Laurent polynomial is 1, and
the uniform coefficient formula gives 1 in every degree.

All declarations ending in Statement define propositions without proving
them. No geometric compactification, quantum period, toric degeneration or
full toric LG certificate is asserted for these concrete Laurent elements.
-/

@[expose] public noncomputable section

namespace Toric.PrzyjalkowskiExampleStatements

open PrzyjalkowskiPeriodStatements PrzyjalkowskiNewtonStatements

/-- The first Laurent polynomial in the cubic-fourfold example.

[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Example 3.8, arXiv p.11, first displayed polynomial; Toric/Semigroup.lean, Toric.chi.
[relation] exact_laurent_expression
[status] definition; actual element of the complex Laurent algebra.
[scope] Implements (x+y+1)^3/(xyzw)+z+w, with coordinates numbered 0,1,2,3. The negative monomial is an algebra element, not a field-division placeholder.
-/
def cubicCandidateOne : LaurentAlgebra ℂ 4 :=
  (chi ![1, 0, 0, 0] + chi ![0, 1, 0, 0] + 1) ^ 3 *
      chi ![-1, -1, -1, -1] +
    chi ![0, 0, 1, 0] + chi ![0, 0, 0, 1]

/-- The second Laurent polynomial in the cubic-fourfold example.

[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Example 3.8, arXiv p.11, second displayed polynomial; Toric/Semigroup.lean, Toric.chi.
[relation] exact_laurent_expression_with_renamed_coordinates
[status] definition; actual element of the complex Laurent algebra.
[scope] Implements (x+y+1/(xy))(z+w+1/(zw)); the source coordinates x1,x2,y1,y2 are renamed x,y,z,w.
-/
def cubicCandidateTwo : LaurentAlgebra ℂ 4 :=
  (chi ![1, 0, 0, 0] + chi ![0, 1, 0, 0] + chi ![-1, -1, 0, 0]) *
    (chi ![0, 0, 1, 0] + chi ![0, 0, 0, 1] + chi ![0, 0, -1, -1])

/-- The explicit candidate coefficient sequence in every natural degree.

[source] Przyjalkowski2018v2; MathlibPinned
[locator] Example 3.8, arXiv p.11; algebraic multinomial expansion of the two displayed polynomials; Nat.factorial.
[relation] derived_algebraic_formula
[status] definition; explicit complex-valued sequence.
[scope] In degree k=3d this is ((3d)!)^2/(d!)^6, and it is zero when 3 does not divide k. The factorials are cast to complex numbers before division.
-/
def cubicExpectedCoefficient (k : ℕ) : ℂ :=
  if 3 ∣ k then
    (Nat.factorial k : ℂ) ^ 2 / (Nat.factorial (k / 3) : ℂ) ^ 6
  else 0

/-- The formal series assembled from the explicit factorial coefficient sequence.

[source] Przyjalkowski2018v2; MathlibPinned
[locator] Definition 3.1 and Example 3.8, arXiv pp.10-11; PowerSeries.mk.
[relation] derived_candidate_formal_series
[status] definition; actual complex formal power series.
[scope] Equality with each Laurent constant-term series is a target below; this definition alone does not identify a quantum I-series or analytic integral.
-/
def cubicFormalSeries : PowerSeries ℂ :=
  PowerSeries.mk cubicExpectedCoefficient

/-- The twelve exponent vectors obtained by expanding the first candidate.

[source] Przyjalkowski2018v2
[locator] Example 3.8, arXiv p.11, expansion of (x+y+1)^3/(xyzw)+z+w.
[relation] derived_explicit_support_candidate
[status] definition; actual finite set of lattice vectors.
[scope] The triangular block has a,b>=0 and a+b<=3, shifted by (-1,-1,-1,-1); two additional exponents represent z and w.
-/
def cubicCandidateOneSupport : Finset (Lattice 4) :=
  (Finset.range 4).biUnion
    (fun a : ℕ => (Finset.range (4 - a)).image
      (fun b : ℕ => ![(a : ℤ) - 1, (b : ℤ) - 1, -1, -1])) ∪
    {![0, 0, 1, 0], ![0, 0, 0, 1]}

/-- The nine exponent vectors obtained by multiplying the two disjoint blocks.

[source] Przyjalkowski2018v2
[locator] Example 3.8, arXiv p.11, expansion of the second displayed polynomial.
[relation] derived_explicit_support_candidate
[status] definition; actual finite set of lattice vectors.
[scope] Each vector is a sum of one exponent from the x,y block and one from the z,w block; all nine coefficients are one.
-/
def cubicCandidateTwoSupport : Finset (Lattice 4) :=
  {![1, 0, 1, 0], ![1, 0, 0, 1], ![1, 0, -1, -1],
    ![0, 1, 1, 0], ![0, 1, 0, 1], ![0, 1, -1, -1],
    ![-1, -1, 1, 0], ![-1, -1, 0, 1], ![-1, -1, -1, -1]}

/-- The Laurent sum associated with the standard projective-space ray exponents.

[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Section 2.2, arXiv p.8, weighted-projective ray vectors with all weights one; Introduction, arXiv p.3, Laurent sums for toric varieties.
[relation] derived_algebraic_candidate
[status] definition; actual complex Laurent polynomial.
[scope] The expression is sum_i x_i + 1/(product_i x_i). In dimension zero it equals 1; no projective-space scheme or mirror theorem is constructed here.
-/
def projectiveCandidate (n : ℕ) : LaurentAlgebra ℂ n :=
  (∑ i : Fin n, chi (Pi.single i 1 : Lattice n)) +
    chi (fun _ : Fin n => (-1 : ℤ))

/-- The explicit multinomial coefficient sequence for the projective candidate.

[source] Przyjalkowski2018v2; MathlibPinned
[locator] Section 2.2, arXiv p.8, all-one projective ray relation; Definition 3.1, arXiv p.10; multinomial expansion.
[relation] derived_algebraic_formula
[status] definition; explicit complex-valued sequence.
[scope] For k=(n+1)d the value is k!/(d!)^(n+1), otherwise zero. The formula also covers n=0 and k=0 with no division by zero.
-/
def projectiveExpectedCoefficient (n k : ℕ) : ℂ :=
  if n + 1 ∣ k then
    (Nat.factorial k : ℂ) / (Nat.factorial (k / (n + 1)) : ℂ) ^ (n + 1)
  else 0

/-- Evaluation of the first Laurent element gives the displayed rational expression.

[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Example 3.8, arXiv p.11; Toric/Torus.lean, Toric.evaluateLaurent_chi.
[relation] derived_evaluation_identity
[status] statement; proposition defined, no proof supplied.
[scope] Coordinates are units-valued torus points, so every denominator in the expression is nonzero.
-/
def cubicCandidateOneEvaluationStatement (t : Torus ℂ 4) : Prop :=
  evaluateLaurent t cubicCandidateOne =
    ((t 0 : ℂ) + (t 1 : ℂ) + 1) ^ 3 /
        ((t 0 : ℂ) * (t 1 : ℂ) * (t 2 : ℂ) * (t 3 : ℂ)) +
      (t 2 : ℂ) + (t 3 : ℂ)

/-- Evaluation of the second Laurent element gives the product of the two blocks.

[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Example 3.8, arXiv p.11; Toric/Torus.lean, Toric.evaluateLaurent_chi.
[relation] derived_evaluation_identity
[status] statement; proposition defined, no proof supplied.
[scope] Uses the explicit coordinate renaming and genuine unit inverses; no birational comparison with the first polynomial is asserted.
-/
def cubicCandidateTwoEvaluationStatement (t : Torus ℂ 4) : Prop :=
  evaluateLaurent t cubicCandidateTwo =
    ((t 0 : ℂ) + (t 1 : ℂ) + 1 / ((t 0 : ℂ) * (t 1 : ℂ))) *
      ((t 2 : ℂ) + (t 3 : ℂ) + 1 / ((t 2 : ℂ) * (t 3 : ℂ)))

/-- The first candidate has the specified constant term in every power.

[source] Przyjalkowski2018v2; MathlibPinned
[locator] Example 3.8, arXiv p.11; Definition 3.1, arXiv p.10; double multinomial expansion.
[relation] derived_algebraic_identity
[status] statement; proposition defined, no proof supplied.
[scope] Zero z,w exponents force the three outer summands to occur d times each. The remaining x,y coefficient contributes a second (3d)!/(d!)^3 factor.
-/
def cubicCandidateOneCoefficientStatement (k : ℕ) : Prop :=
  periodCoefficient cubicCandidateOne k = cubicExpectedCoefficient k

/-- The second candidate has the same explicit constant term in every power.

[source] Przyjalkowski2018v2; MathlibPinned
[locator] Example 3.8, arXiv p.11; Definition 3.1, arXiv p.10; multinomial expansion in disjoint variable blocks.
[relation] derived_algebraic_identity
[status] statement; proposition defined, no proof supplied.
[scope] Each three-term block forces equal multiplicities; the two blocks give the square of (3d)!/(d!)^3. No geometric period comparison is presupposed.
-/
def cubicCandidateTwoCoefficientStatement (k : ℕ) : Prop :=
  periodCoefficient cubicCandidateTwo k = cubicExpectedCoefficient k

/-- Both constructed constant-term series equal the same explicit formal series.

[source] Przyjalkowski2018v2; MathlibPinned
[locator] Definition 3.1 and Example 3.8, arXiv pp.10-11; PowerSeries coefficient extensionality.
[relation] derived_formal_series_identity
[status] statement; proposition defined, no proof supplied.
[scope] Formal equality follows from the explicit coefficient identities. This does not identify the series with Gromov--Witten invariants or establish toric LG status.
-/
def cubicCommonFormalSeriesStatement : Prop :=
  constantTermSeries cubicCandidateOne = cubicFormalSeries ∧
    constantTermSeries cubicCandidateTwo = cubicFormalSeries

/-- The computed finite support is the actual support of the first Laurent element.

[source] Przyjalkowski2018v2; MathlibPinned
[locator] Example 3.8, arXiv p.11; coefficientwise expansion in AddMonoidAlgebra.
[relation] derived_exact_support_identity
[status] statement; proposition defined, no proof supplied.
[scope] The ten triangular coefficients are positive multinomial integers, and the z,w terms have distinct exponents; hence none is lost by cancellation.
-/
def cubicCandidateOneSupportStatement : Prop :=
  laurentSupport cubicCandidateOne = cubicCandidateOneSupport

/-- The computed nine-element support is the actual support of the second candidate.

[source] Przyjalkowski2018v2; MathlibPinned
[locator] Example 3.8, arXiv p.11; multiplication of disjoint-variable Laurent blocks.
[relation] derived_exact_support_identity
[status] statement; proposition defined, no proof supplied.
[scope] Distinct pairs of block exponents give distinct four-dimensional exponents; all coefficients are one.
-/
def cubicCandidateTwoSupportStatement : Prop :=
  laurentSupport cubicCandidateTwo = cubicCandidateTwoSupport

/-- The first Newton polytope is the convex hull of five explicit lattice vertices.

[source] Przyjalkowski2018v2; CLS2011
[locator] Example 3.8, arXiv p.11, expanded support; CLS Section 2.2, convex hulls of finite lattice sets.
[relation] derived_explicit_newton_identity
[status] statement; proposition defined, no proof supplied.
[scope] The triangular support block contributes only its three extreme points, together with the z and w exponent vectors. This gives a subset equality, not a toric degeneration.
-/
def cubicCandidateOneNewtonStatement : Prop :=
  newtonPolytope cubicCandidateOne =
    convexHull ℝ (realize ''
      ({![-1, -1, -1, -1], ![2, -1, -1, -1], ![-1, 2, -1, -1],
        ![0, 0, 1, 0], ![0, 0, 0, 1]} : Set (Lattice 4)))

/-- The second Newton polytope is the Minkowski sum of two transverse triangles.

[source] Przyjalkowski2018v2; CLS2011
[locator] Example 3.8, arXiv p.11, the two disjoint Laurent factors; CLS Section 2.2, Minkowski sums.
[relation] derived_explicit_newton_identity
[status] statement; proposition defined, no proof supplied.
[scope] The triangles lie in the x,y and z,w coordinate planes, respectively. Both are concrete finite convex hulls in the same four-dimensional real space.
-/
def cubicCandidateTwoNewtonStatement : Prop :=
  newtonPolytope cubicCandidateTwo =
    minkowskiSum
      (convexHull ℝ (realize ''
        ({![1, 0, 0, 0], ![0, 1, 0, 0], ![-1, -1, 0, 0]} : Set (Lattice 4))))
      (convexHull ℝ (realize ''
        ({![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, -1]} : Set (Lattice 4))))

/-- Evaluation of the projective candidate is the usual sum-plus-inverse-product.

[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Section 2.2, arXiv p.8, projective ray relation; Toric/Torus.lean, Toric.evaluateLaurent_chi.
[relation] derived_evaluation_identity
[status] statement; proposition defined, no proof supplied.
[scope] In dimension zero the finite sum is zero and the empty product is one, yielding the constant polynomial 1.
-/
def projectiveCandidateEvaluationStatement (n : ℕ) (t : Torus ℂ n) : Prop :=
  evaluateLaurent t (projectiveCandidate n) =
    (∑ i : Fin n, (t i : ℂ)) + (∏ i : Fin n, (t i : ℂ))⁻¹

/-- Every projective-candidate power has the explicit balanced multinomial coefficient.

[source] Przyjalkowski2018v2; MathlibPinned
[locator] Section 2.2, arXiv p.8, all-one ray relation; Definition 3.1, arXiv p.10; multinomial expansion of the instantiated Laurent sum.
[relation] derived_algebraic_identity
[status] statement; proposition defined, no proof supplied.
[scope] Zero exponent forces the n+1 monomial multiplicities to agree. For n=0 the single multiplicity is k and the formula is 1 for every k.
-/
def projectiveCandidateCoefficientStatement (n k : ℕ) : Prop :=
  periodCoefficient (projectiveCandidate n) k = projectiveExpectedCoefficient n k

/-- The projective candidate has precisely the standard simplex exponent set and hull.

[source] Przyjalkowski2018v2; CLS2011; ToricLocal20261125
[locator] Section 2.2, arXiv p.8, all-one weighted-projective exponents; CLS Section 2.2; Toric/Semigroup.lean, Toric.chi.
[relation] derived_support_and_newton_identity
[status] statement; proposition defined, no proof supplied.
[scope] The n standard basis vectors and the negative all-one vector have coefficient one. In dimension zero the support and Newton polytope are the singleton zero, not empty.
-/
def projectiveCandidateSupportNewtonStatement (n : ℕ) : Prop :=
  laurentSupport (projectiveCandidate n) =
      (Finset.univ.image (fun i : Fin n => (Pi.single i 1 : Lattice n))) ∪
        {fun _ : Fin n => (-1 : ℤ)} ∧
    newtonPolytope (projectiveCandidate n) =
      convexHull ℝ (realize ''
        (Set.range (fun i : Fin n => (Pi.single i 1 : Lattice n)) ∪
          {fun _ : Fin n => (-1 : ℤ)}))

end Toric.PrzyjalkowskiExampleStatements

