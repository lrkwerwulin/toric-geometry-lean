module
public import Toric.PrzyjalkowskiPeriodStatements
public import Toric.PrzyjalkowskiNewtonStatements

/-!
# Scalar differential-equation targets for the Laurent period

Przyjalkowski, *On Landau--Ginzburg models for Fano varieties*, Commun. Number
Theory Phys. 1 (2007), Proposition 2.3, p. 718, supplies the period argument
under the hypothesis that the origin belongs to the interior of the Newton
polytope. The survey arXiv:1809.09230v2, Theorem 3.4, states the Picard--Fuchs
conclusion without repeating that hypothesis. The targets here retain it and
also explicitly restrict to a positive-dimensional exponent lattice.

The first scalar target is expressed with ordinary formal derivatives, as in
the survey's `PF_f(t, partial/partial t)`. Separate operator-algebra targets
relate it to the Euler-operator encoding in `PrzyjalkowskiPeriodStatements`.
Both actions take place in the actual complex formal-power-series ring.

This file states the scalar annihilation consequence. It does not construct
the geometric Picard--Fuchs operator, Gauss--Manin connection, period local
system, or de Rham/homology comparison. A nonzero annihilator coefficient
array is not identified with any of those geometric objects. Every target is
a `def ... : Prop`; no proof or additional axiom is supplied.
-/

@[expose] public noncomputable section

namespace Toric.PrzyjalkowskiPicardFuchsStatements

open PrzyjalkowskiPeriodStatements PrzyjalkowskiNewtonStatements

variable {n : ℕ}

/-- The j-fold ordinary formal derivative of a complex power series.

[source] MathlibPinned
[locator] Mathlib/RingTheory/PowerSeries/Derivative.lean, PowerSeries.derivative and coeff_iterate_derivative.
[relation] existing_derivation_iteration
[status] definition; actual finite iteration of the Mathlib derivation.
[scope] The zeroth iterate is the identity on PowerSeries C; no analytic derivative is used.
-/
def ordinaryDerivativeIterate (j : ℕ) (s : PowerSeries ℂ) : PowerSeries ℂ :=
  ((fun u : PowerSeries ℂ => PowerSeries.derivative u)^[j]) s

/-- A finite polynomial-coefficient ordinary differential operator acting on a series.

[source] Przyjalkowski2018v2; MathlibPinned
[locator] Theorem 3.4, arXiv p. 10, PF_f(t, partial/partial t); Mathlib PowerSeries.derivative and Polynomial.toPowerSeries.
[relation] scalar_operator_implementation
[status] definition; actual finite sum of actual derivatives in the power-series ring.
[scope] Coefficients act on the left: sum_j a_j(t) (d/dt)^j(s). The finite coefficient array is not a geometric Picard--Fuchs construction.
-/
def polynomialDifferentialOperator (a : ℕ →₀ Polynomial ℂ)
    (s : PowerSeries ℂ) : PowerSeries ℂ :=
  a.sum (fun j p => (p : PowerSeries ℂ) * ordinaryDerivativeIterate j s)

/-- Existence of a nonzero ordinary differential-operator coefficient array annihilating s.

[source] Przyjalkowski2007Published; Przyjalkowski2018v2
[locator] Proposition 2.3, p. 718, period/Picard--Fuchs conclusion; survey Theorem 3.4, arXiv p. 10.
[relation] scalar_consequence_predicate
[status] definition; explicit quantified equation in the actual power-series ring.
[scope] This predicate states only a scalar differential equation with polynomial coefficients; geometry and regular singularity are not asserted.
-/
def HasPolynomialDifferentialEquation (s : PowerSeries ℂ) : Prop :=
  ∃ a : ℕ →₀ Polynomial ℂ, a ≠ 0 ∧ polynomialDifferentialOperator a s = 0

/-- A precise specification for clearing powers of t in the conversion to Euler operators.

[source] Przyjalkowski2007Published; MathlibPinned
[locator] Section 2.1, p. 716, D=t(d/dt); PowerSeries.derivative and multiplication by PowerSeries.X.
[relation] auxiliary_operator_comparison
[status] definition; equality of two specified actions on all actual power series.
[scope] The equation is B(t,D)=t^N A(t,d/dt) as operators; t^N multiplies on the left and no inverse of t is introduced in PowerSeries C.
-/
def ClearsToEuler (a : ℕ →₀ Polynomial ℂ) (N : ℕ)
    (b : ℕ →₀ Polynomial ℂ) : Prop :=
  ∀ s : PowerSeries ℂ,
    polynomialEulerOperator b s = PowerSeries.X ^ N * polynomialDifferentialOperator a s

/-- The coefficient formula for the ordinary iterated derivative.

[source] MathlibPinned
[locator] Mathlib/RingTheory/PowerSeries/Derivative.lean, PowerSeries.coeff_iterate_derivative.
[relation] specialization
[status] statement; target proposition defined, no proof supplied.
[scope] Complex coefficients, arbitrary derivative order and series degree; the ascending factorial is explicitly cast from N to C.
-/
def ordinaryDerivativeCoefficientStatement (s : PowerSeries ℂ) (j d : ℕ) : Prop :=
  PowerSeries.coeff d (ordinaryDerivativeIterate j s) =
    ((d + 1).ascFactorial j : ℂ) * PowerSeries.coeff (d + j) s

/-- The explicit coefficient recurrence for an ordinary differential-operator action.

[source] MathlibPinned
[locator] PowerSeries.coeff_iterate_derivative, PowerSeries.coeff_mul and Polynomial.coeff_coe.
[relation] derived_finite_coefficient_expansion
[status] statement; target proposition defined, no proof supplied.
[scope] Every sum is finite. Polynomial coefficient degree r satisfies r<=d; derivative order j is drawn from the actual coefficient-array support.
-/
def polynomialDifferentialCoefficientStatement (a : ℕ →₀ Polynomial ℂ)
    (s : PowerSeries ℂ) (d : ℕ) : Prop :=
  PowerSeries.coeff d (polynomialDifferentialOperator a s) =
    ∑ j ∈ a.support, ∑ r ∈ Finset.range (d + 1),
      (a j).coeff r * ((d - r + 1).ascFactorial j : ℂ) *
        PowerSeries.coeff (d - r + j) s

/-- Distinct ordinary coefficient arrays define distinct actions on complex formal series.

[source] MathlibPinned
[locator] PowerSeries.coeff_iterate_derivative and PowerSeries.monomial; characteristic-zero coefficient algebra.
[relation] derived_operator_well_definedness_obligation
[status] statement; target proposition defined, no proof supplied.
[scope] Faithfulness is stated over C, not in arbitrary positive characteristic. It is an auxiliary operator-algebra obligation, not a theorem number assigned to the survey.
-/
def polynomialDifferentialOperatorFaithfulStatement : Prop :=
  Function.Injective polynomialDifferentialOperator

/-- Multiplication by a sufficiently large power of t permits polynomial Euler coefficients.

[source] Przyjalkowski2007Published; MathlibPinned
[locator] Section 2.1, p. 716, D=t(d/dt); formal derivative coefficient identities in Mathlib PowerSeries.
[relation] derived_clearing_powers_obligation
[status] statement; target proposition defined, no proof supplied.
[scope] Asserts existence of N and b satisfying the actual action equality. Nonzero coefficient preservation is a separate target.
-/
def ordinaryToEulerExistsStatement (a : ℕ →₀ Polynomial ℂ) : Prop :=
  ∃ (N : ℕ) (b : ℕ →₀ Polynomial ℂ), ClearsToEuler a N b

/-- A comparison with a nonzero ordinary coefficient array cannot use the zero Euler array.

[source] MathlibPinned
[locator] PowerSeries.mul_X_pow_injective and the ordinary operator faithfulness target.
[relation] derived_nontriviality_obligation
[status] statement; target proposition defined, no proof supplied.
[scope] Requires the full ClearsToEuler equality on all formal series; annihilation of a single series alone is insufficient.
-/
def ordinaryToEulerNonzeroStatement (a : ℕ →₀ Polynomial ℂ) (N : ℕ)
    (b : ℕ →₀ Polynomial ℂ) : Prop :=
  ClearsToEuler a N b → a ≠ 0 → b ≠ 0

/-- An ordinary scalar differential equation yields a polynomial Euler equation after clearing.

[source] Przyjalkowski2007Published; MathlibPinned
[locator] Section 2.1, p. 716, Euler convention; ordinaryToEulerExistsStatement and ordinaryToEulerNonzeroStatement.
[relation] derived_scalar_encoding_bridge
[status] statement; target proposition defined, no proof supplied.
[scope] Preserves existence of a nonzero annihilator, without choosing or identifying a canonical geometric operator.
-/
def differentialEquationImpliesEulerEquationStatement (s : PowerSeries ℂ) : Prop :=
  HasPolynomialDifferentialEquation s → HasPolynomialEulerEquation s

/-- The scalar ordinary differential-equation consequence with the cited geometric hypothesis retained.

[source] Przyjalkowski2007Published; Przyjalkowski2018v2
[locator] Proposition 2.3, p. 718; survey Theorem 3.4, arXiv p. 10. The published source assumes zero lies in the interior of the Newton polytope.
[relation] hypothesis_explicit_scalar_consequence
[status] statement; target proposition defined, no proof supplied.
[scope] Requires n>0 and ambient origin-interiority. The full scalar existence statement is encoded, while construction of cycles, fiberwise forms, Gauss--Manin and period/de Rham comparison remains outside this module.
-/
def constantTermSeriesDifferentialEquationStatement
    (f : LaurentAlgebra ℂ n) : Prop :=
  0 < n → (0 : RealSpace n) ∈ interior (newtonPolytope f) →
    HasPolynomialDifferentialEquation (constantTermSeries f)

/-- The same scalar conclusion in Euler notation, with conversion kept as a separate obligation.

[source] Przyjalkowski2007Published; Przyjalkowski2018v2
[locator] Proposition 2.3, p. 718; survey Theorem 3.4, arXiv p. 10; Section 2.1, p. 716, Euler convention.
[relation] derived_scalar_encoding_consequence
[status] statement; target proposition defined, no proof supplied.
[scope] Depends mathematically on the ordinary scalar conclusion and the separately stated conversion/nonzero obligations; it is not claimed to be the source's literal operator notation.
-/
def constantTermSeriesEulerEquationStatement (f : LaurentAlgebra ℂ n) : Prop :=
  0 < n → (0 : RealSpace n) ∈ interior (newtonPolytope f) →
    HasPolynomialEulerEquation (constantTermSeries f)

end Toric.PrzyjalkowskiPicardFuchsStatements

