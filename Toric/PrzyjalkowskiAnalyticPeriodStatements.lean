module
public import Toric.PrzyjalkowskiPeriodStatements
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The main period as an actual integral

Przyjalkowski, arXiv:1809.09230v2, Definitions 3.1--3.2 and Remark 3.3,
p. 10. We parametrize each positively oriented circle by
`x_j = r_j * exp (2*pi*I*theta_j)`, `0 <= theta_j <= 1`.
The normalized logarithmic volume form pulls back to ordinary product
Lebesgue measure. This module uses that explicit coordinate expression;
it does not silently define the integral to equal the constant-term series.

The Bochner integral is a total operation in Mathlib. Integrability,
denominator nonvanishing, series interchange, and radius independence are
therefore separate proposition definitions below. No target is assumed or
proved by this file. The statement layer preserves those obligations.
-/

@[expose] public noncomputable section

namespace Toric.PrzyjalkowskiAnalyticPeriodStatements

open MeasureTheory
open PrzyjalkowskiPeriodStatements
open scoped BigOperators

variable {n : ℕ}

/-- Positive radii are data, so every coordinate is nonzero.
[source] Przyjalkowski2018v2
[locator] Definition 3.2, p. 10, positive radii epsilon_i.
[relation] coordinate_restatement
[status] definition
[scope] Finite ordered coordinates and strictly positive real radii.
-/
abbrev PositiveRadii (n : ℕ) := Fin n → {r : ℝ // 0 < r}

/-- The angular parameter cube.
[source] Przyjalkowski2018v2
[locator] Definition 3.2, p. 10, parametrization of the integration cycle.
[relation] auxiliary_coordinate_construction
[status] definition
[scope] Closed unit cube; its boundary has the usual periodic identification only in the parametrization.
-/
def angularCube (n : ℕ) : Set (Fin n → ℝ) := Set.Icc 0 1

/-- The actual restricted product Lebesgue measure.
[source] MathlibPinned
[locator] Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean and Mathlib/MeasureTheory/Constructions/Pi.lean.
[relation] existing_definition_reuse
[status] definition
[scope] No normalization is imposed as an axiom; total mass one is a separate target.
-/
def angularMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  volume.restrict (angularCube n)

/-- A positive radius as a complex unit.
[source] Przyjalkowski2018v2
[locator] Definition 3.2, p. 10.
[relation] auxiliary_coordinate_construction
[status] definition
[scope] The nonzero witness is checked using the positive real subtype.
-/
def radiusUnit (r : {r : ℝ // 0 < r}) : ℂˣ :=
  Units.mk0 (r.val : ℂ) (Complex.ofReal_ne_zero.mpr (ne_of_gt r.property))

/-- One turn of the positively oriented circle as a complex unit.
[source] Przyjalkowski2018v2
[locator] Definition 3.2, p. 10, normalized logarithmic volume form.
[relation] auxiliary_coordinate_construction
[status] definition
[scope] Angular coordinates are measured in turns, with the factor 2*pi explicit.
-/
def angularUnit (θ : ℝ) : ℂˣ :=
  Units.mk0 (Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I))
    (Complex.exp_ne_zero _)

/-- An actual point of the existing units-valued torus.
[source] ToricLocal20261125
[locator] Toric/Torus.lean, Toric.Torus and Toric.evaluateLaurent.
[relation] existing_object_reuse
[status] definition
[scope] Negative powers are evaluated on units; no values at zero are introduced.
-/
def angularTorusPoint (r : PositiveRadii n) (θ : Fin n → ℝ) : Torus ℂ n :=
  fun j => radiusUnit (r j) * angularUnit (θ j)

/-- Laurent evaluation along the integration cycle.
[source] Przyjalkowski2018v2
[locator] Definition 3.2, p. 10.
[relation] coordinate_restatement
[status] definition
[scope] Uses the previously constructed algebra homomorphism evaluateLaurent.
-/
def torusLaurentValue (f : AddMonoidAlgebra ℂ (Lattice n))
    (r : PositiveRadii n) (θ : Fin n → ℝ) : ℂ :=
  evaluateLaurent (angularTorusPoint r θ) f

/-- The integral of the d-th power, before a constant-term identification.
[source] Przyjalkowski2018v2
[locator] Definition 3.2, p. 10, second displayed integral.
[relation] parametrized_integral_restatement
[status] definition
[scope] A genuine Bochner integral; integrability and coefficient identification are not assumed.
-/
def integratedPeriodCoefficient (f : AddMonoidAlgebra ℂ (Lattice n))
    (r : PositiveRadii n) (d : ℕ) : ℂ :=
  ∫ θ, torusLaurentValue f r θ ^ d ∂(angularMeasure n)

/-- The series built from actual integral coefficients.
[source] Przyjalkowski2018v2
[locator] Definition 3.2, p. 10.
[relation] formal_series_restatement
[status] definition
[scope] This is independent of the algebraic constantTermSeries definition until the comparison target is proved.
-/
def integratedPeriodSeries (f : AddMonoidAlgebra ℂ (Lattice n))
    (r : PositiveRadii n) : PowerSeries ℂ :=
  PowerSeries.mk (integratedPeriodCoefficient f r)

/-- The analytic main-period integral in explicit circle coordinates.
[source] Przyjalkowski2018v2
[locator] Definition 3.2, p. 10, first displayed integral.
[relation] parametrized_integral_restatement
[status] definition
[scope] The total integral is defined for all t; its geometric interpretation and the asserted identities are restricted to the explicit period disk below.
-/
def mainPeriodIntegral (f : AddMonoidAlgebra ℂ (Lattice n))
    (r : PositiveRadii n) (t : ℂ) : ℂ :=
  ∫ θ, (1 - t * torusLaurentValue f r θ)⁻¹ ∂(angularMeasure n)

/-- A finite explicit bound on the Laurent polynomial along the polycircle.
[source] Przyjalkowski2018v2
[locator] Definition 3.2 and Remark 3.3, p. 10, analytic justification of geometric-series expansion.
[relation] derived_auxiliary_bound
[status] definition
[scope] Sum of coefficient norms times positive-radius monomial magnitudes, including negative exponents.
-/
def laurentMagnitudeBound (f : AddMonoidAlgebra ℂ (Lattice n))
    (r : PositiveRadii n) : ℝ :=
  ∑ m ∈ f.coeff.support, ‖f.coeff m‖ * ∏ j, (r j).val ^ (m j)

/-- A sufficient convergence domain; it is not claimed to be maximal.
[source] Przyjalkowski2018v2
[locator] Definition 3.2 and Remark 3.3, p. 10.
[relation] derived_local_analytic_domain
[status] definition
[scope] Avoids dividing by a bound which may be zero for the zero Laurent polynomial.
-/
def periodDisk (f : AddMonoidAlgebra ℂ (Lattice n)) (r : PositiveRadii n) : Set ℂ :=
  {t | ‖t‖ * laurentMagnitudeBound f r < 1}

/-- The parametrized torus has the prescribed coordinate radii.
[source] Przyjalkowski2018v2
[locator] Definition 3.2, p. 10.
[relation] derived_well_definedness
[status] statement
[scope] Checks the link from explicit complex units to the source integration cycle.
-/
def angularTorusRadiusStatement (r : PositiveRadii n) : Prop :=
  ∀ (θ : Fin n → ℝ) (j : Fin n),
    ‖(angularTorusPoint r θ j : ℂ)‖ = (r j).val

/-- The angular measure has total mass one, including the zero-dimensional case.
[source] MathlibPinned
[locator] Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean, Real.volume_Icc_pi.
[relation] derived_normalization
[status] statement
[scope] The finite-product measure on a zero-dimensional cube has mass one.
-/
def angularMeasureMassStatement (n : ℕ) : Prop :=
  angularMeasure n Set.univ = 1

/-- Continuity of actual Laurent evaluation in the angle variables.
[source] ToricLocal20261125
[locator] Toric/Torus.lean, evaluateLaurent; finite sums of characters.
[relation] derived_topological_well_definedness
[status] statement
[scope] All coordinates remain nonzero because they are units.
-/
def torusLaurentContinuousStatement (f : AddMonoidAlgebra ℂ (Lattice n))
    (r : PositiveRadii n) : Prop :=
  Continuous (torusLaurentValue f r)

/-- The explicit magnitude bound is nonnegative.
[source] Przyjalkowski2018v2
[locator] Definition 3.2 and Remark 3.3, p. 10.
[relation] derived_auxiliary_bound
[status] statement
[scope] Uses the strictly positive radii, so every real integer power is positive.
-/
def laurentMagnitudeNonnegativeStatement (f : AddMonoidAlgebra ℂ (Lattice n))
    (r : PositiveRadii n) : Prop :=
  0 ≤ laurentMagnitudeBound f r

/-- Uniform control on the actual parametrized Laurent value.
[source] Przyjalkowski2018v2
[locator] Definition 3.2 and Remark 3.3, p. 10.
[relation] derived_auxiliary_bound
[status] statement
[scope] Applies to all real angles and hence to the integration cube.
-/
def laurentMagnitudeBoundStatement (f : AddMonoidAlgebra ℂ (Lattice n))
    (r : PositiveRadii n) : Prop :=
  ∀ θ, ‖torusLaurentValue f r θ‖ ≤ laurentMagnitudeBound f r

/-- Nonvanishing of the period denominator on the sufficient convergence domain.
[source] Przyjalkowski2018v2
[locator] Definition 3.2, p. 10, geometric-series integrand.
[relation] derived_well_definedness
[status] statement
[scope] Prevents Lean's total inverse at zero from being used as an analytic value.
-/
def periodDenominatorNonzeroStatement (f : AddMonoidAlgebra ℂ (Lattice n))
    (r : PositiveRadii n) : Prop :=
  ∀ t ∈ periodDisk f r, ∀ θ, 1 - t * torusLaurentValue f r θ ≠ 0

/-- The power integrands are genuinely integrable.
[source] Przyjalkowski2018v2
[locator] Definition 3.2, p. 10, second displayed integral.
[relation] derived_well_definedness
[status] statement
[scope] Compact angular domain and finite Laurent support; no analytic convergence of an infinite sum is assumed here.
-/
def periodCoefficientIntegrableStatement (f : AddMonoidAlgebra ℂ (Lattice n))
    (r : PositiveRadii n) : Prop :=
  ∀ d : ℕ, Integrable (fun θ => torusLaurentValue f r θ ^ d) (angularMeasure n)

/-- The rational integrand is integrable inside the specified period domain.
[source] Przyjalkowski2018v2
[locator] Definition 3.2, p. 10, first displayed integral.
[relation] derived_well_definedness
[status] statement
[scope] Kept separate from the total definition of mainPeriodIntegral.
-/
def mainPeriodIntegrableStatement (f : AddMonoidAlgebra ℂ (Lattice n))
    (r : PositiveRadii n) : Prop :=
  ∀ t ∈ periodDisk f r,
    Integrable (fun θ => (1 - t * torusLaurentValue f r θ)⁻¹) (angularMeasure n)

/-- Integration of a Laurent character extracts its zero exponent.
[source] Przyjalkowski2018v2
[locator] Remark 3.3, p. 10, coefficient extraction underlying I_f = Phi_f.
[relation] derived_coefficient_extraction
[status] statement
[scope] The moment uses the actual character and the actual angular measure.
-/
def characterMomentStatement (r : PositiveRadii n) (m : Lattice n) : Prop :=
  (∫ θ, (character m (angularTorusPoint r θ) : ℂ) ∂(angularMeasure n)) =
    if m = 0 then 1 else 0

/-- Integral coefficients agree with the algebraic coefficients.
[source] Przyjalkowski2018v2
[locator] Remark 3.3, p. 10.
[relation] coefficientwise_restatement
[status] statement
[scope] Compares two independently defined constructions; it is not a definitional equality.
-/
def periodCoefficientExtractionStatement (f : AddMonoidAlgebra ℂ (Lattice n))
    (r : PositiveRadii n) : Prop :=
  ∀ d, integratedPeriodCoefficient f r d = periodCoefficient f d

/-- The integral-defined formal series equals the constant-term series.
[source] Przyjalkowski2018v2
[locator] Remark 3.3, p. 10.
[relation] restatement
[status] statement
[scope] This is the formal-series version of the main-period identity, not its proof.
-/
def integratedPeriodSeriesStatement (f : AddMonoidAlgebra ℂ (Lattice n))
    (r : PositiveRadii n) : Prop :=
  integratedPeriodSeries f r = constantTermSeries f

/-- The coefficient series converges to the integral on the explicit disk.
[source] Przyjalkowski2018v2
[locator] Definition 3.2 and Remark 3.3, p. 10.
[relation] analytic_refinement_of_formal_identity
[status] statement
[scope] The HasSum conclusion states both convergence and the integral/sum interchange.
-/
def mainPeriodHasSumStatement (f : AddMonoidAlgebra ℂ (Lattice n))
    (r : PositiveRadii n) : Prop :=
  ∀ t ∈ periodDisk f r,
    HasSum (fun d : ℕ => periodCoefficient f d * t ^ d) (mainPeriodIntegral f r t)

/-- The convergence domain contains a neighborhood of zero.
[source] Przyjalkowski2018v2
[locator] Definition 3.2, p. 10, local interpretation of the period series.
[relation] derived_local_well_definedness
[status] statement
[scope] The radius may depend on f and on the chosen positive radii.
-/
def periodDiskNeighborhoodStatement (f : AddMonoidAlgebra ℂ (Lattice n))
    (r : PositiveRadii n) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℂ, ‖t‖ < ε → t ∈ periodDisk f r

/-- Radius independence where both integral expansions converge.
[source] Przyjalkowski2018v2
[locator] Definition 3.2 and Remark 3.3, p. 10.
[relation] derived_well_definedness
[status] statement
[scope] Does not claim global single-valued equality after analytic continuation around singularities.
-/
def mainPeriodRadiusIndependentStatement (f : AddMonoidAlgebra ℂ (Lattice n))
    (r s : PositiveRadii n) : Prop :=
  ∀ t ∈ periodDisk f r ∩ periodDisk f s,
    mainPeriodIntegral f r t = mainPeriodIntegral f s t

/-- Holomorphic dependence on the period parameter on the explicit disk.
[source] Przyjalkowski2018v2
[locator] Definition 3.2 and Remark 3.3, p. 10, analytic period germ.
[relation] derived_analytic_well_definedness
[status] statement
[scope] Complex differentiability concerns the actual integral function on the specified convergence domain.
-/
def mainPeriodHolomorphicStatement (f : AddMonoidAlgebra ℂ (Lattice n))
    (r : PositiveRadii n) : Prop :=
  DifferentiableOn ℂ (mainPeriodIntegral f r) (periodDisk f r)

/-- The normalization at t=0.
[source] Przyjalkowski2018v2
[locator] Definitions 3.1--3.2 and Remark 3.3, p. 10.
[relation] derived_normalization
[status] statement
[scope] Includes the zero polynomial and dimension zero; no Fano hypothesis is needed.
-/
def mainPeriodAtZeroStatement (f : AddMonoidAlgebra ℂ (Lattice n))
    (r : PositiveRadii n) : Prop :=
  mainPeriodIntegral f r 0 = 1

end Toric.PrzyjalkowskiAnalyticPeriodStatements

