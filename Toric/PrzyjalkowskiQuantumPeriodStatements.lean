module
public import Toric.PrzyjalkowskiPeriodStatements
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Regularization, exponential shifts and finite anticanonical specialization

This file implements the algebraic operations in Definition 2.4 and Section 3
of Przyjalkowski, arXiv:1809.09230v2. It does not construct stable-map moduli,
virtual fundamental classes or Gromov--Witten invariants. The explicitly named
`seriesFromDescendantNumbers` accepts a numerical family, and is an interface
only. In particular its name is not an assertion that the input numbers are GW
invariants. For an actual Fano interpretation the geometric comparison remains
a separate dependency. All declarations ending in Statement are propositions,
not proofs or axioms.

The divisor twist is exp(-D.beta), with the minus sign of Definition 2.4.
The exponential correction is performed BEFORE factorial regularization.
-/

@[expose] public noncomputable section
namespace Toric.PrzyjalkowskiQuantumPeriodStatements
open PrzyjalkowskiPeriodStatements

/-- Multiply the d-th coefficient by d!.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] definition; actual mathematical object.
[scope] Actual complex power series; no geometric GW interpretation is built into this operation.
-/
def factorialRegularize (s : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun d => (Nat.factorial d : ℂ) * PowerSeries.coeff d s)

/-- Divide the d-th coefficient by d!.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] definition; actual mathematical object.
[scope] Actual complex power series; no geometric GW interpretation is built into this operation.
-/
def factorialDeregularize (s : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun d => PowerSeries.coeff d s / (Nat.factorial d : ℂ))

/-- The formal exponential exp(ct), defined coefficientwise.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] CCGK2016 Section B, exponential correction; Mathlib PowerSeries.mk.
[relation] derived_algebraic_interface
[status] definition; actual mathematical object.
[scope] Actual complex power series; no geometric GW interpretation is built into this operation.
-/
def formalExponential (c : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun d => c ^ d / (Nat.factorial d : ℂ))

/-- The exponential generating function of constant terms of powers.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 3.1 and binomial expansion of a constant shift.
[relation] derived_algebraic_interface
[status] definition; actual mathematical object.
[scope] Actual complex power series; no geometric GW interpretation is built into this operation.
-/
def exponentialConstantTermSeries {n : ℕ} (f : LaurentAlgebra ℂ n) : PowerSeries ℂ :=
  factorialDeregularize (constantTermSeries f)

/-- Remove precisely the constant Laurent monomial.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] CCGK2016 Section B; normalization of Laurent mirrors with vanishing linear period term.
[relation] derived_algebraic_interface
[status] definition; actual mathematical object.
[scope] An actual Laurent polynomial; the coefficient subtraction is not a chosen period normalization.
-/
def normalizePotential {n : ℕ} (f : LaurentAlgebra ℂ n) : LaurentAlgebra ℂ n :=
  f - algebraMap ℂ (LaurentAlgebra ℂ n) (constantTerm f)

/-- The shift on ordinary constant-term series obtained through exponential generating series.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] definition; actual mathematical object.
[scope] Actual complex power series; no geometric GW interpretation is built into this operation.
-/
def regularizedExponentialShift (c : ℂ) (s : PowerSeries ℂ) : PowerSeries ℂ :=
  factorialRegularize (formalExponential c * factorialDeregularize s)

/-- The coefficient specification of regularization.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] statement; proposition defined, no proof supplied.
[scope] Actual complex power series; no geometric GW interpretation is built into this operation.
-/
def factorialRegularizationCoefficientStatement (s : PowerSeries ℂ) (d : ℕ) : Prop :=
  PowerSeries.coeff d (factorialRegularize s) = (Nat.factorial d : ℂ) * PowerSeries.coeff d s

/-- The coefficient specification of inverse regularization.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] statement; proposition defined, no proof supplied.
[scope] Actual complex power series; no geometric GW interpretation is built into this operation.
-/
def factorialDeregularizationCoefficientStatement (s : PowerSeries ℂ) (d : ℕ) : Prop :=
  PowerSeries.coeff d (factorialDeregularize s) = PowerSeries.coeff d s / (Nat.factorial d : ℂ)

/-- The two coefficient operations are inverse in this order.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] statement; proposition defined, no proof supplied.
[scope] Actual complex power series; no geometric GW interpretation is built into this operation.
-/
def regularizeDeregularizeStatement (s : PowerSeries ℂ) : Prop :=
  factorialRegularize (factorialDeregularize s) = s

/-- The two coefficient operations are inverse in the other order.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] statement; proposition defined, no proof supplied.
[scope] Actual complex power series; no geometric GW interpretation is built into this operation.
-/
def deregularizeRegularizeStatement (s : PowerSeries ℂ) : Prop :=
  factorialDeregularize (factorialRegularize s) = s

/-- Factorial regularization is injective over the complex numbers.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] statement; proposition defined, no proof supplied.
[scope] Actual complex power series; no geometric GW interpretation is built into this operation.
-/
def regularizationInjectiveStatement : Prop :=
  Function.Injective factorialRegularize

/-- The formal exponential addition formula.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] statement; proposition defined, no proof supplied.
[scope] Actual complex power series; no geometric GW interpretation is built into this operation.
-/
def formalExponentialAddStatement (c d : ℂ) : Prop :=
  formalExponential (c + d) = formalExponential c * formalExponential d

/-- The opposite exponential is the multiplicative inverse.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] statement; proposition defined, no proof supplied.
[scope] Actual complex power series; no geometric GW interpretation is built into this operation.
-/
def formalExponentialInverseStatement (c : ℂ) : Prop :=
  formalExponential c * formalExponential (-c) = 1

/-- The normalized Laurent polynomial has zero constant coefficient.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] statement; proposition defined, no proof supplied.
[scope] Actual complex power series; no geometric GW interpretation is built into this operation.
-/
def normalizedConstantTermStatement {n : ℕ} (f : LaurentAlgebra ℂ n) : Prop :=
  constantTerm (normalizePotential f) = 0

/-- Constant shifting gives the finite binomial transform.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 3.1; binomial expansion in the commutative Laurent algebra.
[relation] derived_algebraic_interface
[status] statement; proposition defined, no proof supplied.
[scope] Actual complex power series; no geometric GW interpretation is built into this operation.
-/
def constantShiftBinomialStatement {n : ℕ} (f : LaurentAlgebra ℂ n) (c : ℂ) (d : ℕ) : Prop :=
  periodCoefficient (f + algebraMap ℂ (LaurentAlgebra ℂ n) c) d =
    ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℂ) * c ^ (d - j) * periodCoefficient f j

/-- A constant shift multiplies the exponential period by exp(ct).

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] statement; proposition defined, no proof supplied.
[scope] Actual complex power series; no geometric GW interpretation is built into this operation.
-/
def constantShiftExponentialStatement {n : ℕ} (f : LaurentAlgebra ℂ n) (c : ℂ) : Prop :=
  exponentialConstantTermSeries (f + algebraMap ℂ (LaurentAlgebra ℂ n) c) =
    formalExponential c * exponentialConstantTermSeries f

/-- The exact transformation from the raw potential to the normalized period.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] statement; proposition defined, no proof supplied.
[scope] Actual complex power series; no geometric GW interpretation is built into this operation.
-/
def normalizedPeriodStatement {n : ℕ} (f : LaurentAlgebra ℂ n) : Prop :=
  constantTermSeries (normalizePotential f) =
    regularizedExponentialShift (-constantTerm f) (constantTermSeries f)

/-- Ordinary coefficients undergo a binomial transform, not multiplication by exp(ct).

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] statement; proposition defined, no proof supplied.
[scope] Actual complex power series; no geometric GW interpretation is built into this operation.
-/
def regularizedShiftCoefficientStatement (s : PowerSeries ℂ) (c : ℂ) (d : ℕ) : Prop :=
  PowerSeries.coeff d (regularizedExponentialShift c s) =
    ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℂ) * c ^ (d - j) * PowerSeries.coeff j s

/-- The anticanonical degree of a nonnegative multidegree.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] definition; actual mathematical object.
[scope] A finite-coordinate numerical model, not the homology group or Mori cone of a variety.
-/
def weightedDegree {r : ℕ} (κ β : Fin r → ℕ) : ℕ :=
  ∑ i, κ i * β i

/-- A finite explicit box containing all nonnegative multidegrees of bounded positive weighted degree.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] definition; actual mathematical object.
[scope] The box is actual finite data; positive weights are needed in its completeness theorem.
-/
def degreeBox (r d : ℕ) : Finset (Fin r → ℕ) :=
  (Finset.univ : Finset (Fin r → Fin (d + 1))).image (fun b i => (b i).val)

/-- The finite fiber used for anticanonical specialization.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] definition; actual mathematical object.
[scope] For strictly positive κ this equals the full degree fiber; that fact is separately stated.
-/
def degreeFiber {r : ℕ} (κ : Fin r → ℕ) (d : ℕ) : Finset (Fin r → ℕ) :=
  (degreeBox r d).filter (fun β => weightedDegree κ β = d)

/-- Positive weights make the finite box exhaustive.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] statement; proposition defined, no proof supplied.
[scope] This is the well-definedness obligation for finite coefficient sums.
-/
def degreeFiberMembershipStatement {r : ℕ} (κ : Fin r → ℕ) (hκ : ∀ i, 0 < κ i) (d : ℕ) (β : Fin r → ℕ) : Prop :=
  β ∈ degreeFiber κ d ↔ weightedDegree κ β = d

/-- The divisor twist exp(-D.beta), retaining the sign in the source.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] definition; actual mathematical object.
[scope] The pairing is explicitly computed in coordinates; no geometric Picard basis is asserted.
-/
def divisorWeight {r : ℕ} (D : Fin r → ℂ) (β : Fin r → ℕ) : ℂ :=
  Complex.exp (- ∑ i, D i * (β i : ℂ))

/-- The actual finite sum defining one coefficient of a divisor-twisted specialization.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] definition; actual mathematical object.
[scope] Numerical input only; strict positivity of κ is required to identify this with the complete degree fiber.
-/
def specializedCoefficient {r : ℕ} (κ : Fin r → ℕ) (D : Fin r → ℂ)
    (a : (Fin r → ℕ) → ℂ) (d : ℕ) : ℂ :=
  ∑ β ∈ degreeFiber κ d, divisorWeight D β * a β

/-- Coefficientwise anticanonical specialization of a numerical multiseries.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] definition; actual mathematical object.
[scope] This operation can be applied to geometric coefficients only once those coefficients are independently constructed.
-/
def anticanonicalSpecialization {r : ℕ} (κ : Fin r → ℕ) (D : Fin r → ℂ)
    (a : (Fin r → ℕ) → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (specializedCoefficient κ D a)

/-- Select the degree-minus-two one-point descendant, with unstable low degrees set to zero.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] definition; actual mathematical object.
[scope] The input desc is a numerical family. This is not a definition of Gromov--Witten invariants or a replacement for their virtual fundamental class.
-/
def descendantPointCoefficient {r : ℕ} (κ : Fin r → ℕ)
    (desc : (Fin r → ℕ) → ℕ → ℂ) (β : Fin r → ℕ) : ℂ :=
  if β = 0 then 1 else if 2 ≤ weightedDegree κ β then
    desc β (weightedDegree κ β - 2) else 0

/-- Assemble a numerical candidate for the scalar one-point series.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] definition; actual mathematical object.
[scope] Explicit interface, not a construction of the geometric I-series of Definition 2.4.
-/
def seriesFromDescendantNumbers {r : ℕ} (κ : Fin r → ℕ) (D : Fin r → ℂ)
    (desc : (Fin r → ℕ) → ℕ → ℂ) : PowerSeries ℂ :=
  anticanonicalSpecialization κ D (descendantPointCoefficient κ desc)

/-- Regularize the explicitly numerical descendant interface.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] definition; actual mathematical object.
[scope] The same unresolved stable-map and virtual-class dependencies apply.
-/
def regularizedSeriesFromDescendantNumbers {r : ℕ} (κ : Fin r → ℕ) (D : Fin r → ℂ)
    (desc : (Fin r → ℕ) → ℕ → ℂ) : PowerSeries ℂ :=
  factorialRegularize (seriesFromDescendantNumbers κ D desc)

/-- The zero divisor contributes no exponential twist.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] statement; proposition defined, no proof supplied.
[scope] Actual complex power series; no geometric GW interpretation is built into this operation.
-/
def divisorWeightZeroStatement {r : ℕ} (β : Fin r → ℕ) : Prop :=
  divisorWeight (0 : Fin r → ℂ) β = 1

/-- Addition of divisors multiplies the twists.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] statement; proposition defined, no proof supplied.
[scope] Actual complex power series; no geometric GW interpretation is built into this operation.
-/
def divisorWeightAddStatement {r : ℕ} (D E : Fin r → ℂ) (β : Fin r → ℕ) : Prop :=
  divisorWeight (D + E) β = divisorWeight D β * divisorWeight E β

/-- The numerical series has constant coefficient one for positive weights.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] statement; proposition defined, no proof supplied.
[scope] A theorem target about the finite construction, independent of any GW interpretation.
-/
def numericalSeriesConstantTermStatement {r : ℕ} (κ : Fin r → ℕ) (hκ : ∀ i, 0 < κ i)
    (D : Fin r → ℂ) (desc : (Fin r → ℕ) → ℕ → ℂ) : Prop :=
  PowerSeries.coeff 0 (seriesFromDescendantNumbers κ D desc) = 1

/-- The descendant convention forces the linear coefficient to vanish.

[source] Przyjalkowski2018v2; CoatesCortiGalkinKasprzyk2016
[locator] Definition 2.4, arXiv pp.6-7; CCGK2016 Section B.
[relation] derived_algebraic_interface
[status] statement; proposition defined, no proof supplied.
[scope] This records the explicit convention in the numerical interface.
-/
def numericalSeriesLinearTermStatement {r : ℕ} (κ : Fin r → ℕ) (hκ : ∀ i, 0 < κ i)
    (D : Fin r → ℂ) (desc : (Fin r → ℕ) → ℕ → ℂ) : Prop :=
  PowerSeries.coeff 1 (seriesFromDescendantNumbers κ D desc) = 0

end Toric.PrzyjalkowskiQuantumPeriodStatements
