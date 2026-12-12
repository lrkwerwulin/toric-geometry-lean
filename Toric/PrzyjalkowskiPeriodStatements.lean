module
public import Toric.Torus
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Laurent constant-term series and formal differential equations

The coefficient series of Przyjalkowski, *Toric Landau--Ginzburg Models*,
arXiv:1809.09230v2, Definition 3.1, is implemented in the actual power-series
ring. The coefficient ring is generalized from C to a commutative ring when
the construction is purely algebraic. The existing lattice, characters,
Laurent algebra maps and evaluation from `Toric` are reused.

The formal Euler operator is `X * PowerSeries.derivative`. A finite family of
polynomials acts on a power series by left polynomial multiplication followed
by iterated Euler operators. This gives a precise target language for the
Picard--Fuchs assertion in Theorem 3.4; no existence theorem, period integral,
regular singularity, or Gromov--Witten construction is supplied here.

The series is not defined by an analytic integral. Remark 3.3 identifies the
constant-term series with the main period analytically; that comparison is a
separate dependency. Equality targets below concern the actual formal series.
Every name ending in `Statement` is a proposition definition, not a proof.
-/

@[expose] public noncomputable section

namespace Toric.PrzyjalkowskiPeriodStatements

variable {k : Type*} [CommRing k] {n : ℕ}

/-- Laurent polynomials with the existing coordinate lattice as exponent group.

[source] ToricLocal20261125
[locator] Toric/Semigroup.lean, Lattice and chi; Toric/Torus.lean, evaluateLaurent.
[relation] reuse
[status] definition; abbreviation of the actual existing group algebra.
[scope] Any commutative coefficient ring; exponents are Fin n -> Z, not formal labels.
-/
abbrev LaurentAlgebra (k : Type*) [CommRing k] (n : ℕ) :=
  AddMonoidAlgebra k (Lattice n)

/-- The coefficient of the zero exponent in an actual Laurent polynomial.

[source] Przyjalkowski2018v2
[locator] Paragraph preceding Definition 3.1, p. 10, coefficient [f]_0 of the Laurent monomial 1.
[relation] definition_generalization
[status] definition; actual coefficient extraction.
[scope] Extends the algebraic definition from complex coefficients to a commutative ring.
-/
def constantTerm (f : LaurentAlgebra k n) : k :=
  f.coeff 0

/-- The d-th constant-term coefficient, obtained by taking the d-th algebra power.

[source] Przyjalkowski2018v2
[locator] Paragraph preceding Definition 3.1 and Definition 3.1, p. 10, the coefficient [f^i]_0.
[relation] definition_generalization
[status] definition; actual algebra power followed by coefficient extraction.
[scope] The power zero is included; this is not a freely chosen coefficient sequence.
-/
def periodCoefficient (f : LaurentAlgebra k n) (d : ℕ) : k :=
  constantTerm (f ^ d)

/-- The actual formal power series whose coefficients are constant terms of powers.

[source] Przyjalkowski2018v2
[locator] Definition 3.1, p. 10, Phi_f = sum_i [f^i]_0 t^i.
[relation] definition_generalization
[status] definition; object of the actual Mathlib power-series ring.
[scope] Formal series only; no convergence, integral comparison or Gromov--Witten interpretation.
-/
def constantTermSeries (f : LaurentAlgebra k n) : PowerSeries k :=
  PowerSeries.mk (periodCoefficient f)

/-- Substitution of monomials induced by an invertible change of the exponent lattice.

[source] ToricLocal20261125
[locator] Toric/Semigroup.lean, algebraMapOf and algebraMapOf_chi.
[relation] reuse
[status] definition; actual algebra homomorphism.
[scope] An additive lattice equivalence is used, so no exponent is collapsed to zero.
-/
def monomialSubstitution (e : Lattice n ≃+ Lattice n) :
    LaurentAlgebra k n →ₐ[k] LaurentAlgebra k n :=
  algebraMapOf e.toAddMonoidHom

/-- The corresponding change of torus coordinates, by evaluating the new basis characters.

[source] ToricLocal20261125
[locator] Toric/Torus.lean, Torus and character; Toric/LatticeTorusStatements.lean, lattice characters.
[relation] derived
[status] definition; actual map on units-valued torus points.
[scope] Coordinate i becomes chi^(e(e_i)); substitution and evaluation compatibility is a separate target.
-/
def torusCoordinateChange (e : Lattice n ≃+ Lattice n) (t : Torus k n) :
    Torus k n :=
  fun i => character (e (Pi.single i 1)) t

/-- The Euler differential operator D = t d/dt on actual formal power series.

[source] Przyjalkowski2007Published
[locator] Section 2.1 (Quantum side), p. 716, D = t(d/dt).
[relation] algebraic_interface
[status] definition; composition of Mathlib formal differentiation and multiplication by X.
[scope] Acts on PowerSeries k; it does not refer to an analytic function or connection.
-/
def formalEulerOperator (s : PowerSeries k) : PowerSeries k :=
  PowerSeries.X * PowerSeries.derivative s

/-- Iterating the actual Euler operator, with zeroth iterate the identity.

[source] Przyjalkowski2007Published
[locator] Section 2.1 (Quantum side), p. 716, differential operators in D = t(d/dt).
[relation] auxiliary
[status] definition; actual finite functional iteration.
[scope] The iteration index is a natural number, including zero.
-/
def iterateFormalEuler (j : ℕ) (s : PowerSeries k) : PowerSeries k :=
  (formalEulerOperator^[j]) s

/-- A finite polynomial-coefficient Euler differential operator acting on a series.

[source] Przyjalkowski2007Published
[locator] Section 2.1 (Quantum side), p. 716, scalar differential operators written in D = t(d/dt).
[relation] algebraic_interface
[status] definition; actual finite sum in the power-series ring.
[scope] Auxiliary scalar-ODE encoding. Coefficients are on the left: sum_j a_j(t) D^j(s); no commuting t past D is assumed.
-/
def polynomialEulerOperator (a : ℕ →₀ Polynomial k) (s : PowerSeries k) :
    PowerSeries k :=
  a.sum (fun j p => (p : PowerSeries k) * iterateFormalEuler j s)

/-- The existence of a nonzero polynomial coefficient array annihilating a formal series.

[source] Przyjalkowski2018v2
[locator] Theorem 3.4, p. 10; original cited argument in Przyjalkowski2007Published.
[relation] algebraic_interface
[status] definition; target predicate, with no existence proof supplied.
[scope] Nonzero means a nonzero finite coefficient array. Characteristic-zero and geometric hypotheses belong to each existence statement; this predicate alone is not a Picard--Fuchs theorem.
-/
def HasPolynomialEulerEquation (s : PowerSeries k) : Prop :=
  ∃ a : ℕ →₀ Polynomial k, a ≠ 0 ∧ polynomialEulerOperator a s = 0

/-- Coefficient extraction at zero sends the zero Laurent polynomial to zero.

[source] MathlibPinned
[locator] AddMonoidAlgebra coefficient API; coefficient of zero.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] A coefficient law for the actual group algebra.
-/
def constantTermZeroStatement : Prop :=
  constantTerm (0 : LaurentAlgebra k n) = 0

/-- The multiplicative identity has constant term one.

[source] Przyjalkowski2018v2
[locator] Definition 3.1, p. 10, the i = 0 coefficient of Phi_f.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Valid also for zero-dimensional exponent lattices and the zero coefficient ring.
-/
def constantTermOneStatement : Prop :=
  constantTerm (1 : LaurentAlgebra k n) = 1

/-- Constant-term extraction is additive.

[source] MathlibPinned
[locator] AddMonoidAlgebra coefficient API; coefficient of a sum.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Additivity only; constant-term extraction is generally not multiplicative.
-/
def constantTermAddStatement (f g : LaurentAlgebra k n) : Prop :=
  constantTerm (f + g) = constantTerm f + constantTerm g

/-- The convolution formula for the constant term of a product.

[source] MathlibPinned
[locator] AddMonoidAlgebra multiplication, finite-support convolution at the zero exponent.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] The second exponent is -m; the sum uses the actual coefficient support of f.
-/
def constantTermProductStatement (f g : LaurentAlgebra k n) : Prop :=
  constantTerm (f * g) = ∑ m ∈ f.coeff.support, f.coeff m * g.coeff (-m)

/-- The zeroth period coefficient is one.

[source] Przyjalkowski2018v2
[locator] Definition 3.1, p. 10, i = 0 and f^0 = 1.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] No nonzero or nondegeneracy hypothesis on f is required.
-/
def periodCoefficientZeroStatement (f : LaurentAlgebra k n) : Prop :=
  periodCoefficient f 0 = 1

/-- The first period coefficient is the constant term of f itself.

[source] Przyjalkowski2018v2
[locator] Definition 3.1, p. 10, i = 1.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Identifies a coefficient of the constructed series; does not impose normalization on f.
-/
def periodCoefficientOneStatement (f : LaurentAlgebra k n) : Prop :=
  periodCoefficient f 1 = constantTerm f

/-- The actual power-series coefficient equals the specified constant term of a power.

[source] Przyjalkowski2018v2
[locator] Definition 3.1, p. 10; Mathlib PowerSeries.mk and coeff_mk.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] This verifies the defining formal-series coefficient specification.
-/
def constantTermSeriesCoefficientStatement (f : LaurentAlgebra k n) (d : ℕ) : Prop :=
  PowerSeries.coeff d (constantTermSeries f) = periodCoefficient f d

/-- Equality of the constructed formal periods is exactly equality of all constant terms.

[source] Przyjalkowski2018v2
[locator] Definition 3.1 and Remark 3.3, p. 10; formal coefficient criterion from Mathlib PowerSeries.ext.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Formal coefficient equality only; no analytic integral comparison or quantum I-series is assumed.
-/
def constantTermSeriesEqualityStatement (f g : LaurentAlgebra k n) : Prop :=
  constantTermSeries f = constantTermSeries g ↔
    ∀ d : ℕ, periodCoefficient f d = periodCoefficient g d

/-- A monomial changes its exponent by the specified lattice equivalence.

[source] ToricLocal20261125
[locator] Toric/Semigroup.lean, algebraMapOf_chi.
[relation] specialization
[status] statement; target proposition defined, no proof supplied.
[scope] Uses the existing chi monomial and actual algebraMapOf construction.
-/
def monomialSubstitutionCharacterStatement (e : Lattice n ≃+ Lattice n)
    (m : Lattice n) : Prop :=
  monomialSubstitution (k := k) e (chi m) = chi (e m)

/-- Laurent evaluation commutes with the stated contravariant change of torus coordinates.

[source] ToricLocal20261125
[locator] Toric/Torus.lean, evaluateLaurent_chi and character; Toric/Semigroup.lean, algebraMapOf_chi.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Fixes the direction of the coordinate change; the same e transforms exponents in the substituted polynomial.
-/
def monomialSubstitutionEvaluationStatement (e : Lattice n ≃+ Lattice n)
    (f : LaurentAlgebra k n) (t : Torus k n) : Prop :=
  evaluateLaurent t (monomialSubstitution e f) =
    evaluateLaurent (torusCoordinateChange e t) f

/-- The inverse lattice map induces the inverse substitution on the actual Laurent algebra.

[source] ToricLocal20261125
[locator] Toric/Semigroup.lean, algebraMapOf_comp and the additive-equivalence inverse laws.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Both composite directions are stated, without introducing an unverified algebra-equivalence certificate.
-/
def monomialSubstitutionInverseStatement (e : Lattice n ≃+ Lattice n)
    (f : LaurentAlgebra k n) : Prop :=
  monomialSubstitution e.symm (monomialSubstitution e f) = f ∧
    monomialSubstitution e (monomialSubstitution e.symm f) = f

/-- An invertible exponent change preserves the zero-exponent coefficient.

[source] Przyjalkowski2018v2
[locator] Definition 3.1, p. 10, combined with the integral monomial-coordinate change of the Laurent ring.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] The claim is for lattice automorphisms, not arbitrary monomial substitutions or birational mutations.
-/
def constantTermMonomialSubstitutionStatement (e : Lattice n ≃+ Lattice n)
    (f : LaurentAlgebra k n) : Prop :=
  constantTerm (monomialSubstitution e f) = constantTerm f

/-- Every constant term of a power is invariant under invertible monomial coordinates.

[source] Przyjalkowski2018v2
[locator] Definition 3.1, p. 10; algebra-map preservation of powers.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Invariance under exponent-lattice equivalences only; no mutation theorem is asserted.
-/
def periodCoefficientMonomialSubstitutionStatement (e : Lattice n ≃+ Lattice n)
    (f : LaurentAlgebra k n) (d : ℕ) : Prop :=
  periodCoefficient (monomialSubstitution e f) d = periodCoefficient f d

/-- Invertible monomial coordinate changes preserve the complete formal constant-term series.

[source] Przyjalkowski2018v2
[locator] Definition 3.1 and Remark 3.3, p. 10; formal coefficient equality.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] A formal algebraic assertion; analytic periods and their cycles remain separate.
-/
def constantTermSeriesMonomialSubstitutionStatement (e : Lattice n ≃+ Lattice n)
    (f : LaurentAlgebra k n) : Prop :=
  constantTermSeries (monomialSubstitution e f) = constantTermSeries f

/-- Scaling f by c multiplies the d-th constant term by c^d.

[source] Przyjalkowski2018v2
[locator] Definition 3.1, p. 10, applied to the scalar multiple c f.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Any scalar in the commutative coefficient ring, including zero; no normalization is imposed.
-/
def periodCoefficientScalingStatement (c : k) (f : LaurentAlgebra k n) (d : ℕ) : Prop :=
  periodCoefficient (c • f) d = c ^ d * periodCoefficient f d

/-- Scaling the Laurent polynomial corresponds to rescaling the formal period variable.

[source] Przyjalkowski2018v2
[locator] Definition 3.1, p. 10; Mathlib PowerSeries.rescale and coeff_rescale.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] The right side is the actual ring endomorphism t -> c t on formal power series.
-/
def constantTermSeriesScalingStatement (c : k) (f : LaurentAlgebra k n) : Prop :=
  constantTermSeries (c • f) = PowerSeries.rescale c (constantTermSeries f)

/-- The Euler operator multiplies the d-th coefficient by d.

[source] MathlibPinned
[locator] Mathlib/RingTheory/PowerSeries/Derivative.lean, coeff_derivative; PowerSeries.coeff_succ_X_mul and coeff_zero_X_mul.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Includes degree zero; the derivative is the actual Mathlib formal derivation.
-/
def formalEulerCoefficientStatement (s : PowerSeries k) (d : ℕ) : Prop :=
  PowerSeries.coeff d (formalEulerOperator s) = (d : k) * PowerSeries.coeff d s

/-- The j-th Euler iterate multiplies the d-th coefficient by d^j.

[source] MathlibPinned
[locator] PowerSeries.coeff_derivative and Function.iterate; iteration of the Euler coefficient formula.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Includes j = 0 and d = 0 using the standard ring convention 0^0 = 1.
-/
def iterateFormalEulerCoefficientStatement (s : PowerSeries k) (j d : ℕ) : Prop :=
  PowerSeries.coeff d (iterateFormalEuler j s) = (d : k) ^ j * PowerSeries.coeff d s

/-- The coefficient recurrence imposed by the actual polynomial Euler operator.

[source] Przyjalkowski2007Published
[locator] Section 2.1 (Quantum side), p. 716; auxiliary coefficient expansion for D = t(d/dt).
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] A finite sum over actual nonzero operator coefficients and r <= d; multiplication order is fixed.
-/
def polynomialEulerCoefficientStatement (a : ℕ →₀ Polynomial k)
    (s : PowerSeries k) (d : ℕ) : Prop :=
  PowerSeries.coeff d (polynomialEulerOperator a s) =
    ∑ j ∈ a.support, ∑ r ∈ Finset.range (d + 1),
      (a j).coeff r * (((d - r : ℕ) : k) ^ j) * PowerSeries.coeff (d - r) s

/-- The Euler operator satisfies the Leibniz rule on the actual power-series ring.

[source] MathlibPinned
[locator] Mathlib/RingTheory/PowerSeries/Derivative.lean, PowerSeries.derivative as a Derivation.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] This is a formal differential-algebra law, not a geometric Gauss--Manin construction.
-/
def formalEulerLeibnizStatement (s u : PowerSeries k) : Prop :=
  formalEulerOperator (s * u) = formalEulerOperator s * u + s * formalEulerOperator u

end Toric.PrzyjalkowskiPeriodStatements

