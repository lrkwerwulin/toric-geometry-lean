module
public import Toric.PrzyjalkowskiPicardFuchsStatements
public import Toric.PrzyjalkowskiAnalyticPeriodStatements
public import Toric.PrzyjalkowskiGeometryStatements
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Actual pole-controlled algebraic Picard--Fuchs relations

For D=1-t*f, the actual ring is C[x_1^±,...,x_n^±][t,D^-1].
The logarithmic coordinate derivatives and parameter derivative are explicitly
extended by the quotient rule using Mathlib localization representatives.
The top relative de Rham quotient is the quotient by the span of the actual
logarithmic coordinate derivatives. Picard--Fuchs relations are annihilators
of the actual class of D^-1 in this quotient, not arbitrary annihilators of
a supplied numeric power series. Comparison with the intrinsic sheaf de Rham
Gauss--Manin construction of the hypersurface pencil remains a separate gap.
The exactness-certificate formulation follows Lairez 2015, Introduction (2).
-/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Toric.PrzyjalkowskiAlgebraicPicardFuchsStatements
open PrzyjalkowskiPeriodStatements PrzyjalkowskiPicardFuchsStatements
open PrzyjalkowskiGeometryStatements PrzyjalkowskiAnalyticPeriodStatements
open FanoMirrorStatements
variable {n : ℕ}

/-- Polynomial-parameter Laurent ring.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] definition
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
abbrev PencilAmbient (n : ℕ) := Polynomial (LaurentAlgebra ℂ n)

/-- The equation of the hypersurface pencil in reciprocal-value parameter t.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] definition
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def pencilEquation (f : LaurentAlgebra ℂ n) : PencilAmbient n :=
  1 - Polynomial.X * Polynomial.C f

/-- The actual algebra of the complement of that pencil.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] definition
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
abbrev PencilComplementRing (f : LaurentAlgebra ℂ n) :=
  Localization.Away (pencilEquation f)

/-- Actual ambient-to-complement inclusion.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] definition
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def pencilLocalization (f : LaurentAlgebra ℂ n) :
    PencilAmbient n →+* PencilComplementRing f := algebraMap _ _

/-- The actual parameter coefficient map.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] definition
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def pencilParameterMap (f : LaurentAlgebra ℂ n) :
    Polynomial ℂ →+* PencilComplementRing f :=
  (pencilLocalization f).comp (Polynomial.mapRingHom (algebraMap ℂ (LaurentAlgebra ℂ n)))

/-- The actual affine scheme complement.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] definition
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def pencilComplementScheme (f : LaurentAlgebra ℂ n) : Scheme.{0} :=
  Spec (CommRingCat.of (PencilComplementRing f))

/-- The morphism of the pencil complement to the parameter affine line.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] definition
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def pencilComplementProjection (f : LaurentAlgebra ℂ n) :
    pencilComplementScheme f ⟶ affineLine ℂ :=
  Spec.map (CommRingCat.ofHom (pencilParameterMap f))

/-- The top-form coefficient 1/(1-tf).
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] definition
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def pencilPeriodFormCoefficient (f : LaurentAlgebra ℂ n) : PencilComplementRing f :=
  IsLocalization.Away.invSelf (pencilEquation f)

/-- The actual logarithmic coordinate derivative on the ambient coefficient polynomial ring.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] definition
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def ambientLogDerivative (j : Fin n) (p : PencilAmbient n) : PencilAmbient n :=
  p.sum (fun d a => Polynomial.monomial d (logarithmicDerivative j a))

/-- The actual parameter derivative on the ambient ring.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] definition
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def ambientParameterDerivative (p : PencilAmbient n) : PencilAmbient n :=
  Polynomial.derivative p

/-- Quotient-rule expression on a chosen actual localization representative.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] definition
[scope] This auxiliary operation is allowed for any function δ; derivation laws below are asserted only for the explicit coordinate/parameter derivatives.
-/
def quotientRuleDerivative (f : LaurentAlgebra ℂ n)
    (δ : PencilAmbient n → PencilAmbient n) (q : PencilComplementRing f) : PencilComplementRing f :=
  let p := IsLocalization.sec (Submonoid.powers (pencilEquation f)) q
  IsLocalization.mk' (PencilComplementRing f)
    (δ p.1 * p.2.val - p.1 * δ p.2.val) (p.2*p.2)

/-- Actual localized logarithmic derivative.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] definition
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def localizedLogDerivative (f : LaurentAlgebra ℂ n) (j : Fin n) :
    PencilComplementRing f → PencilComplementRing f :=
  quotientRuleDerivative f (ambientLogDerivative j)

/-- Actual localized parameter derivative.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] definition
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def localizedParameterDerivative (f : LaurentAlgebra ℂ n) :
    PencilComplementRing f → PencilComplementRing f :=
  quotientRuleDerivative f ambientParameterDerivative

/-- The actual submodule of top-form coefficients arising from exact relative forms.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] definition
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def exactTopCoefficients (f : LaurentAlgebra ℂ n) : Submodule ℂ (PencilComplementRing f) :=
  Submodule.span ℂ {q | ∃ j : Fin n, ∃ g : PencilComplementRing f,
    q = localizedLogDerivative f j g}

/-- The actual top relative logarithmic-coordinate de Rham quotient.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] definition
[scope] Coordinate algebraic de Rham presentation of the actual pencil complement. An intrinsic sheaf-hypercohomology comparison is not assumed.
-/
abbrev TopRelativeDeRham (f : LaurentAlgebra ℂ n) :=
  PencilComplementRing f ⧸ exactTopCoefficients f

/-- The actual class map to the top relative quotient.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] definition
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def topRelativeClass (f : LaurentAlgebra ℂ n) :
    PencilComplementRing f →ₗ[ℂ] TopRelativeDeRham f :=
  (exactTopCoefficients f).mkQ

/-- Well-definedness required for the induced parameter connection.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] statement; proposition defined, no proof supplied
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def parameterConnectionDescentStatement (f : LaurentAlgebra ℂ n) : Prop :=
  ∀ a b : PencilComplementRing f, topRelativeClass f a = topRelativeClass f b →
    topRelativeClass f (localizedParameterDerivative f a) =
      topRelativeClass f (localizedParameterDerivative f b)

/-- The actual induced parameter connection on the quotient, after its declared descent theorem.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] definition
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def coordinateGaussManinConnection (f : LaurentAlgebra ℂ n)
    (h : parameterConnectionDescentStatement f) : TopRelativeDeRham f → TopRelativeDeRham f :=
  Quotient.lift (fun a => topRelativeClass f (localizedParameterDerivative f a))
    (fun a b hab => h a b (Quotient.sound hab))

/-- Iterated actual parameter differentiation of the rational period coefficient.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] definition
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def iteratedPeriodFormDerivative (f : LaurentAlgebra ℂ n) (j : ℕ) : PencilComplementRing f :=
  ((localizedParameterDerivative f)^[j]) (pencilPeriodFormCoefficient f)

/-- Applying a polynomial differential operator to the actual rational period form.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] definition
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def operatorOnPeriodForm (f : LaurentAlgebra ℂ n)
    (a : ℕ →₀ Polynomial ℂ) : PencilComplementRing f :=
  a.sum (fun j p => pencilParameterMap f p * iteratedPeriodFormDerivative f j)

/-- An actual pole-controlled exactness certificate for a Picard--Fuchs relation.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] definition
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def HasPicardFuchsCertificate (f : LaurentAlgebra ℂ n)
    (a : ℕ →₀ Polynomial ℂ) : Prop :=
  a ≠ 0 ∧ ∃ g : Fin n → PencilComplementRing f,
    operatorOnPeriodForm f a = ∑ j, localizedLogDerivative f j (g j)

/-- An actual nonzero operator annihilating the geometric rational class in the coordinate quotient.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] definition
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def IsCoordinatePicardFuchsOperator (f : LaurentAlgebra ℂ n)
    (a : ℕ →₀ Polynomial ℂ) : Prop :=
  a ≠ 0 ∧ topRelativeClass f (operatorOnPeriodForm f a) = 0

/-- The pencil denominator is a nonzero polynomial.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] statement; proposition defined, no proof supplied
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def pencilEquationNonzeroStatement (f : LaurentAlgebra ℂ n) : Prop :=
  pencilEquation f ≠ 0

/-- Localized logarithmic differentiation agrees with the quotient rule for every representative.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] statement; proposition defined, no proof supplied
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def localizedLogDerivativeRepresentativeStatement (f : LaurentAlgebra ℂ n) (j : Fin n)
    (p : PencilAmbient n) (s : Submonoid.powers (pencilEquation f)) : Prop :=
  localizedLogDerivative f j (IsLocalization.mk' (PencilComplementRing f) p s) =
    IsLocalization.mk' (PencilComplementRing f)
      (ambientLogDerivative j p * s.val - p * ambientLogDerivative j s.val) (s*s)

/-- Localized parameter differentiation is independent of the chosen representative.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] statement; proposition defined, no proof supplied
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def localizedParameterDerivativeRepresentativeStatement (f : LaurentAlgebra ℂ n)
    (p : PencilAmbient n) (s : Submonoid.powers (pencilEquation f)) : Prop :=
  localizedParameterDerivative f (IsLocalization.mk' (PencilComplementRing f) p s) =
    IsLocalization.mk' (PencilComplementRing f)
      (ambientParameterDerivative p * s.val - p * ambientParameterDerivative s.val) (s*s)

/-- The actual localized logarithmic derivatives are C-linear derivations.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] statement; proposition defined, no proof supplied
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def localizedLogDerivativeLawsStatement (f : LaurentAlgebra ℂ n) (j : Fin n) : Prop :=
  (∀ a b, localizedLogDerivative f j (a+b) = localizedLogDerivative f j a + localizedLogDerivative f j b) ∧
  (∀ (c : ℂ) a, localizedLogDerivative f j (c • a) = c • localizedLogDerivative f j a) ∧
  (∀ a b, localizedLogDerivative f j (a*b) =
    localizedLogDerivative f j a * b + a * localizedLogDerivative f j b)

/-- The actual localized parameter derivative is a C-linear derivation.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] statement; proposition defined, no proof supplied
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def localizedParameterDerivativeLawsStatement (f : LaurentAlgebra ℂ n) : Prop :=
  (∀ a b, localizedParameterDerivative f (a+b) = localizedParameterDerivative f a + localizedParameterDerivative f b) ∧
  (∀ (c : ℂ) a, localizedParameterDerivative f (c • a) = c • localizedParameterDerivative f a) ∧
  (∀ a b, localizedParameterDerivative f (a*b) =
    localizedParameterDerivative f a * b + a * localizedParameterDerivative f b)

/-- Coordinate logarithmic derivatives commute with parameter differentiation.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] statement; proposition defined, no proof supplied
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def localizedDerivativesCommuteStatement (f : LaurentAlgebra ℂ n) (j : Fin n)
    (q : PencilComplementRing f) : Prop :=
  localizedParameterDerivative f (localizedLogDerivative f j q) =
    localizedLogDerivative f j (localizedParameterDerivative f q)

/-- The exact top-form submodule is precisely the sum of the actual derivative images.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] statement; proposition defined, no proof supplied
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def exactTopCoefficientsMembershipStatement (f : LaurentAlgebra ℂ n)
    (q : PencilComplementRing f) : Prop :=
  q ∈ exactTopCoefficients f ↔
    ∃ g : Fin n → PencilComplementRing f, q = ∑ j, localizedLogDerivative f j (g j)

/-- The exactness certificate is equivalent to vanishing of the actual relative de Rham class.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] statement; proposition defined, no proof supplied
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def picardFuchsCertificateClassStatement (f : LaurentAlgebra ℂ n)
    (a : ℕ →₀ Polynomial ℂ) : Prop :=
  HasPicardFuchsCertificate f a ↔ IsCoordinatePicardFuchsOperator f a

/-- Explicit derivatives of the rational period form.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] statement; proposition defined, no proof supplied
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def iteratedPeriodFormFormulaStatement (f : LaurentAlgebra ℂ n) (j : ℕ) : Prop :=
  iteratedPeriodFormDerivative f j =
    (Nat.factorial j : PencilComplementRing f) *
      pencilLocalization f (Polynomial.C (f^j)) * pencilPeriodFormCoefficient f ^ (j+1)

/-- The actual parameter connection acts on the distinguished rational class.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] statement; proposition defined, no proof supplied
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def coordinateConnectionOnPeriodClassStatement (f : LaurentAlgebra ℂ n)
    (h : parameterConnectionDescentStatement f) (j : ℕ) : Prop :=
  ((coordinateGaussManinConnection f h)^[j]) (topRelativeClass f (pencilPeriodFormCoefficient f)) =
    topRelativeClass f (iteratedPeriodFormDerivative f j)

/-- Pole-controlled algebraic Picard--Fuchs relations exist for the actual Laurent pencil.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] statement; proposition defined, no proof supplied
[scope] Finiteness of algebraic de Rham cohomology after passing to C(t), followed by clearing parameter denominators. No Newton-origin-interiority restriction is imposed.
-/
def coordinatePicardFuchsExistenceStatement (f : LaurentAlgebra ℂ n) : Prop :=
  ∃ a : ℕ →₀ Polynomial ℂ, IsCoordinatePicardFuchsOperator f a

/-- Every actual exactness-certified operator annihilates the constant-term period.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] statement; proposition defined, no proof supplied
[scope] The pole restriction is crucial: certificate denominators are powers of 1-tf and torus coordinates, so the standard integration cycles avoid them in the stated period domain.
-/
def certifiedPicardFuchsPeriodStatement (f : LaurentAlgebra ℂ n)
    (a : ℕ →₀ Polynomial ℂ) : Prop :=
  HasPicardFuchsCertificate f a → polynomialDifferentialOperator a (constantTermSeries f) = 0

/-- The coordinate de Rham Picard--Fuchs operator annihilates the actual integrated formal period.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction, equation (2), and Section 6; Przyjalkowski Theorem 3.4.
[relation] explicit_pole_controlled_algebraic_de_rham_model
[status] statement; proposition defined, no proof supplied
[scope] Actual principal localization and explicit rational derivatives. No geometric cohomology or Picard--Fuchs operator is supplied as a free parameter.
-/
def coordinatePicardFuchsMainPeriodStatement (f : LaurentAlgebra ℂ n)
    (a : ℕ →₀ Polynomial ℂ) (r : PositiveRadii n) : Prop :=
  IsCoordinatePicardFuchsOperator f a →
    polynomialDifferentialOperator a (integratedPeriodSeries f r) = 0

/-- The pencil denominator becomes a unit in the actual formal power-series ring.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction (2); Przyjalkowski Theorem 3.4 and Remark 3.3; Mathlib Localization.Away.lift and PowerSeries.isUnit_iff_constantCoeff.
[relation] actual_formal_expansion_and_constant_term_period_comparison
[status] proved; elementary constant-coefficient computation
[scope] Actual Taylor expansion of the principal localization at t=0. Constant term is C-linear, not multiplicative; no spurious ring-homomorphism structure is asserted for it.
-/
theorem pencilEquationSeriesIsUnit (f : LaurentAlgebra ℂ n) :
    IsUnit (Polynomial.coeToPowerSeries.ringHom (pencilEquation f)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [pencilEquation]

/-- The actual Taylor expansion map from the pole-controlled localization.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction (2); Przyjalkowski Theorem 3.4 and Remark 3.3; Mathlib Localization.Away.lift and PowerSeries.isUnit_iff_constantCoeff.
[relation] actual_formal_expansion_and_constant_term_period_comparison
[status] definition
[scope] Actual Taylor expansion of the principal localization at t=0. Constant term is C-linear, not multiplicative; no spurious ring-homomorphism structure is asserted for it.
-/
def pencilFormalExpansion (f : LaurentAlgebra ℂ n) :
    PencilComplementRing f →+* PowerSeries (LaurentAlgebra ℂ n) :=
  IsLocalization.Away.lift (pencilEquation f) (pencilEquationSeriesIsUnit f)

/-- Coefficientwise Laurent constant term on actual formal power series.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction (2); Przyjalkowski Theorem 3.4 and Remark 3.3; Mathlib Localization.Away.lift and PowerSeries.isUnit_iff_constantCoeff.
[relation] actual_formal_expansion_and_constant_term_period_comparison
[status] definition
[scope] Actual Taylor expansion of the principal localization at t=0. Constant term is C-linear, not multiplicative; no spurious ring-homomorphism structure is asserted for it.
-/
def coefficientwiseConstantTerm (s : PowerSeries (LaurentAlgebra ℂ n)) : PowerSeries ℂ :=
  PowerSeries.mk (fun d => constantTerm (PowerSeries.coeff d s))

/-- The actual formal period pairing of a rational coefficient with the torus cycle.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction (2); Przyjalkowski Theorem 3.4 and Remark 3.3; Mathlib Localization.Away.lift and PowerSeries.isUnit_iff_constantCoeff.
[relation] actual_formal_expansion_and_constant_term_period_comparison
[status] definition
[scope] Actual Taylor expansion of the principal localization at t=0. Constant term is C-linear, not multiplicative; no spurious ring-homomorphism structure is asserted for it.
-/
def formalTorusPeriod (f : LaurentAlgebra ℂ n)
    (q : PencilComplementRing f) : PowerSeries ℂ :=
  coefficientwiseConstantTerm (pencilFormalExpansion f q)

/-- The Taylor map agrees with polynomial expansion on the actual ambient algebra.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction (2); Przyjalkowski Theorem 3.4 and Remark 3.3; Mathlib Localization.Away.lift and PowerSeries.isUnit_iff_constantCoeff.
[relation] actual_formal_expansion_and_constant_term_period_comparison
[status] statement; proposition defined, no proof supplied
[scope] Actual Taylor expansion of the principal localization at t=0. Constant term is C-linear, not multiplicative; no spurious ring-homomorphism structure is asserted for it.
-/
def pencilFormalExpansionAmbientStatement (f : LaurentAlgebra ℂ n)
    (p : PencilAmbient n) : Prop :=
  pencilFormalExpansion f (pencilLocalization f p) = Polynomial.coeToPowerSeries.ringHom p

/-- The geometric-series coefficients are the actual Laurent powers of f.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction (2); Przyjalkowski Theorem 3.4 and Remark 3.3; Mathlib Localization.Away.lift and PowerSeries.isUnit_iff_constantCoeff.
[relation] actual_formal_expansion_and_constant_term_period_comparison
[status] statement; proposition defined, no proof supplied
[scope] Actual Taylor expansion of the principal localization at t=0. Constant term is C-linear, not multiplicative; no spurious ring-homomorphism structure is asserted for it.
-/
def pencilFormalExpansionPeriodCoefficientStatement (f : LaurentAlgebra ℂ n) (d : ℕ) : Prop :=
  PowerSeries.coeff d (pencilFormalExpansion f (pencilPeriodFormCoefficient f)) = f^d

/-- The formal torus pairing of the actual rational period form is its constant-term series.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction (2); Przyjalkowski Theorem 3.4 and Remark 3.3; Mathlib Localization.Away.lift and PowerSeries.isUnit_iff_constantCoeff.
[relation] actual_formal_expansion_and_constant_term_period_comparison
[status] statement; proposition defined, no proof supplied
[scope] Actual Taylor expansion of the principal localization at t=0. Constant term is C-linear, not multiplicative; no spurious ring-homomorphism structure is asserted for it.
-/
def rationalPeriodConstantTermStatement (f : LaurentAlgebra ℂ n) : Prop :=
  formalTorusPeriod f (pencilPeriodFormCoefficient f) = constantTermSeries f

/-- Taylor expansion commutes with the actual localized parameter derivative.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction (2); Przyjalkowski Theorem 3.4 and Remark 3.3; Mathlib Localization.Away.lift and PowerSeries.isUnit_iff_constantCoeff.
[relation] actual_formal_expansion_and_constant_term_period_comparison
[status] statement; proposition defined, no proof supplied
[scope] Actual Taylor expansion of the principal localization at t=0. Constant term is C-linear, not multiplicative; no spurious ring-homomorphism structure is asserted for it.
-/
def pencilFormalExpansionParameterDerivativeStatement (f : LaurentAlgebra ℂ n)
    (q : PencilComplementRing f) : Prop :=
  pencilFormalExpansion f (localizedParameterDerivative f q) =
    PowerSeries.derivative (pencilFormalExpansion f q)

/-- Taylor coefficients commute with the actual torus logarithmic derivatives.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction (2); Przyjalkowski Theorem 3.4 and Remark 3.3; Mathlib Localization.Away.lift and PowerSeries.isUnit_iff_constantCoeff.
[relation] actual_formal_expansion_and_constant_term_period_comparison
[status] statement; proposition defined, no proof supplied
[scope] Actual Taylor expansion of the principal localization at t=0. Constant term is C-linear, not multiplicative; no spurious ring-homomorphism structure is asserted for it.
-/
def pencilFormalExpansionLogDerivativeStatement (f : LaurentAlgebra ℂ n)
    (j : Fin n) (q : PencilComplementRing f) (d : ℕ) : Prop :=
  PowerSeries.coeff d (pencilFormalExpansion f (localizedLogDerivative f j q)) =
    logarithmicDerivative j (PowerSeries.coeff d (pencilFormalExpansion f q))

/-- The actual formal period pairing is C-linear.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction (2); Przyjalkowski Theorem 3.4 and Remark 3.3; Mathlib Localization.Away.lift and PowerSeries.isUnit_iff_constantCoeff.
[relation] actual_formal_expansion_and_constant_term_period_comparison
[status] statement; proposition defined, no proof supplied
[scope] Actual Taylor expansion of the principal localization at t=0. Constant term is C-linear, not multiplicative; no spurious ring-homomorphism structure is asserted for it.
-/
def formalTorusPeriodLinearStatement (f : LaurentAlgebra ℂ n) : Prop :=
  (∀ a b, formalTorusPeriod f (a+b) = formalTorusPeriod f a + formalTorusPeriod f b) ∧
  (∀ (c : ℂ) a, formalTorusPeriod f (c • a) = c • formalTorusPeriod f a)

/-- The actual torus pairing kills every exact top-form coefficient.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction (2); Przyjalkowski Theorem 3.4 and Remark 3.3; Mathlib Localization.Away.lift and PowerSeries.isUnit_iff_constantCoeff.
[relation] actual_formal_expansion_and_constant_term_period_comparison
[status] statement; proposition defined, no proof supplied
[scope] Actual Taylor expansion of the principal localization at t=0. Constant term is C-linear, not multiplicative; no spurious ring-homomorphism structure is asserted for it.
-/
def formalTorusPeriodExactStatement (f : LaurentAlgebra ℂ n)
    (q : PencilComplementRing f) : Prop :=
  q ∈ exactTopCoefficients f → formalTorusPeriod f q = 0

/-- The formal period pairing intertwines parameter derivatives.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction (2); Przyjalkowski Theorem 3.4 and Remark 3.3; Mathlib Localization.Away.lift and PowerSeries.isUnit_iff_constantCoeff.
[relation] actual_formal_expansion_and_constant_term_period_comparison
[status] statement; proposition defined, no proof supplied
[scope] Actual Taylor expansion of the principal localization at t=0. Constant term is C-linear, not multiplicative; no spurious ring-homomorphism structure is asserted for it.
-/
def formalTorusPeriodParameterDerivativeStatement (f : LaurentAlgebra ℂ n)
    (q : PencilComplementRing f) : Prop :=
  formalTorusPeriod f (localizedParameterDerivative f q) =
    PowerSeries.derivative (formalTorusPeriod f q)

/-- Actual polynomial differential operators commute with the torus pairing on the period form.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction (2); Przyjalkowski Theorem 3.4 and Remark 3.3; Mathlib Localization.Away.lift and PowerSeries.isUnit_iff_constantCoeff.
[relation] actual_formal_expansion_and_constant_term_period_comparison
[status] statement; proposition defined, no proof supplied
[scope] Actual Taylor expansion of the principal localization at t=0. Constant term is C-linear, not multiplicative; no spurious ring-homomorphism structure is asserted for it.
-/
def formalTorusPeriodOperatorStatement (f : LaurentAlgebra ℂ n)
    (a : ℕ →₀ Polynomial ℂ) : Prop :=
  formalTorusPeriod f (operatorOnPeriodForm f a) =
    polynomialDifferentialOperator a (constantTermSeries f)

/-- The actual Taylor expansion of this localization is injective.
[source] Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Lairez 2015, Introduction (2); Przyjalkowski Theorem 3.4 and Remark 3.3; Mathlib Localization.Away.lift and PowerSeries.isUnit_iff_constantCoeff.
[relation] actual_formal_expansion_and_constant_term_period_comparison
[status] statement; proposition defined, no proof supplied
[scope] Actual Taylor expansion of the principal localization at t=0. Constant term is C-linear, not multiplicative; no spurious ring-homomorphism structure is asserted for it.
-/
def pencilFormalExpansionInjectiveStatement (f : LaurentAlgebra ℂ n) : Prop :=
  Function.Injective (pencilFormalExpansion f)

end Toric.PrzyjalkowskiAlgebraicPicardFuchsStatements
