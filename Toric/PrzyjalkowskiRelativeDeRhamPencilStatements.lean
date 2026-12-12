module
public import Toric.PrzyjalkowskiAlgebraicPicardFuchsStatements
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Intrinsic relative differential forms of the actual Laurent pencil complement

Relative forms are actual exterior powers of Mathlib KaehlerDifferential
for C[t] -> C[x±][t,(1-tf)^-1]. Exterior differentiation is descended from
its explicit symbol formula, with spanning and relation-killing theorems
stated as visible prerequisites. Thus the intrinsic exactness condition is
not a free relation or an externally supplied differential operator.
The comparison with hypersurface residue cohomology remains separate.
-/
@[expose] public noncomputable section
open CategoryTheory
namespace Toric.PrzyjalkowskiRelativeDeRhamPencilStatements
open PrzyjalkowskiPeriodStatements PrzyjalkowskiAlgebraicPicardFuchsStatements
open PrzyjalkowskiPicardFuchsStatements PrzyjalkowskiAnalyticPeriodStatements
open FanoMirrorStatements
variable {n : ℕ}

/-- The actual parameter-algebra structure on the principal localization.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] definition
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
instance pencilParameterAlgebra (f : LaurentAlgebra ℂ n) :
    Algebra (Polynomial ℂ) (PencilComplementRing f) := (pencilParameterMap f).toAlgebra

/-- The actual relative module of Kaehler differentials of the pencil complement.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] definition
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
abbrev RelativePencilOneForms (f : LaurentAlgebra ℂ n) :=
  KaehlerDifferential (Polynomial ℂ) (PencilComplementRing f)

/-- The actual relative q-forms.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] definition
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
abbrev RelativePencilForms (f : LaurentAlgebra ℂ n) (q : ℕ) :=
  ⋀[PencilComplementRing f]^q (RelativePencilOneForms f)

/-- Free parameter-linear presentations of actual q-forms.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] definition
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
abbrev RelativeFormPresentation (f : LaurentAlgebra ℂ n) (q : ℕ) :=
  (Fin (q+1) → PencilComplementRing f) →₀ Polynomial ℂ

/-- The standard symbol a0 da1 wedge ... wedge daq in the actual exterior power.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] definition
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
def relativeFormSymbol (f : LaurentAlgebra ℂ n) (q : ℕ)
    (a : Fin (q+1) → PencilComplementRing f) : RelativePencilForms f q :=
  a 0 • exteriorPower.ιMulti (PencilComplementRing f) q
    (fun i => KaehlerDifferential.D (Polynomial ℂ) (PencilComplementRing f) (a i.succ))

/-- The prescribed derivative of the actual form symbol.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] definition
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
def relativeSymbolDerivative (f : LaurentAlgebra ℂ n) (q : ℕ)
    (a : Fin (q+1) → PencilComplementRing f) : RelativePencilForms f (q+1) :=
  exteriorPower.ιMulti (PencilComplementRing f) (q+1)
    (fun i => KaehlerDifferential.D (Polynomial ℂ) (PencilComplementRing f) (a i))

/-- Actual parameter-linear evaluation of presentations.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] definition
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
def relativePresentationEvaluation (f : LaurentAlgebra ℂ n) (q : ℕ) :
    RelativeFormPresentation f q →ₗ[Polynomial ℂ] RelativePencilForms f q :=
  Finsupp.linearCombination (Polynomial ℂ) (relativeFormSymbol f q)

/-- Actual parameter-linear derivative on presentations.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] definition
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
def relativePresentationDerivative (f : LaurentAlgebra ℂ n) (q : ℕ) :
    RelativeFormPresentation f q →ₗ[Polynomial ℂ] RelativePencilForms f (q+1) :=
  Finsupp.linearCombination (Polynomial ℂ) (relativeSymbolDerivative f q)

/-- The actual symbols span the intrinsic exterior power.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] statement; proposition defined, no proof supplied
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
def relativePresentationSpanningStatement (f : LaurentAlgebra ℂ n) (q : ℕ) : Prop :=
  Function.Surjective (relativePresentationEvaluation f q)

/-- The explicit symbol derivative kills all actual form relations.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] statement; proposition defined, no proof supplied
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
def relativeDerivativeRelationsStatement (f : LaurentAlgebra ℂ n) (q : ℕ) : Prop :=
  LinearMap.ker (relativePresentationEvaluation f q) ≤
    LinearMap.ker (relativePresentationDerivative f q)

/-- The intrinsic relative de Rham derivative descended through the actual evaluation kernel.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] definition
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
def relativeDeRhamDifferential (f : LaurentAlgebra ℂ n) (q : ℕ)
    (hspan : relativePresentationSpanningStatement f q)
    (hrel : relativeDerivativeRelationsStatement f q) :
    RelativePencilForms f q →ₗ[Polynomial ℂ] RelativePencilForms f (q+1) :=
  ((LinearMap.ker (relativePresentationEvaluation f q)).liftQ
    (relativePresentationDerivative f q) hrel).comp
      ((relativePresentationEvaluation f q).quotKerEquivOfSurjective hspan).symm.toLinearMap

/-- The descended differential has the prescribed value on every form symbol.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] statement; proposition defined, no proof supplied
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
def relativeDeRhamSymbolStatement (f : LaurentAlgebra ℂ n) (q : ℕ)
    (hspan : relativePresentationSpanningStatement f q)
    (hrel : relativeDerivativeRelationsStatement f q) : Prop :=
  ∀ a, relativeDeRhamDifferential f q hspan hrel (relativeFormSymbol f q a) =
    relativeSymbolDerivative f q a

/-- The intrinsic relative differentials square to zero.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] statement; proposition defined, no proof supplied
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
def relativeDeRhamSquaredZeroStatement (f : LaurentAlgebra ℂ n)
    (hspan : ∀ q, relativePresentationSpanningStatement f q)
    (hrel : ∀ q, relativeDerivativeRelationsStatement f q) (q : ℕ) : Prop :=
  (relativeDeRhamDifferential f (q+1) (hspan (q+1)) (hrel (q+1))).comp
    (relativeDeRhamDifferential f q (hspan q) (hrel q)) = 0

/-- An actual torus coordinate as an element of the pencil-complement ring.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] definition
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
def relativeCoordinate (f : LaurentAlgebra ℂ n) (j : Fin n) : PencilComplementRing f :=
  pencilLocalization f (Polynomial.C (chi (Pi.single j 1)))

/-- Its prescribed inverse in the same actual algebra.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] definition
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
def relativeCoordinateInverse (f : LaurentAlgebra ℂ n) (j : Fin n) : PencilComplementRing f :=
  pencilLocalization f (Polynomial.C (chi (-(Pi.single j 1))))

/-- The actual logarithmic relative one-form dx_j/x_j.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] definition
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
def relativeLogOneForm (f : LaurentAlgebra ℂ n) (j : Fin n) : RelativePencilOneForms f :=
  relativeCoordinateInverse f j •
    KaehlerDifferential.D (Polynomial ℂ) (PencilComplementRing f) (relativeCoordinate f j)

/-- The actual top logarithmic relative volume form.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] definition
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
def relativeLogVolume (f : LaurentAlgebra ℂ n) : RelativePencilForms f n :=
  exteriorPower.ιMulti (PencilComplementRing f) n (relativeLogOneForm f)

/-- The actual period form on the complement, with coefficient 1/(1-tf).
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] definition
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
def intrinsicPencilPeriodForm (f : LaurentAlgebra ℂ n) : RelativePencilForms f n :=
  pencilPeriodFormCoefficient f • relativeLogVolume f

/-- The actual coefficient-to-top-form linear map.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] definition
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
def coefficientToTopForm (f : LaurentAlgebra ℂ n) :
    PencilComplementRing f →ₗ[PencilComplementRing f] RelativePencilForms f n :=
  (LinearMap.id).smulRight (relativeLogVolume f)

/-- The logarithmic coordinate differentials are an actual relative Kaehler basis.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] statement; proposition defined, no proof supplied
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
def relativeLogBasisStatement (f : LaurentAlgebra ℂ n) : Prop :=
  LinearIndependent (PencilComplementRing f) (relativeLogOneForm f) ∧
    Submodule.span (PencilComplementRing f) (Set.range (relativeLogOneForm f)) = ⊤

/-- Multiplying by the actual logarithmic volume identifies coefficients and intrinsic top forms.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] statement; proposition defined, no proof supplied
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
def coefficientToTopFormBijectiveStatement (f : LaurentAlgebra ℂ n) : Prop :=
  Function.Bijective (coefficientToTopForm f)

/-- A nonzero differential operator gives an exact intrinsic top form on the actual pencil complement.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] definition
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
def IsIntrinsicPencilPicardFuchsOperator (f : LaurentAlgebra ℂ (n+1))
    (hspan : relativePresentationSpanningStatement f n)
    (hrel : relativeDerivativeRelationsStatement f n)
    (a : ℕ →₀ Polynomial ℂ) : Prop :=
  a ≠ 0 ∧ coefficientToTopForm f (operatorOnPeriodForm f a) ∈
    LinearMap.range (relativeDeRhamDifferential f n hspan hrel)

/-- Actual intrinsic exactness is exactly the coordinate derivative-image criterion.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] statement; proposition defined, no proof supplied
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
def intrinsicCoordinateExactnessStatement (f : LaurentAlgebra ℂ (n+1))
    (hspan : relativePresentationSpanningStatement f n)
    (hrel : relativeDerivativeRelationsStatement f n) (q : PencilComplementRing f) : Prop :=
  coefficientToTopForm f q ∈ LinearMap.range (relativeDeRhamDifferential f n hspan hrel) ↔
    q ∈ exactTopCoefficients f

/-- The intrinsic Picard--Fuchs condition is equivalent to the actual coordinate certificate.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] statement; proposition defined, no proof supplied
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
def intrinsicCoordinatePicardFuchsStatement (f : LaurentAlgebra ℂ (n+1))
    (hspan : relativePresentationSpanningStatement f n)
    (hrel : relativeDerivativeRelationsStatement f n) (a : ℕ →₀ Polynomial ℂ) : Prop :=
  IsIntrinsicPencilPicardFuchsOperator f hspan hrel a ↔ HasPicardFuchsCertificate f a

/-- Theorem 3.4 in the intrinsic algebraic de Rham exactness formulation of the complement.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1) and its construction; Lairez Introduction (2); Przyjalkowski Theorem 3.4.
[relation] intrinsic_relative_kaehler_de_rham_model_of_the_actual_pencil_complement
[status] statement; proposition defined, no proof supplied
[scope] Actual Kaehler differentials and exterior powers; only named spanning/descent theorems are proof parameters. Hypersurface-residue and analytic comparison are not assumed implicitly.
-/
def intrinsicPicardFuchsMainPeriodStatement (f : LaurentAlgebra ℂ (n+1))
    (hspan : relativePresentationSpanningStatement f n)
    (hrel : relativeDerivativeRelationsStatement f n) (a : ℕ →₀ Polynomial ℂ)
    (r : PositiveRadii (n+1)) : Prop :=
  IsIntrinsicPencilPicardFuchsOperator f hspan hrel a →
    polynomialDifferentialOperator a (integratedPeriodSeries f r) = 0

/-- The actual relative de Rham cochain complex of the pencil-complement algebra.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1); Lairez Section 6; Przyjalkowski Theorem 3.4.
[relation] intrinsic_de_rham_complex_and_well_definedness
[status] definition
[scope] Actual complex and homology objects of the specified exterior-form differential; no arbitrary cohomology space is supplied.
-/
def relativePencilDeRhamComplex (f : LaurentAlgebra ℂ n)
    (hspan : ∀ q, relativePresentationSpanningStatement f q)
    (hrel : ∀ q, relativeDerivativeRelationsStatement f q)
    (hsq : ∀ q, relativeDeRhamSquaredZeroStatement f hspan hrel q) :
    CochainComplex (ModuleCat (Polynomial ℂ)) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of (Polynomial ℂ) (RelativePencilForms f q))
    (fun q => ModuleCat.ofHom (relativeDeRhamDifferential f q (hspan q) (hrel q)))
    (fun q => by
      apply ModuleCat.hom_ext
      exact hsq q)

/-- The actual relative algebraic de Rham cohomology module.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1); Lairez Section 6; Przyjalkowski Theorem 3.4.
[relation] intrinsic_de_rham_complex_and_well_definedness
[status] definition
[scope] Actual complex and homology objects of the specified exterior-form differential; no arbitrary cohomology space is supplied.
-/
def relativePencilDeRhamCohomology (f : LaurentAlgebra ℂ n)
    (hspan : ∀ q, relativePresentationSpanningStatement f q)
    (hrel : ∀ q, relativeDerivativeRelationsStatement f q)
    (hsq : ∀ q, relativeDeRhamSquaredZeroStatement f hspan hrel q) (q : ℕ) :
    ModuleCat (Polynomial ℂ) :=
  (relativePencilDeRhamComplex f hspan hrel hsq).homology q

/-- The relative differential does not depend on the proofs used to construct it.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1); Lairez Section 6; Przyjalkowski Theorem 3.4.
[relation] intrinsic_de_rham_complex_and_well_definedness
[status] statement; proposition defined, no proof supplied
[scope] Actual complex and homology objects of the specified exterior-form differential; no arbitrary cohomology space is supplied.
-/
def relativeDifferentialChoiceIndependenceStatement (f : LaurentAlgebra ℂ n) (q : ℕ)
    (hspan hspan' : relativePresentationSpanningStatement f q)
    (hrel hrel' : relativeDerivativeRelationsStatement f q) : Prop :=
  relativeDeRhamDifferential f q hspan hrel = relativeDeRhamDifferential f q hspan' hrel' 

/-- The prescribed coordinate inverse is an actual inverse.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1); Lairez Section 6; Przyjalkowski Theorem 3.4.
[relation] intrinsic_de_rham_complex_and_well_definedness
[status] statement; proposition defined, no proof supplied
[scope] Actual complex and homology objects of the specified exterior-form differential; no arbitrary cohomology space is supplied.
-/
def relativeCoordinateInverseStatement (f : LaurentAlgebra ℂ n) (j : Fin n) : Prop :=
  relativeCoordinate f j * relativeCoordinateInverse f j = 1

/-- The actual Kaehler differential agrees with the coordinate logarithmic derivatives.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1); Lairez Section 6; Przyjalkowski Theorem 3.4.
[relation] intrinsic_de_rham_complex_and_well_definedness
[status] statement; proposition defined, no proof supplied
[scope] Actual complex and homology objects of the specified exterior-form differential; no arbitrary cohomology space is supplied.
-/
def relativeDifferentialCoordinateFormulaStatement (f : LaurentAlgebra ℂ n)
    (q : PencilComplementRing f) : Prop :=
  KaehlerDifferential.D (Polynomial ℂ) (PencilComplementRing f) q =
    ∑ j, localizedLogDerivative f j q • relativeLogOneForm f j

/-- Relative forms above the torus dimension vanish.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1); Lairez Section 6; Przyjalkowski Theorem 3.4.
[relation] intrinsic_de_rham_complex_and_well_definedness
[status] statement; proposition defined, no proof supplied
[scope] Actual complex and homology objects of the specified exterior-form differential; no arbitrary cohomology space is supplied.
-/
def relativeFormsAboveDimensionStatement (f : LaurentAlgebra ℂ n) (q : ℕ)
    (_hq : n < q) : Prop := Subsingleton (RelativePencilForms f q)

/-- Every top relative form is closed in the actual de Rham complex.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1); Lairez Section 6; Przyjalkowski Theorem 3.4.
[relation] intrinsic_de_rham_complex_and_well_definedness
[status] statement; proposition defined, no proof supplied
[scope] Actual complex and homology objects of the specified exterior-form differential; no arbitrary cohomology space is supplied.
-/
def relativeTopFormsClosedStatement (f : LaurentAlgebra ℂ n)
    (hspan : relativePresentationSpanningStatement f n)
    (hrel : relativeDerivativeRelationsStatement f n) : Prop :=
  relativeDeRhamDifferential f n hspan hrel = 0

/-- A pole-controlled intrinsic Picard--Fuchs operator exists for every positive-dimensional Laurent pencil.
[source] Stacks0FKF; Lairez2015; Przyjalkowski2018v2; Mathlib401d
[locator] Stacks Section 10.132, equation (10.132.0.1); Lairez Section 6; Przyjalkowski Theorem 3.4.
[relation] intrinsic_de_rham_complex_and_well_definedness
[status] statement; proposition defined, no proof supplied
[scope] Actual complex and homology objects of the specified exterior-form differential; no arbitrary cohomology space is supplied.
-/
def intrinsicPicardFuchsExistenceStatement (f : LaurentAlgebra ℂ (n+1))
    (hspan : relativePresentationSpanningStatement f n)
    (hrel : relativeDerivativeRelationsStatement f n) : Prop :=
  ∃ a : ℕ →₀ Polynomial ℂ, IsIntrinsicPencilPicardFuchsOperator f hspan hrel a

end Toric.PrzyjalkowskiRelativeDeRhamPencilStatements
