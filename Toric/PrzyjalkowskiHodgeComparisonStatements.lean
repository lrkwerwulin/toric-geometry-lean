module
public import Toric.PrzyjalkowskiAlgebraicMonodromyStatements
public import Toric.PrzyjalkowskiGeometricVanishingStatements
public import Toric.PrzyjalkowskiHodgeStatements
public import Toric.PrzyjalkowskiVanishingHodgeStatements

/-!
# Comparisons of the actual three constructions of LG Hodge numbers

The f and h sides are constructed from the actual algebraic model.  The i side
uses the actual vanishing-cycle hypercohomology and an explicitly specified
mixed Hodge realization.  That realization is not asserted to be canonical.
The comparison propositions record the numerical contents of the cited
conjectures; the paper itself reports counterexamples to their i-number part.
Fano type is imposed in the degree used by each individual h-number, avoiding
an implicit assertion about nilpotent powers on zero cohomology groups.
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped BigOperators
namespace Toric.PrzyjalkowskiHodgeComparisonStatements
open ProjectiveLineCoordinateStatements PrzyjalkowskiTameStatements
open PrzyjalkowskiLogarithmicFormsStatements PrzyjalkowskiAlgebraicMonodromyStatements
open PrzyjalkowskiGeometricVanishingStatements PrzyjalkowskiVanishingHodgeStatements
open PrzyjalkowskiHodgeStatements PrzyjalkowskiRelativeCohomologyStatements
open PrzyjalkowskiComplexPointsStatements

variable {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
  {h₁ : chartPolynomialBijectiveStatement 1}

/--
[source] Przyjalkowski2018v2; KKP2017
[locator] Definitions 6.6, 6.9, 6.12 and Equation (6.13)
[relation] Collects only the explicit well-definedness proofs and geometric choices for the three actual constructions.
[status] definition
[scope] No cohomology vector space, monodromy endomorphism, or Hodge number is supplied as free data.
-/
structure TameHodgeComparisonData (C : TameCompactification n h₀)
    (h₁ : chartPolynomialBijectiveStatement 1) where
  potential : tamePotentialFactorizationStatement h₁ C
  logLift : tameRationalPotentialLiftStatement C h₁
  sweeping : TameInfinitySweepingData C potential
  unipotent : tameUniformUnipotenceStatement C potential sweeping
  finite : tameRelativeCohomologyFiniteStatement C potential sweeping
  complexDiagram : TameComplexDiagram C potential

/--
[source] Przyjalkowski2018v2; KKP2017
[locator] Definition 6.12(ii); KKP Remark 3.5(ii), finite fibers of the compactification
[relation] Actual mixed Hodge structures on the actual geometric vanishing-cycle spaces.
[status] definition
[scope] An additional realization input, without any assertion that arbitrary filtrations are the canonical geometric ones.
-/
abbrev GeometricVanishingHodgeRealization (C : TameCompactification n h₀)
    (S : TameHodgeComparisonData C h₁) :=
  OpenVanishingHodgeRealization (tameComplexOpenInclusion C S.potential S.complexDiagram)
    (tameComplexFinitePotential C S.potential S.complexDiagram)

/--
[source] Przyjalkowski2018v2; KKP2017
[locator] Definition 6.12(ii); KKP Definition 3.4 and Remark 3.5(ii)
[relation] The i-number formula on actual geometric vanishing spaces, relative to the specified realization.
[status] definition
[scope] The exact finite-support obligation is a visible proof argument; the canonical MHS construction remains separate.
-/
def geometricIHodgeNumberForRealization (C : TameCompactification n h₀)
    (S : TameHodgeComparisonData C h₁) (H : GeometricVanishingHodgeRealization C S)
    (p q : ℤ) (hf : iHodgeFiniteSupportStatement H p q) : ℕ :=
  iHodgeNumberForRealization H p q hf

/--
[source] Przyjalkowski2018v2; KKP2017
[locator] Conjecture 6.14, equality of f and h; Definition 6.8 in degree p+q
[relation] Compares actual adapted-sheaf cohomology dimensions with the actual geometric monodromy formula.
[status] statement
[scope] Pointwise Fano-type formulation of the f=h part; this proposition is not proved or assumed as an axiom.
-/
def fhHodgeEqualityStatement (C : TameCompactification n h₀)
    (S : TameHodgeComparisonData C h₁) : Prop :=
  ∀ p q : ℤ,
    TameFanoTypeInDegree C S.potential S.sweeping S.unipotent (p + q - n) →
    integerFHodgeNumber C S.logLift p q =
      tameHHodgeNumber C S.potential S.sweeping S.unipotent S.finite p q

/--
[source] Przyjalkowski2018v2; KKP2017
[locator] Conjecture 6.14 and the counterexample discussed in Remark 6.46
[relation] The full numerical comparison, with the i-side's actual Hodge realization made explicit.
[status] statement
[scope] This is a comparison proposition to investigate, not a theorem for arbitrary realizations and not a characterization of the canonical one.
-/
def fhiHodgeEqualityForRealizationStatement (C : TameCompactification n h₀)
    (S : TameHodgeComparisonData C h₁) (H : GeometricVanishingHodgeRealization C S)
    (hf : ∀ p q : ℤ, iHodgeFiniteSupportStatement H p q) : Prop :=
  ∀ p q : ℤ,
    TameFanoTypeInDegree C S.potential S.sweeping S.unipotent (p + q - n) →
    integerFHodgeNumber C S.logLift p q =
      tameHHodgeNumber C S.potential S.sweeping S.unipotent S.finite p q ∧
    tameHHodgeNumber C S.potential S.sweeping S.unipotent S.finite p q =
      geometricIHodgeNumberForRealization C S H p q (hf p q)

/--
[source] Przyjalkowski2018v2; KKP2017
[locator] Equation (6.13), f-number diagonal sum; KKP degeneration of the adapted complex
[relation] Actual relative singular cohomology dimension equals the diagonal sum of actual adapted-sheaf cohomology dimensions.
[status] statement
[scope] The summation is finite and ranges over nonnegative sheaf and form degrees.
-/
def fHodgeDiagonalRelativeDimensionStatement (C : TameCompactification n h₀)
    (S : TameHodgeComparisonData C h₁) (m : ℕ) : Prop :=
  Module.finrank ℚ (algebraicRelativeCohomology (tameOpenStructureMap C)
      (tameOpenPotential C S.potential) (S.sweeping.center + S.sweeping.radius) m) =
    ∑ p ∈ Finset.range (m + 1), fHodgeNumber C S.logLift p (m - p)

/--
[source] Przyjalkowski2018v2; KKP2017
[locator] Equation (6.13), i-number diagonal sum, with the actual geometric realization specified
[relation] Compares actual relative singular cohomology with the total dimension contributed by actual vanishing cohomology.
[status] statement
[scope] A diagonal sum uses all integral p; individual i-numbers still depend on the explicit realization.
-/
def iHodgeDiagonalRelativeDimensionForRealizationStatement
    (C : TameCompactification n h₀) (S : TameHodgeComparisonData C h₁)
    (H : GeometricVanishingHodgeRealization C S)
    (hf : ∀ p q : ℤ, iHodgeFiniteSupportStatement H p q) (m : ℕ) : Prop :=
  Module.finrank ℚ (algebraicRelativeCohomology (tameOpenStructureMap C)
      (tameOpenPotential C S.potential) (S.sweeping.center + S.sweeping.radius) m) =
    ∑ᶠ p : ℤ, geometricIHodgeNumberForRealization C S H p (m - p) (hf p (m - p))

end Toric.PrzyjalkowskiHodgeComparisonStatements
