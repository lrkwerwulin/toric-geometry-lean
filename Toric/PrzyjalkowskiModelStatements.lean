module
public import Toric.PrzyjalkowskiPositivityStatements
public import Toric.PrzyjalkowskiDegenerationStatements
public import Toric.PrzyjalkowskiAnalyticPeriodStatements
public import Toric.PrzyjalkowskiQuantumPeriodStatements

/-!
# The three joint model conditions relative to a specified period

These predicates combine actual scheme compactification, actual flat toric
 degeneration, and equality to a specified formal series. The supplied series
is not certified to be the Gromov--Witten quantum period of a Fano/divisor pair.
No unconstrained predicate is supplied in place of either geometric condition.
Definition 3.5 is fully recovered only after the independent geometric GW
construction identifies this series with the regularized I-series of (X,D).
-/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Toric.PrzyjalkowskiModelStatements
open PrzyjalkowskiPeriodStatements PrzyjalkowskiAnalyticPeriodStatements
open PrzyjalkowskiGeometryStatements PrzyjalkowskiDegenerationStatements
open PrzyjalkowskiPositivityStatements PrzyjalkowskiQuantumPeriodStatements
variable {n : ℕ} {X : Scheme.{0}}

/-- The exact formal period condition.
[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Definition 3.5 and Corollary 3.10; the actual local period, compactification and degeneration constructions.
[relation] joint_model_predicate_with_explicit_period_boundary
[status] definition
[scope] Relative to a specified PowerSeries C. No claim that arbitrary input is a geometric GW period.
-/
def PeriodCondition (f : LaurentAlgebra ℂ n) (I : PowerSeries ℂ) : Prop :=
  constantTermSeries f = I

/-- Weak model relative to a specified formal period.
[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Definition 3.5 and Corollary 3.10; the actual local period, compactification and degeneration constructions.
[relation] joint_model_predicate_with_explicit_period_boundary
[status] definition
[scope] Relative to a specified PowerSeries C. No claim that arbitrary input is a geometric GW period.
-/
def IsWeakLandauGinzburgModelForPeriod (f : LaurentAlgebra ℂ n)
    (I : PowerSeries ℂ) : Prop := PeriodCondition f I

/-- All three conditions on the same Laurent polynomial and actual complex variety.
[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Definition 3.5 and Corollary 3.10; the actual local period, compactification and degeneration constructions.
[relation] joint_model_predicate_with_explicit_period_boundary
[status] definition
[scope] Relative to a specified PowerSeries C. No claim that arbitrary input is a geometric GW period.
-/
def IsToricLandauGinzburgModelForPeriod (s : X ⟶ Spec (CommRingCat.of ℂ))
    (f : LaurentAlgebra ℂ n) (I : PowerSeries ℂ) : Prop :=
  PeriodCondition f I ∧ HasCalabiYauCompactification f ∧ ToricCondition s f

/-- The actual smooth-projective-Fano hypothesis together with all three model conditions.
[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Definition 3.5 and Corollary 3.10; the actual local period, compactification and degeneration constructions.
[relation] joint_model_predicate_with_explicit_period_boundary
[status] definition
[scope] Relative to a specified PowerSeries C. No claim that arbitrary input is a geometric GW period.
-/
def IsFanoToricLandauGinzburgModelForPeriod [IsIntegral X]
    (s : X ⟶ Spec (CommRingCat.of ℂ)) [SmoothOfRelativeDimension n s]
    (f : LaurentAlgebra ℂ n) (I : PowerSeries ℂ) : Prop :=
  IsSmoothProjectiveFano X s n ∧ IsToricLandauGinzburgModelForPeriod s f I

/-- Existence relative to the specified period, as a precise proposition.
[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Definition 3.5 and Corollary 3.10; the actual local period, compactification and degeneration constructions.
[relation] joint_model_predicate_with_explicit_period_boundary
[status] definition
[scope] An existence predicate only; no false universal assertion that every arbitrary series admits such a model.
-/
def HasToricLandauGinzburgModelForPeriod (s : X ⟶ Spec (CommRingCat.of ℂ))
    (n : ℕ) (I : PowerSeries ℂ) : Prop :=
  ∃ f : LaurentAlgebra ℂ n, IsToricLandauGinzburgModelForPeriod s f I

/-- The period equality is exactly the sequence of coefficient equalities.
[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Definition 3.5 and Corollary 3.10; the actual local period, compactification and degeneration constructions.
[relation] joint_model_predicate_with_explicit_period_boundary
[status] statement; proposition defined, no proof supplied
[scope] Relative to a specified PowerSeries C. No claim that arbitrary input is a geometric GW period.
-/
def periodConditionCoefficientStatement (f : LaurentAlgebra ℂ n)
    (I : PowerSeries ℂ) : Prop :=
  PeriodCondition f I ↔ ∀ d : ℕ, periodCoefficient f d = PowerSeries.coeff d I

/-- Comparison with the actual integrated formal period.
[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Definition 3.5 and Corollary 3.10; the actual local period, compactification and degeneration constructions.
[relation] joint_model_predicate_with_explicit_period_boundary
[status] statement; proposition defined, no proof supplied
[scope] Relative to a specified PowerSeries C. No claim that arbitrary input is a geometric GW period.
-/
def periodConditionIntegralSeriesStatement (f : LaurentAlgebra ℂ n)
    (I : PowerSeries ℂ) (r : PositiveRadii n) : Prop :=
  PeriodCondition f I ↔ integratedPeriodSeries f r = I

/-- Analytic period interpretation inside the explicit convergence disk.
[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Definition 3.5 and Corollary 3.10; the actual local period, compactification and degeneration constructions.
[relation] joint_model_predicate_with_explicit_period_boundary
[status] statement; proposition defined, no proof supplied
[scope] Relative to a specified PowerSeries C. No claim that arbitrary input is a geometric GW period.
-/
def periodConditionAnalyticStatement (f : LaurentAlgebra ℂ n)
    (I : PowerSeries ℂ) (r : PositiveRadii n) (t : ℂ) : Prop :=
  PeriodCondition f I → t ∈ periodDisk f r →
    HasSum (fun d : ℕ => PowerSeries.coeff d I * t^d) (mainPeriodIntegral f r t)

/-- Forgetting the geometric conditions gives the weak period condition.
[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Definition 3.5 and Corollary 3.10; the actual local period, compactification and degeneration constructions.
[relation] joint_model_predicate_with_explicit_period_boundary
[status] statement; proposition defined, no proof supplied
[scope] Relative to a specified PowerSeries C. No claim that arbitrary input is a geometric GW period.
-/
def toricModelIsWeakStatement (s : X ⟶ Spec (CommRingCat.of ℂ))
    (f : LaurentAlgebra ℂ n) (I : PowerSeries ℂ) : Prop :=
  IsToricLandauGinzburgModelForPeriod s f I → IsWeakLandauGinzburgModelForPeriod f I

/-- Any actual model supplies an actual flat proper toric degeneration.
[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Definition 3.5 and Corollary 3.10; the actual local period, compactification and degeneration constructions.
[relation] joint_model_predicate_with_explicit_period_boundary
[status] statement; proposition defined, no proof supplied
[scope] Relative to a specified PowerSeries C. No claim that arbitrary input is a geometric GW period.
-/
def modelGivesToricDegenerationStatement (s : X ⟶ Spec (CommRingCat.of ℂ))
    (f : LaurentAlgebra ℂ n) (I : PowerSeries ℂ) : Prop :=
  IsToricLandauGinzburgModelForPeriod s f I → HasToricDegeneration s n

/-- Existence of a model for a specified period implies existence of a toric degeneration.
[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Definition 3.5 and Corollary 3.10; the actual local period, compactification and degeneration constructions.
[relation] joint_model_predicate_with_explicit_period_boundary
[status] statement; proposition defined, no proof supplied
[scope] Relative to a specified PowerSeries C. No claim that arbitrary input is a geometric GW period.
-/
def modelExistenceGivesDegenerationStatement (s : X ⟶ Spec (CommRingCat.of ℂ))
    (n : ℕ) (I : PowerSeries ℂ) : Prop :=
  HasToricLandauGinzburgModelForPeriod s n I → HasToricDegeneration s n

/-- A fixed Laurent polynomial has only one specified period.
[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Definition 3.5 and Corollary 3.10; the actual local period, compactification and degeneration constructions.
[relation] joint_model_predicate_with_explicit_period_boundary
[status] statement; proposition defined, no proof supplied
[scope] Relative to a specified PowerSeries C. No claim that arbitrary input is a geometric GW period.
-/
def specifiedPeriodUniqueStatement (f : LaurentAlgebra ℂ n)
    (I J : PowerSeries ℂ) : Prop :=
  PeriodCondition f I → PeriodCondition f J → I = J

/-- The main period starts with one.
[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Definition 3.5 and Corollary 3.10; the actual local period, compactification and degeneration constructions.
[relation] joint_model_predicate_with_explicit_period_boundary
[status] statement; proposition defined, no proof supplied
[scope] Relative to a specified PowerSeries C. No claim that arbitrary input is a geometric GW period.
-/
def specifiedPeriodConstantStatement (f : LaurentAlgebra ℂ n)
    (I : PowerSeries ℂ) : Prop :=
  PeriodCondition f I → PowerSeries.coeff 0 I = 1

/-- Zero constant Laurent term is the zero linear coefficient of the specified period.
[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Definition 3.5 and Corollary 3.10; the actual local period, compactification and degeneration constructions.
[relation] joint_model_predicate_with_explicit_period_boundary
[status] statement; proposition defined, no proof supplied
[scope] Relative to a specified PowerSeries C. No claim that arbitrary input is a geometric GW period.
-/
def specifiedPeriodNormalizationStatement (f : LaurentAlgebra ℂ n)
    (I : PowerSeries ℂ) : Prop :=
  PeriodCondition f I → (constantTerm f = 0 ↔ PowerSeries.coeff 1 I = 0)

end Toric.PrzyjalkowskiModelStatements
