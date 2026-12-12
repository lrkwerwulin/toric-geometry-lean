module
public import Toric.PrzyjalkowskiMinkowskiStatements
public import Toric.PrzyjalkowskiLogCompactificationStatements

/-!
# Minkowski compactification theorem with actual geometric targets

Theorem 5.9 is stated using the actual Laurent support predicate and the
existing projective-line compactification structure. The chart comparison
statements needed to define the projective-line points are retained, rather
than inserted as axioms. No compactification proof is supplied.
-/

@[expose] public noncomputable section

namespace Toric.PrzyjalkowskiMinkowskiCompactificationStatements

open PrzyjalkowskiMinkowskiStatements PrzyjalkowskiPeriodStatements
open PrzyjalkowskiGeometryStatements PrzyjalkowskiLogCompactificationStatements
open ProjectiveLineCoordinateStatements

/-- Theorem 5.9 for the actual three-dimensional Laurent and compactification objects.
[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Theorem 5.9; Definition 3.6; actual projective-line chart comparison statements.
[relation] literature_statement_with_explicit_well_definedness_parameters
[status] statement; proposition defined without proof.
[scope] A three-variable Minkowski polynomial in the review convention. The two chart bijectivity proofs are explicit input parameters, not axioms.
-/
def minkowskiLogCalabiYauCompactificationStatement (f : LaurentAlgebra ℂ 3)
    (h₀ : chartPolynomialBijectiveStatement 0)
    (h₁ : chartPolynomialBijectiveStatement 1) : Prop :=
  IsMinkowskiLaurentPolynomial f → HasLogCalabiYauCompactification f h₀ h₁

/-- A closed theorem target which includes the necessary chart well-definedness statements.
[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Theorem 5.9; Toric.ProjectiveLineCoordinateStatements.chartPolynomialBijectiveStatement.
[relation] literature_statement_with_well_definedness_closure
[status] statement; proposition defined without proof.
[scope] Existence quantifies both chart-comparison proofs before the actual log Calabi--Yau compactification; an unproved prerequisite cannot make this proposition vacuously true.
-/
def minkowskiLogCalabiYauExistenceStatement (f : LaurentAlgebra ℂ 3) : Prop :=
  IsMinkowskiLaurentPolynomial f →
    ∃ h₀ : chartPolynomialBijectiveStatement 0,
    ∃ h₁ : chartPolynomialBijectiveStatement 1,
      HasLogCalabiYauCompactification f h₀ h₁

/-- The ordinary Calabi--Yau compactification consequence of the log construction.
[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Theorem 5.9; Definitions 3.5 and 3.6; logFinitePartCalabiYauStatement.
[relation] derived_geometric_consequence
[status] statement; proposition defined without proof.
[scope] Uses the actual smooth integral non-proper total space with trivial top differential sheaf and proper map to A1. It does not supply a quantum period or toric degeneration.
-/
def minkowskiCalabiYauCompactificationStatement (f : LaurentAlgebra ℂ 3) : Prop :=
  IsMinkowskiLaurentPolynomial f → HasCalabiYauCompactification f

end Toric.PrzyjalkowskiMinkowskiCompactificationStatements
