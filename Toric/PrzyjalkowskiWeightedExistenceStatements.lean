module
public import Toric.PrzyjalkowskiWeightedGeometryStatements
public import Toric.PrzyjalkowskiGiventalGeometryStatements

/-!
# Geometric hypotheses for weighted complete-intersection existence and bounds

The input is the actual homogeneous-quotient Proj scheme. Fano means ampleness
of an actual anticanonical Cartier divisor on that smooth projective scheme.
In particular no inequality between assigned integers substitutes for Fano.
An individual Cartier equation is identified with its actual effective Cartier
closed subscheme over the weighted ambient scheme, not just with a degree.

The result propositions are deliberately unproved. The comparison between
Cartier-degree divisibility and actual Cartier equations is a separate target.
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Toric.PrzyjalkowskiWeightedExistenceStatements
open PrzyjalkowskiWeightedGeometryStatements PrzyjalkowskiCompleteIntersectionStatements
open PrzyjalkowskiPositivityStatements PrzyjalkowskiGiventalGeometryStatements

/-- The actual smooth projective Fano condition on a regular weighted intersection.
[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Section 7.2.1; Propositions 7.22, 7.39; local IsCartierFano
[relation] geometric_hypothesis_translation
[status] definition
[scope] The ambient scheme has N+2 coordinates and dimension N+1. The dimension in the smoothness hypothesis is N+1-k, with a separate nontruncation bound.
-/
def IsSmoothFanoWeightedIntersection {N k : ℕ} {w : Fin (N+2) → ℕ}
    {d : Fin k → ℕ} (D : WeightedEquations w d) : Prop :=
  k ≤ N+1 ∧ (∀ j, 0 < d j) ∧ IsWeightedCompleteIntersection D ∧
    ∃ (hi : IsIntegral (weightedZeroScheme D))
      (hs : SmoothOfRelativeDimension (N+1-k) (weightedZeroStructureMap D)),
      @IsSmoothProjectiveFano (weightedZeroScheme D) hi
        (weightedZeroStructureMap D) (N+1-k) hs

/-- Each equation cuts out the specified actual effective Cartier subscheme.
[source] Przyjalkowski2018v2; Stacks01WQ
[locator] Proposition 7.22; Stacks Section 31.14, effective Cartier divisors
[relation] actual_equation_cartier_condition
[status] definition
[scope] Every individual hypersurface is compared over the ambient scheme. An unrelated Cartier presentation of only the total intersection is insufficient.
-/
def HasCartierEquationRealization {N k : ℕ} {w : Fin (N+2) → ℕ}
    {d : Fin k → ℕ} (D : WeightedEquations w d) : Prop :=
  ∃ (hi : IsIntegral (weightedProjectiveSpace w)),
    ∃ C : @CartierCuttingData (weightedProjectiveSpace w) hi k,
      ∀ j, ∃ e : weightedHypersurface (d j) (D.polynomial j) (D.homogeneous j) ≅
        (C.ideal j).subscheme,
        e.hom ≫ (C.ideal j).subschemeι =
          weightedZeroInclusion (hypersurfaceEquations (d j) (D.polynomial j) (D.homogeneous j))

/-- Degree divisibility produces actual Cartier equations on a well-formed ambient space.
[source] Przyjalkowski2018v2; Stacks01WQ
[locator] Paragraph following Definition 7.20; Proposition 7.22
[relation] well_definedness_dependency
[status] statement
[scope] Only the sufficient direction needed by Proposition 7.22 is asserted, with regular equations and positive degrees. No definition identifies Cartier divisors with divisibility alone.
-/
def divisibilityGivesCartierEquationsStatement {N k : ℕ} {w : Fin (N+2) → ℕ}
    {d : Fin k → ℕ} (D : WeightedEquations w d) (_hw : WellFormedWeights w)
    (_hd : ∀ j, 0 < d j) (_hreg : IsWeightedCompleteIntersection D)
    (_hdiv : ∀ j, CartierDegreeCondition w (d j)) : Prop :=
  HasCartierEquationRealization D

/-- A smooth Fano complete intersection of actual Cartier equations has a very good partition.
[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Proposition 7.22; arXiv:1003.5200v2 Theorem 9 and Remark 14
[relation] paper_statement
[status] statement
[scope] The Fano input is the actual geometric condition. The ambient is well formed; no extra well-formed-subvariety hypothesis is imposed here.
-/
def cartierFanoVeryGoodPartitionStatement {N k : ℕ} {w : Fin (N+2) → ℕ}
    {d : Fin k → ℕ} (D : WeightedEquations w d) (_hw : WellFormedWeights w)
    (_hF : IsSmoothFanoWeightedIntersection D) (_hC : HasCartierEquationRealization D) : Prop :=
  ∃ P : WeightedNefPartition w d, IsVeryGoodNefPartition P

/-- The codimension-two existence theorem for actual smooth well-formed Fano intersections.
[source] Przyjalkowski2018v2
[locator] Theorem 7.24, citing PSh16b Theorem 1.3
[relation] paper_statement
[status] statement
[scope] Codimension two is represented by two regular equations; smoothness, Fano ampleness and well-formedness refer to the actual scheme and its inclusion.
-/
def codimensionTwoVeryGoodPartitionStatement {N : ℕ} {w : Fin (N+2) → ℕ}
    {d : Fin 2 → ℕ} (D : WeightedEquations w d)
    (_hF : IsSmoothFanoWeightedIntersection D)
    (_hW : IsWellFormedSubvariety w (weightedZeroScheme D) (weightedZeroInclusion D)) : Prop :=
  ∃ P : WeightedNefPartition w d, IsVeryGoodNefPartition P

/-- The explicit exclusion of a section of a linear cone.
[source] Przyjalkowski2018v2
[locator] Theorem 7.38, parenthetical definition
[relation] definition_translation
[status] definition
[scope] Every equation degree differs from every ambient weight; this is independent of any ordering of the weights.
-/
def IsNotLinearConeSection {n k : ℕ} (w : Fin n → ℕ) (d : Fin k → ℕ) : Prop :=
  ∀ j i, d j ≠ w i

/-- The actual number of coordinates of weight one.
[source] Przyjalkowski2018v2
[locator] Theorem 7.38, the integer l
[relation] definition_translation
[status] definition
[scope] This cardinality is computed from the supplied weight function, not introduced as an independent integer.
-/
def unitWeightCount {n : ℕ} (w : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter (fun i => w i = 1)).card

/-- All three bounds of Theorem 7.38, without choosing an ordering of coordinates.
[source] Przyjalkowski2018v2
[locator] Theorem 7.38, citing PSh18 Theorem 2.4
[relation] paper_statement
[status] statement
[scope] The maximum-weight assertion is written as a bound on every weight, equivalent to the printed bound on the largest ordered weight. Dimension is derived as N+1-k.
-/
def weightedFanoBoundsStatement {N k : ℕ} {w : Fin (N+2) → ℕ}
    {d : Fin k → ℕ} (D : WeightedEquations w d)
    (_hF : IsSmoothFanoWeightedIntersection D)
    (_hW : IsWellFormedSubvariety w (weightedZeroScheme D) (weightedZeroInclusion D))
    (_hlinear : IsNotLinearConeSection w d) : Prop :=
  (∀ i, w i ≤ N+1) ∧ k ≤ N+1-k ∧ k ≤ unitWeightCount w

/-- The partition-existence part of the dimension-at-most-five proposition.
[source] Przyjalkowski2018v2
[locator] Proposition 7.39, citing PSh16b Section 5
[relation] paper_statement_with_explicit_ambient_convention
[status] statement
[scope] Well-formedness is retained from the ambient weighted-complete-intersection setup. The additional period and toric-degeneration conclusion is not bundled into this partition theorem.
-/
def smallDimensionVeryGoodPartitionStatement {N k : ℕ} {w : Fin (N+2) → ℕ}
    {d : Fin k → ℕ} (D : WeightedEquations w d)
    (_hF : IsSmoothFanoWeightedIntersection D)
    (_hW : IsWellFormedSubvariety w (weightedZeroScheme D) (weightedZeroInclusion D))
    (_hdim : N+1-k ≤ 5) : Prop :=
  ∃ P : WeightedNefPartition w d, IsVeryGoodNefPartition P

/-- The geometric existence hypotheses imply the numerical positive anticanonical degree.
[source] Przyjalkowski2018v2
[locator] Section 7.2.1, adjunction formula following Definition 7.20
[relation] well_definedness_dependency
[status] statement
[scope] This is a theorem obligation connecting geometry to the arithmetic formulas; positivity is not used as the definition of Fano.
-/
def geometricFanoImpliesPositiveDegreeStatement {N k : ℕ} {w : Fin (N+2) → ℕ}
    {d : Fin k → ℕ} (D : WeightedEquations w d)
    (_hF : IsSmoothFanoWeightedIntersection D)
    (_hW : IsWellFormedSubvariety w (weightedZeroScheme D) (weightedZeroInclusion D))
    (_hposdim : k < N+1) : Prop := HasPositiveAnticanonicalDegree w d

end Toric.PrzyjalkowskiWeightedExistenceStatements
