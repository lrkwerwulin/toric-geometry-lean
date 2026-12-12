module
public import Toric.PrzyjalkowskiQuantumPeriodStatements
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Weighted nef partitions and their Laurent expressions

The combinatorial definition is Definition 7.21 in arXiv:1809.09230v2.
For Laurent expressions we use the weighted denominator of Przyjalkowski,
*Hori--Vafa mirror models for complete intersections in weighted projective
spaces and weak Landau--Ginzburg models*, arXiv:1003.5200v2, Theorem 9.
The unweighted denominator printed in review formula (7.27) is insufficient
when some weights exceed one. Each block has a chosen final variable; only
that variable in block zero is required to have weight one. This is the good,
not merely the very-good, case. No smooth weighted-projective variety or GW
mirror theorem is inferred from the combinatorial input alone.
-/

@[expose] public noncomputable section
namespace Toric.PrzyjalkowskiCompleteIntersectionStatements
open PrzyjalkowskiPeriodStatements PrzyjalkowskiQuantumPeriodStatements

/-- A disjoint exhaustive partition, with each positive block having the prescribed degree.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] definition; actual mathematical object.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
structure WeightedNefPartition {n k : ℕ} (w : Fin n → ℕ) (degree : Fin k → ℕ) where
  block : Fin n → Fin (k + 1)
  degree_eq : ∀ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j => block j = i.succ), w j = degree i

/-- A good partition has a weight-one index in its residual block.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] definition; actual mathematical object.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def IsGoodNefPartition {n k : ℕ} {w : Fin n → ℕ} {degree : Fin k → ℕ}
    (P : WeightedNefPartition w degree) : Prop :=
  ∃ j, P.block j = 0 ∧ w j = 1

/-- Every weight in the nonempty residual block equals one.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] definition; actual mathematical object.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def IsVeryGoodNefPartition {n k : ℕ} {w : Fin n → ℕ} {degree : Fin k → ℕ}
    (P : WeightedNefPartition w degree) : Prop :=
  IsGoodNefPartition P ∧ ∀ j, P.block j = 0 → w j = 1

/-- The residual weight is the numerical anticanonical degree.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] definition; actual mathematical object.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def nefResidualWeight {n k : ℕ} {w : Fin n → ℕ} {degree : Fin k → ℕ}
    (P : WeightedNefPartition w degree) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j => P.block j = 0), w j

/-- The partition accounts for every ambient weight exactly once.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] statement; proposition defined, no proof supplied.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def nefWeightBalanceStatement {n k : ℕ} {w : Fin n → ℕ} {degree : Fin k → ℕ}
    (P : WeightedNefPartition w degree) : Prop :=
  (∑ j, w j) = nefResidualWeight P + ∑ i, degree i

/-- The unit-weight residual variable makes the residual degree positive.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] statement; proposition defined, no proof supplied.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def goodResidualPositiveStatement {n k : ℕ} {w : Fin n → ℕ} {degree : Fin k → ℕ}
    (P : WeightedNefPartition w degree) (hP : IsGoodNefPartition P) : Prop :=
  0 < nefResidualWeight P

/-- Very good partitions satisfy the good condition.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] statement; proposition defined, no proof supplied.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def veryGoodImpliesGoodStatement {n k : ℕ} {w : Fin n → ℕ} {degree : Fin k → ℕ}
    (P : WeightedNefPartition w degree) : Prop :=
  IsVeryGoodNefPartition P → IsGoodNefPartition P

/-- A good nef partition with ordered blocks and one distinguished final variable per block.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] definition; actual mathematical object.
[scope] All block weights are positive; only the residual distinguished weight must be one. Positive-block degrees are recovered as weight sums.
-/
structure WeightedBlockData (k : ℕ) where
  freeCount : Fin (k + 1) → ℕ
  weight : (i : Fin (k + 1)) → Fin (freeCount i + 1) → ℕ
  weight_pos : ∀ i j, 0 < weight i j
  residual_last_one : weight 0 (Fin.last (freeCount 0)) = 1

/-- Variables remaining after removing the final entry in every block.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] definition; actual mathematical object.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
abbrev BlockVariable {k : ℕ} (D : WeightedBlockData k) : Type :=
  Σ i : Fin (k + 1), Fin (D.freeCount i)

/-- All variables before imposing the torus relation and block equations.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] definition; actual mathematical object.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
abbrev AmbientVariable {k : ℕ} (D : WeightedBlockData k) : Type :=
  Σ i : Fin (k + 1), Fin (D.freeCount i + 1)

/-- The actual number of free Laurent variables.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] definition; actual mathematical object.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def blockVariableCount {k : ℕ} (D : WeightedBlockData k) : ℕ :=
  Fintype.card (BlockVariable D)

/-- An explicit Mathlib finite equivalence used solely to index the existing coordinate lattice.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] definition; actual mathematical object.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def blockVariableEnumeration {k : ℕ} (D : WeightedBlockData k) : BlockVariable D ≃ Fin (blockVariableCount D) :=
  Fintype.equivFin (BlockVariable D)

/-- The basis exponent of one free block variable.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] definition; actual mathematical object.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def blockVariableExponent {k : ℕ} (D : WeightedBlockData k) (v : BlockVariable D) : Lattice (blockVariableCount D) :=
  Pi.single (blockVariableEnumeration D v) 1

/-- The corresponding genuine Laurent monomial.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] definition; actual mathematical object.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def blockVariableMonomial {k : ℕ} (D : WeightedBlockData k) (v : BlockVariable D) : LaurentAlgebra ℂ (blockVariableCount D) :=
  chi (blockVariableExponent D v)

/-- The degree of a block, including the residual block zero.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] definition; actual mathematical object.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def blockDegree {k : ℕ} (D : WeightedBlockData k) (i : Fin (k + 1)) : ℕ :=
  ∑ j, D.weight i j

/-- The linear expression 1 plus the free variables of a block.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] definition; actual mathematical object.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def blockLinearSum {k : ℕ} (D : WeightedBlockData k) (i : Fin (k + 1)) : LaurentAlgebra ℂ (blockVariableCount D) :=
  1 + ∑ j, blockVariableMonomial D ⟨i, j⟩

/-- The denominator exponent retaining every non-distinguished ambient weight.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] definition; actual mathematical object.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def weightedDenominatorExponent {k : ℕ} (D : WeightedBlockData k) : Lattice (blockVariableCount D) :=
  ∑ i, ∑ j : Fin (D.freeCount i), (D.weight i j.castSucc : ℤ) • blockVariableExponent D ⟨i, j⟩

/-- The actual Laurent polynomial of the good weighted block construction.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] definition; actual mathematical object.
[scope] Formula with weighted denominator; does not assert geometric period, toric degeneration or Calabi--Yau compactification.
-/
def weightedBlockCandidate {k : ℕ} (D : WeightedBlockData k) : LaurentAlgebra ℂ (blockVariableCount D) :=
  (∏ i : Fin k, blockLinearSum D i.succ ^ blockDegree D i.succ) *
    chi (- weightedDenominatorExponent D) +
    ∑ j, blockVariableMonomial D ⟨0, j⟩

/-- The factorial expression for the raw constant-term coefficient in every degree.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] definition; actual mathematical object.
[scope] The coefficient is zero off multiples of the residual degree; this is a raw hypergeometric expression, prior to a linear exponential correction.
-/
def weightedHypergeometricCoefficient {k : ℕ} (D : WeightedBlockData k) (m : ℕ) : ℂ :=
  if blockDegree D 0 ∣ m then
    (Nat.factorial m : ℂ) *
      (∏ i : Fin k, (Nat.factorial (blockDegree D i.succ * (m / blockDegree D 0)) : ℂ)) /
      (∏ i, ∏ j, (Nat.factorial (D.weight i j * (m / blockDegree D 0)) : ℂ))
  else 0

/-- The raw regularized hypergeometric series assembled from explicit factorials.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] definition; actual mathematical object.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def weightedHypergeometricSeries {k : ℕ} (D : WeightedBlockData k) : PowerSeries ℂ :=
  PowerSeries.mk (weightedHypergeometricCoefficient D)

/-- The corresponding unregularized series.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] definition; actual mathematical object.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def weightedUnregularizedSeries {k : ℕ} (D : WeightedBlockData k) : PowerSeries ℂ :=
  factorialDeregularize (weightedHypergeometricSeries D)

/-- Correct the linear term before factorial regularization.

[source] CoatesCortiGalkinKasprzyk2016; Przyjalkowski2011Weighted
[locator] CCGK2016 Section B and Corollary D.5; weighted raw coefficient formula from Przyjalkowski2011Weighted.
[relation] explicit_weighted_construction
[status] definition; actual mathematical object.
[scope] An explicitly computed formal series; a geometric quantum-period identification still needs a mirror theorem.
-/
def weightedNormalizedSeries {k : ℕ} (D : WeightedBlockData k) : PowerSeries ℂ :=
  factorialRegularize (formalExponential (-weightedHypergeometricCoefficient D 1) *
    weightedUnregularizedSeries D)

/-- The finite indexing has the expected dimension.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] statement; proposition defined, no proof supplied.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def blockVariableCountStatement {k : ℕ} (D : WeightedBlockData k) : Prop :=
  blockVariableCount D = ∑ i, D.freeCount i

/-- Every block degree is positive, so the residual divisibility test has no zero divisor.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] statement; proposition defined, no proof supplied.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def blockDegreePositiveStatement {k : ℕ} (D : WeightedBlockData k) (i : Fin (k + 1)) : Prop :=
  0 < blockDegree D i

/-- The complex denominator in the weighted factorial formula never vanishes.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] statement; proposition defined, no proof supplied.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def weightedFactorialDenominatorNonzeroStatement {k : ℕ} (D : WeightedBlockData k) (d : ℕ) : Prop :=
  (∏ i, ∏ j, (Nat.factorial (D.weight i j * d) : ℂ)) ≠ 0

/-- The complete constant-term formula follows from the weighted multinomial balance.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] statement; proposition defined, no proof supplied.
[scope] A purely algebraic equality for all coefficients; a theorem target, not a proved period theorem.
-/
def weightedCandidateCoefficientStatement {k : ℕ} (D : WeightedBlockData k) (m : ℕ) : Prop :=
  periodCoefficient (weightedBlockCandidate D) m = weightedHypergeometricCoefficient D m

/-- The constant-term series equals the raw weighted hypergeometric series.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] statement; proposition defined, no proof supplied.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def weightedCandidateSeriesStatement {k : ℕ} (D : WeightedBlockData k) : Prop :=
  constantTermSeries (weightedBlockCandidate D) = weightedHypergeometricSeries D

/-- The normalized Laurent expression has the correctly corrected series.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] statement; proposition defined, no proof supplied.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def weightedNormalizedCandidateSeriesStatement {k : ℕ} (D : WeightedBlockData k) : Prop :=
  constantTermSeries (normalizePotential (weightedBlockCandidate D)) = weightedNormalizedSeries D

/-- The raw hypergeometric constant coefficient is one.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] statement; proposition defined, no proof supplied.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def weightedCoefficientZeroStatement {k : ℕ} (D : WeightedBlockData k) : Prop :=
  weightedHypergeometricCoefficient D 0 = 1

/-- All powers of nonmultiples of the residual degree have zero constant term.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] statement; proposition defined, no proof supplied.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def weightedOffIndexVanishingStatement {k : ℕ} (D : WeightedBlockData k) (m : ℕ)
    (hm : ¬ blockDegree D 0 ∣ m) : Prop :=
  periodCoefficient (weightedBlockCandidate D) m = 0

/-- At residual degree greater than one no additive normalization is needed.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] statement; proposition defined, no proof supplied.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def weightedLinearCoefficientStatement {k : ℕ} (D : WeightedBlockData k) (hindex : 1 < blockDegree D 0) : Prop :=
  constantTerm (weightedBlockCandidate D) = 0

/-- The block sum is a nonzero polynomial, required before passing to fractions.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] statement; proposition defined, no proof supplied.
[scope] This is a well-definedness prerequisite for birational coordinate expressions.
-/
def blockLinearSumNonzeroStatement {k : ℕ} (D : WeightedBlockData k) (i : Fin (k + 1)) : Prop :=
  blockLinearSum D i ≠ 0

/-- The product of block powers is nonzero in the actual Laurent algebra.

[source] Przyjalkowski2018v2; Przyjalkowski2011Weighted
[locator] Definition 7.21 and formula (7.27); arXiv:1003.5200v2 Theorem 9.
[relation] explicit_weighted_construction
[status] statement; proposition defined, no proof supplied.
[scope] Combinatorial or algebraic data, not an assertion that a smooth weighted complete intersection exists.
-/
def weightedNumeratorNonzeroStatement {k : ℕ} (D : WeightedBlockData k) : Prop :=
  (∏ i : Fin k, blockLinearSum D i.succ ^ blockDegree D i.succ) ≠ 0

/-- The number-theoretic well-formedness condition on the positive weights.
[source] Przyjalkowski2018v2
[locator] Definition 7.17, greatest common divisor after omitting any one weight.
[relation] exact_numerical_definition
[status] definition
[scope] Weights for at least two coordinates; this does not construct weighted Proj or define a well-formed subvariety (Definition 7.19).
-/
def WellFormedWeights {N : ℕ} (w : Fin (N + 2) → ℕ) : Prop :=
  (∀ i, 0 < w i) ∧ ∀ i, (Finset.univ.erase i).gcd w = 1

/-- Ordinary projective-space weights satisfy the numerical well-formedness condition.
[source] Przyjalkowski2018v2
[locator] Definition 7.17; all weights equal one.
[relation] derived_numerical_fact
[status] statement; proposition defined, no proof supplied.
[scope] N + 2 coordinates guarantees a nonempty set remains after deleting one coordinate.
-/
def unitWeightsWellFormedStatement (N : ℕ) : Prop :=
  WellFormedWeights (fun _ : Fin (N + 2) => 1)

/-- Well-formed positive weights have total greatest common divisor one.
[source] Przyjalkowski2018v2
[locator] Definition 7.17; divisibility of a gcd by any gcd of a smaller set.
[relation] derived_numerical_fact
[status] statement; proposition defined, no proof supplied.
[scope] This is a condition on the actual integer weights, without inferring smoothness of weighted projective space.
-/
def wellFormedWeightsGCDStatement {N : ℕ} (w : Fin (N + 2) → ℕ)
    (hw : WellFormedWeights w) : Prop :=
  Finset.univ.gcd w = 1

end Toric.PrzyjalkowskiCompleteIntersectionStatements
