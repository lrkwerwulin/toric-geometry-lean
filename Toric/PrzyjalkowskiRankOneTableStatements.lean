module
public import Toric.PrzyjalkowskiCompleteIntersectionStatements
public import Toric.PrzyjalkowskiExampleStatements

/-!
# The seventeen Laurent polynomials in Table 1

The entries are the exact displayed expressions of Table 1 in
arXiv:1809.09230v2, pp.28-29. Raw and zero-constant-term polynomials are
separate objects. In particular the ten index-one rows have nonzero raw
constant terms, and the exponential correction must precede factorial
regularization. The table metadata does not constitute a construction or a
classification of the corresponding Fano varieties. All coefficient and
comparison claims below are proposition definitions, with no proofs supplied.
-/

@[expose] public noncomputable section
namespace Toric.PrzyjalkowskiRankOneTableStatements
open PrzyjalkowskiPeriodStatements PrzyjalkowskiQuantumPeriodStatements
open PrzyjalkowskiCompleteIntersectionStatements PrzyjalkowskiExampleStatements

/-- First coordinate monomial.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def x : LaurentAlgebra ℂ 3 :=
  chi ![1, 0, 0]

/-- Second coordinate monomial.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def y : LaurentAlgebra ℂ 3 :=
  chi ![0, 1, 0]

/-- Third coordinate monomial.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def z : LaurentAlgebra ℂ 3 :=
  chi ![0, 0, 1]

/-- The raw Laurent polynomial in row X_(1-1).

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneCandidate1 : LaurentAlgebra ℂ 3 :=
  (x + y + z + 1) ^ 6 * chi ![-1, -1, -1]

/-- The raw Laurent polynomial in row X_(1-2).

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneCandidate2 : LaurentAlgebra ℂ 3 :=
  (x + y + z + 1) ^ 4 * chi ![-1, -1, -1]

/-- The raw Laurent polynomial in row X_(1-3).

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneCandidate3 : LaurentAlgebra ℂ 3 :=
  (x + 1) ^ 2 * (y + z + 1) ^ 3 * chi ![-1, -1, -1]

/-- The raw Laurent polynomial in row X_(1-4).

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneCandidate4 : LaurentAlgebra ℂ 3 :=
  (x + 1) ^ 2 * (y + 1) ^ 2 * (z + 1) ^ 2 * chi ![-1, -1, -1]

/-- The raw Laurent polynomial in row X_(1-5).

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneCandidate5 : LaurentAlgebra ℂ 3 :=
  (1 + x + y + z + x*y + x*z + y*z) ^ 2 * chi ![-1, -1, -1]

/-- The raw Laurent polynomial in row X_(1-6).

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneCandidate6 : LaurentAlgebra ℂ 3 :=
  (x + z + 1) * (x + y + z + 1) * (z + 1) * (y + z) * chi ![-1, -1, -1]

/-- The raw Laurent polynomial in row X_(1-7).

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneCandidate7 : LaurentAlgebra ℂ 3 :=
  (x + y + z + 1) ^ 2 * chi ![-1, 0, 0] +
    (x + y + z + 1) * (y + z + 1) * (z + 1) ^ 2 * chi ![-1, -1, -1]

/-- The raw Laurent polynomial in row X_(1-8).

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneCandidate8 : LaurentAlgebra ℂ 3 :=
  (x + y + z + 1) * (x + 1) * (y + 1) * (z + 1) * chi ![-1, -1, -1]

/-- The raw Laurent polynomial in row X_(1-9).

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneCandidate9 : LaurentAlgebra ℂ 3 :=
  (x + y + z) * (x + x*z + x*y + x*y*z + z + y + y*z) * chi ![-1, -1, -1]

/-- The raw Laurent polynomial in row X_(1-10).

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneCandidate10 : LaurentAlgebra ℂ 3 :=
  (z + 1) * (x + y + 1) * (x*y + z) * chi ![-1, -1, -1] +
    chi ![1, 1, -1] + z + 3

/-- The raw Laurent polynomial in row X_(1-11).

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneCandidate11 : LaurentAlgebra ℂ 3 :=
  (x + y + 1) ^ 6 * chi ![-1, -2, -1] + z

/-- The raw Laurent polynomial in row X_(1-12).

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneCandidate12 : LaurentAlgebra ℂ 3 :=
  (x + y + 1) ^ 4 * chi ![-1, -1, -1] + z

/-- The raw Laurent polynomial in row X_(1-13).

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneCandidate13 : LaurentAlgebra ℂ 3 :=
  (x + y + 1) ^ 3 * chi ![-1, -1, -1] + z

/-- The raw Laurent polynomial in row X_(1-14).

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneCandidate14 : LaurentAlgebra ℂ 3 :=
  (x + 1) ^ 2 * (y + 1) ^ 2 * chi ![-1, -1, -1] + z

/-- The raw Laurent polynomial in row X_(1-15).

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneCandidate15 : LaurentAlgebra ℂ 3 :=
  x + y + z + chi ![-1, 0, 0] + chi ![0, -1, 0] + chi ![0, 0, -1] + x*y*z

/-- The raw Laurent polynomial in row X_(1-16).

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneCandidate16 : LaurentAlgebra ℂ 3 :=
  (x + 1) ^ 2 * chi ![-1, -1, -1] + y + z

/-- The raw Laurent polynomial in row X_(1-17).

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneCandidate17 : LaurentAlgebra ℂ 3 :=
  x + y + z + chi ![-1, -1, -1]

/-- The seventeen actual Laurent expressions indexed in the source order.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneCandidate (i : Fin 17) : LaurentAlgebra ℂ 3 :=
  ![rankOneCandidate1, rankOneCandidate2, rankOneCandidate3, rankOneCandidate4, rankOneCandidate5, rankOneCandidate6, rankOneCandidate7, rankOneCandidate8, rankOneCandidate9, rankOneCandidate10, rankOneCandidate11, rankOneCandidate12, rankOneCandidate13, rankOneCandidate14, rankOneCandidate15, rankOneCandidate16, rankOneCandidate17] i

/-- The corresponding polynomial with its actual constant term removed.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneNormalizedCandidate (i : Fin 17) : LaurentAlgebra ℂ 3 :=
  normalizePotential (rankOneCandidate i)

/-- The source table index labels.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Numerical table metadata; not a definition of the geometric Fano index.
-/
def rankOneFanoIndex (i : Fin 17) : ℕ :=
  ![1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,3,4] i

/-- The numerical anticanonical degrees recorded in Table 1.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] These numbers are metadata until geometric varieties and intersection degrees have been independently constructed.
-/
def rankOneAnticanonicalDegree (i : Fin 17) : ℕ :=
  ![2,4,6,8,10,12,14,16,18,22,8,16,24,32,40,54,64] i

/-- The predicted raw constant coefficients, keeping nonzero index-one shifts visible.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneRawConstant (i : Fin 17) : ℕ :=
  ![120,24,12,8,6,5,4,4,3,4,0,0,0,0,0,0,0] i

/-- The raw constants agree with direct expansion of each displayed polynomial.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] statement; proposition defined, no proof supplied.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneRawConstantStatement (i : Fin 17) : Prop :=
  constantTerm (rankOneCandidate i) = (rankOneRawConstant i : ℂ)

/-- Every normalized entry has zero constant coefficient.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] statement; proposition defined, no proof supplied.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneNormalizedConstantStatement (i : Fin 17) : Prop :=
  constantTerm (rankOneNormalizedCandidate i) = 0

/-- The exact period transformation for every row, using the raw constant.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] statement; proposition defined, no proof supplied.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneNormalizationSeriesStatement (i : Fin 17) : Prop :=
  constantTermSeries (rankOneNormalizedCandidate i) =
    regularizedExponentialShift (-(rankOneRawConstant i : ℂ)) (constantTermSeries (rankOneCandidate i))

/-- A literal integer snapshot in degrees zero through six.

[source] Przyjalkowski2018v2
[locator] Table 1; independent finite expansion of the seventeen Laurent expressions.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Finite computed candidate values, not a replacement for all-degree coefficient formulas or a proof.
-/
def rankOneRawCoefficientSnapshot (i : Fin 17) (j : Fin 7) : ℕ :=
  ![![1, 120, 83160, 81681600, 93699005400, 117386113965120, 155667030019300800],
    ![1, 24, 2520, 369600, 63063000, 11732745024, 2308743493056],
    ![1, 12, 540, 33600, 2425500, 190702512, 15849497664],
    ![1, 8, 216, 8000, 343000, 16003008, 788889024],
    ![1, 6, 114, 2940, 87570, 2835756, 96982116],
    ![1, 5, 73, 1445, 33001, 819005, 21460825],
    ![1, 4, 48, 760, 13840, 273504, 5703096],
    ![1, 4, 40, 544, 8536, 145504, 2618176],
    ![1, 3, 27, 309, 4059, 57753, 866349],
    ![1, 4, 28, 268, 3004, 36784, 476476],
    ![1, 0, 120, 0, 83160, 0, 81681600],
    ![1, 0, 24, 0, 2520, 0, 369600],
    ![1, 0, 12, 0, 540, 0, 33600],
    ![1, 0, 8, 0, 216, 0, 8000],
    ![1, 0, 6, 0, 114, 0, 2940],
    ![1, 0, 0, 12, 0, 0, 540],
    ![1, 0, 0, 0, 24, 0, 0]] i j

/-- The exact binomially normalized integer snapshot.

[source] Przyjalkowski2018v2
[locator] Table 1; constant-shift binomial formula.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Derived from the raw coefficients and the actual constant shift.
-/
def rankOneNormalizedCoefficientSnapshot (i : Fin 17) (j : Fin 7) : ℤ :=
  ![![1, 0, 68760, 55200000, 61054781400, 71591389125120, 88808827978814400],
    ![1, 0, 1944, 215808, 35295192, 5977566720, 1073491139520],
    ![1, 0, 396, 17616, 1217052, 85220640, 6349812480],
    ![1, 0, 152, 3840, 157656, 6428160, 280064960],
    ![1, 0, 78, 1320, 37746, 1051920, 31464780],
    ![1, 0, 48, 600, 13176, 276480, 6259800],
    ![1, 0, 32, 312, 5520, 91680, 1651640],
    ![1, 0, 24, 192, 2904, 40320, 611520],
    ![1, 0, 18, 120, 1566, 18360, 237060],
    ![1, 0, 12, 60, 636, 5760, 58620],
    ![1, 0, 120, 0, 83160, 0, 81681600],
    ![1, 0, 24, 0, 2520, 0, 369600],
    ![1, 0, 12, 0, 540, 0, 33600],
    ![1, 0, 8, 0, 216, 0, 8000],
    ![1, 0, 6, 0, 114, 0, 2940],
    ![1, 0, 0, 12, 0, 0, 540],
    ![1, 0, 0, 0, 24, 0, 0]] i j

/-- Finite coefficient-check targets for the raw table.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] statement; proposition defined, no proof supplied.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneRawSnapshotStatement (i : Fin 17) (j : Fin 7) : Prop :=
  periodCoefficient (rankOneCandidate i) j.val = (rankOneRawCoefficientSnapshot i j : ℂ)

/-- Finite coefficient-check targets for the normalized table.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] statement; proposition defined, no proof supplied.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def rankOneNormalizedSnapshotStatement (i : Fin 17) (j : Fin 7) : Prop :=
  periodCoefficient (rankOneNormalizedCandidate i) j.val = (rankOneNormalizedCoefficientSnapshot i j : ℂ)

/-- The raw quartic coefficient before the constant shift.

[source] CoatesCortiGalkinKasprzyk2016; Przyjalkowski2018v2
[locator] CCGK2016 Section 9, quartic threefold; Table 1 row X_(1-2).
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def quarticRawCoefficient (d : ℕ) : ℂ :=
  (Nat.factorial (4*d) : ℂ) / (Nat.factorial d : ℂ) ^ 4

/-- The raw unregularized quartic hypergeometric series.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def quarticUnregularizedSeries : PowerSeries ℂ :=
  PowerSeries.mk (fun d => (Nat.factorial (4*d) : ℂ) / (Nat.factorial d : ℂ) ^ 5)

/-- The normalized quartic series: regularize exp(-24t) times the raw hypergeometric series.

[source] CoatesCortiGalkinKasprzyk2016
[locator] CCGK2016 Section 9, quartic threefold.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def quarticNormalizedSeries : PowerSeries ℂ :=
  factorialRegularize (formalExponential (-24) * quarticUnregularizedSeries)

/-- All-degree raw quartic multinomial formula.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] statement; proposition defined, no proof supplied.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def quarticAllDegreeCoefficientStatement (d : ℕ) : Prop :=
  periodCoefficient rankOneCandidate2 d = quarticRawCoefficient d

/-- The full normalized quartic period comparison.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] statement; proposition defined, no proof supplied.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def quarticNormalizedSeriesStatement : Prop :=
  constantTermSeries (normalizePotential rankOneCandidate2) = quarticNormalizedSeries

/-- The normalized quartic coefficient in degree two is 1944, including the exponential correction.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] statement; proposition defined, no proof supplied.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def quarticSecondCoefficientStatement : Prop :=
  PowerSeries.coeff 2 quarticNormalizedSeries = 1944

/-- The all-degree factorial expression for the cubic threefold.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def cubicThreefoldCoefficient (d : ℕ) : ℂ :=
  if 2 ∣ d then (Nat.factorial d : ℂ) * (Nat.factorial (3*(d/2)) : ℂ) /
    (Nat.factorial (d/2) : ℂ) ^ 5 else 0

/-- The cubic threefold entry has the explicit weighted-block coefficients.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] statement; proposition defined, no proof supplied.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def cubicThreefoldCoefficientStatement (d : ℕ) : Prop :=
  periodCoefficient rankOneCandidate13 d = cubicThreefoldCoefficient d

/-- The all-degree factorial expression for the quadric threefold.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] definition; actual mathematical object.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def quadricThreefoldCoefficient (d : ℕ) : ℂ :=
  if 3 ∣ d then (Nat.factorial d : ℂ) * (Nat.factorial (2*(d/3)) : ℂ) /
    (Nat.factorial (d/3) : ℂ) ^ 5 else 0

/-- The quadric threefold entry has the explicit weighted-block coefficients.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] statement; proposition defined, no proof supplied.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def quadricThreefoldCoefficientStatement (d : ℕ) : Prop :=
  periodCoefficient rankOneCandidate16 d = quadricThreefoldCoefficient d

/-- The last row is the existing projective-space Laurent polynomial.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] statement; proposition defined, no proof supplied.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def projectiveThreeSpacePolynomialStatement : Prop :=
  rankOneCandidate17 = projectiveCandidate 3

/-- The last row has the all-degree projective-space coefficient formula.

[source] Przyjalkowski2018v2
[locator] Table 1, arXiv pp.28-29.
[relation] exact_table_expression_or_derived_coefficient
[status] statement; proposition defined, no proof supplied.
[scope] Actual Laurent algebra expression or an explicitly stated numerical comparison; no geometric mirror theorem is assumed.
-/
def projectiveThreeSpaceCoefficientStatement (d : ℕ) : Prop :=
  periodCoefficient rankOneCandidate17 d = projectiveExpectedCoefficient 3 d

end Toric.PrzyjalkowskiRankOneTableStatements
