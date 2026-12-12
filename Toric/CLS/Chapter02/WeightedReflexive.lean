module

public import Toric.CLS.Chapter02.SimplexQuotient
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# CLS Exercises 2.4.6--2.4.7

Weighted reflexive simplices are actual translated convex hulls.  The weighted
projective comparison fixes the monomial of every lattice point, including its
zeroth exponent; nonnegativity is stated before passage from integers to natural
exponents.  The Sylvester construction uses an explicit primitive recursion.
The cited maximum-volume assertion and historical lattice-point conjecture have
separate statuses.  The latter is excluded from the ordinary theorem backlog.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace Toric.CLS.Chapter02.WeightedReflexive

open Polytopes NormalFans ProjectiveToric PolytopeVarieties ProjectivePropertyExamples
open Toric.ConeFaceStatements

variable {n : ℕ}

/-- [source] CLS2011 [locator] Exercise 2.4.6, p.92, the sum of the weights.
[relation] actual finite sum q₀+...+qₙ.
[status] definition [scope] weights are natural numbers; positivity is a separate hypothesis. -/
def totalWeight (q : Fin (n + 1) → ℕ) : ℕ := ∑ i, q i

/-- [source] CLS2011 [locator] Exercise 2.4.6, p.92, hypotheses on q₀,...,qₙ.
[relation] exact first weight, order, positivity and divisibility requirements of the source.
[status] definition [scope] no reflexivity or projective-variety conclusion is built into this predicate. -/
def ReflexiveWeights (q : Fin (n + 1) → ℕ) : Prop :=
  q 0 = 1 ∧ Monotone q ∧ (∀ i, 0 < q i) ∧ ∀ i, q i ∣ totalWeight q

/-- [source] CLS2011 [locator] Exercise 2.4.6, p.92, k_i=(sum q_j)/q_i.
[relation] actual natural-number quotient for each nonzero homogeneous coordinate index.
[status] definition [scope] exact divisibility is part of ReflexiveWeights and reasserted in the construction target. -/
def weightedSimplexLength (q : Fin (n + 1) → ℕ) (i : Fin n) : ℕ :=
  totalWeight q / q i.succ

/-- [source] CLS2011 [locator] Exercise 2.4.6, p.92, the displayed simplex vertices.
[relation] the actual list 0,k₁e₁,...,kₙeₙ in the fixed integral lattice.
[status] definition [scope] translation by negative all-ones is applied only in weightedReflexivePolytope. -/
def weightedSimplexVertices (q : Fin (n + 1) → ℕ) : Fin (n + 1) → Lattice n :=
  Fin.cases 0 (fun i => weightedSimplexLength q i • basisVector i)

/-- [source] CLS2011 [locator] Exercise 2.4.6, p.92, P_(q₀,...,qₙ).
[relation] actual convex hull of the specified integral axis vertices translated by (-1,...,-1).
[status] definition [scope] the predicate Reflexive is defined independently using primitive facet normals. -/
def weightedReflexivePolytope (q : Fin (n + 1) → ℕ) : Set (RealSpace n) :=
  translate (fun _ => -1) (convexHull ℝ (Set.range (fun i => realize (weightedSimplexVertices q i))))

/-- [source] CLS2011 [locator] Exercise 2.4.6, p.92.
[relation] exact lengths, primitive positive weights, full-dimensional reflexivity and the literal facet inequalities.
[status] statement; unproved [scope] the final primitive normal is -q₁,...,-qₙ; primitivity follows from q₀=1 and divisibility, and is not assumed. -/
def exercise_2_4_6_Statement (q : Fin (n + 1) → ℕ) : Prop :=
  ReflexiveWeights q →
    (∀ i : Fin n, 0 < weightedSimplexLength q i ∧
      weightedSimplexLength q i * q i.succ = totalWeight q) ∧
    IsPrimitivePositiveWeights q ∧ IsSimplex (weightedReflexivePolytope q) ∧
    FullDimensional (weightedReflexivePolytope q) ∧ Reflexive (weightedReflexivePolytope q) ∧
    weightedReflexivePolytope q =
      {x | (∀ i : Fin n, -1 ≤ x i) ∧ -∑ i : Fin n, (q i.succ : ℝ) * x i ≥ -1}

/-- [source] CLS2011 [locator] Exercise 2.4.6, p.92, relation to Example 2.4.5.
[relation] all weights equal to one give literally the anticanonical simplex in the same coordinates.
[status] statement; unproved [scope] includes the rank-zero simplex. -/
def allOneWeightsStatement (n : ℕ) : Prop :=
  ReflexiveWeights (fun _ : Fin (n + 1) => 1) ∧
    weightedReflexivePolytope (fun _ : Fin (n + 1) => 1) = anticanonicalSimplex n

/-- [source] CLS2011 [locator] Exercise 2.4.6, p.92, weighted projective interpretation promised later.
[relation] actual integer exponent vector of the lattice point m in a k-fold dilated translated simplex.
[status] definition [scope] b_i=m_i+k for i>0 and b₀=k sum(q)-sum(q_i b_i); q₀=1 is required in later targets. -/
def weightedEmbeddingIntegerExponent (q : Fin (n + 1) → ℕ) (k : ℕ) (m : Lattice n) :
    Fin (n + 1) → ℤ :=
  Fin.cases ((k : ℤ) * (totalWeight q : ℤ) - ∑ i : Fin n, (q i.succ : ℤ) * (m i + k))
    (fun i => m i + k)

/-- [source] CLS2011 [locator] Exercise 2.4.6, p.92, actual weighted monomials of lattice points.
[relation] finitely supported natural exponent vector obtained from the specified integer exponents.
[status] definition [scope] its use on a lattice-point configuration is accompanied by an independent nonnegativity theorem, so truncation is never silently used to alter a negative exponent. -/
def weightedEmbeddingExponent (q : Fin (n + 1) → ℕ) (k : ℕ) (m : Lattice n) : Fin (n + 1) →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun i => (weightedEmbeddingIntegerExponent q k m i).toNat)
    (by intro i hi; simp)

/-- [source] CLS2011 [locator] Exercise 2.4.6, p.92, the actual coordinate forms of the weighted projective map.
[relation] monomials indexed by the same finite configuration as the embedded polytope variety.
[status] definition [scope] the scale comes from the explicit PolytopeEmbeddingData object. -/
def weightedEmbeddingForms (q : Fin (n + 1) → ℕ)
    (E : PolytopeEmbeddingData (weightedReflexivePolytope q)) :
    Fin E.coordinateCount → MvPolynomial (Fin (n + 1)) ℂ :=
  fun a => MvPolynomial.monomial (weightedEmbeddingExponent q E.scale (E.configuration a)) 1

/-- [source] CLS2011 [locator] Exercise 2.4.6, p.92, coordinate vector for the weighted projective comparison.
[relation] actual evaluation of the specified monomial forms on a homogeneous input vector.
[status] definition [scope] the vector is defined before any choice of projective representative or nonzero proof. -/
def weightedEmbeddingCoordinates (q : Fin (n + 1) → ℕ)
    (E : PolytopeEmbeddingData (weightedReflexivePolytope q))
    (x : Fin (n + 1) → ℂ) : Fin E.coordinateCount → ℂ :=
  fun a => MvPolynomial.aeval x (weightedEmbeddingForms q E a)

/-- [source] CLS2011 [locator] Exercise 2.4.6, p.92, well-definedness of the weighted projective comparison.
[relation] nonnegative integer exponents, exact weighted degree, genuine weighted homogeneity and absence of base points.
[status] statement; unproved [scope] the nonzero-coordinate conclusion is independent of the later isomorphism assertion. -/
def weightedEmbeddingWellDefinedStatement (q : Fin (n + 1) → ℕ)
    (E : PolytopeEmbeddingData (weightedReflexivePolytope q)) : Prop :=
  ReflexiveWeights q →
    (∀ a i, 0 ≤ weightedEmbeddingIntegerExponent q E.scale (E.configuration a) i) ∧
    (∀ a, ∑ i, q i * weightedEmbeddingExponent q E.scale (E.configuration a) i = E.scale * totalWeight q) ∧
    (∀ a, (weightedEmbeddingForms q E a).IsWeightedHomogeneous q (E.scale * totalWeight q)) ∧
    (∀ x : Fin (n + 1) → ℂ, x ≠ 0 → weightedEmbeddingCoordinates q E x ≠ 0)

/-- [source] CLS2011 [locator] Exercise 2.4.6, p.92, weighted projective space identification promised later.
[relation] actual weighted-projective isomorphism whose value on every nonzero representative is the fixed lattice-point monomial vector.
[status] statement; unproved; source forward-reference target.
[scope] both regularity directions are part of WeightedProjectiveIso; the actual exponent formula prevents an unrelated isomorphism from satisfying the source-map requirement. -/
def weightedReflexiveVarietyStatement (q : Fin (n + 1) → ℕ)
    (E : PolytopeEmbeddingData (weightedReflexivePolytope q)) : Prop :=
  ReflexiveWeights q →
    ∃ e : WeightedProjectiveIso q (embeddedPolytopeVariety E),
      ∀ x : Fin (n + 1) → ℂ, ∀ hx : x ≠ 0,
        ∃ hy : weightedEmbeddingCoordinates q E x ≠ 0,
          (e.toEquiv (weightedProjectiveMk q x hx)).val = projectiveMk (weightedEmbeddingCoordinates q E x) hy

/-- [source] CLS2011 [locator] Exercise 2.4.7, p.92, product recurrence for the Sylvester sequence.
[relation] explicit primitive recursion for the product of all preceding sequence entries.
[status] definition [scope] the initial empty product is one. -/
def sylvesterProduct : ℕ → ℕ
  | 0 => 1
  | k + 1 => sylvesterProduct k * (1 + sylvesterProduct k)

/-- [source] CLS2011 [locator] Exercise 2.4.7, p.92, a₀=2 and a_(k+1)=1+a₀...a_k.
[relation] the actual recursively constructed sequence, defined as one plus the preceding product.
[status] definition [scope] the exact source recurrence and sample values are separately asserted. -/
def sylvester (k : ℕ) : ℕ := 1 + sylvesterProduct k

/-- [source] CLS2011 [locator] Exercise 2.4.7, p.92, the sequence and its displayed beginning.
[relation] exact source recurrence and all five printed numerical entries.
[status] statement; unproved [scope] the product ranges over precisely the indices 0,...,k. -/
def sylvesterRecurrenceStatement : Prop :=
  sylvester 0 = 2 ∧ (∀ k, sylvester (k + 1) = 1 + ∏ j ∈ Finset.range (k + 1), sylvester j) ∧
    sylvester 1 = 3 ∧ sylvester 2 = 7 ∧ sylvester 3 = 43 ∧ sylvester 4 = 1807

/-- [source] CLS2011 [locator] Exercise 2.4.7, p.92, q₀=q₁=1 and the remaining weights.
[relation] exact finite weight vector using the displayed Sylvester quotients.
[status] definition [scope] the source restriction n≥3 is attached to all arithmetic and geometric assertions. -/
def sylvesterWeights (n : ℕ) : Fin (n + 1) → ℕ :=
  fun i => if i.val < 2 then 1 else 2 * (sylvester (n - 1) - 1) / sylvester (n - i.val)

/-- [source] CLS2011 [locator] Exercise 2.4.7, p.92, the quotients defining q_i.
[relation] all displayed divisions are exact and all sequence entries are positive.
[status] statement; unproved [scope] this prevents the natural-number divisions from concealing a remainder. -/
def sylvesterWeightArithmeticStatement (n : ℕ) : Prop :=
  3 ≤ n → (∀ k, 0 < sylvester k) ∧
    ∀ i : Fin (n + 1), 2 ≤ i.val →
      sylvester (n - i.val) ∣ 2 * (sylvester (n - 1) - 1) ∧
      sylvesterWeights n i * sylvester (n - i.val) = 2 * (sylvester (n - 1) - 1)

/-- [source] CLS2011 [locator] Exercise 2.4.7, p.92, the two printed weight vectors.
[relation] literal equality with (1,1,4,6) and (1,1,12,28,42).
[status] statement; unproved [scope] coordinates retain the source order. -/
def sylvesterWeightExamplesStatement : Prop :=
  sylvesterWeights 3 = ![1, 1, 4, 6] ∧ sylvesterWeights 4 = ![1, 1, 12, 28, 42]

/-- [source] CLS2011 [locator] Exercise 2.4.7, p.92, SQ'_n.
[relation] the actual weighted reflexive simplex built from the specified Sylvester weights.
[status] definition [scope] no volume extremality or lattice-point extremality is included in this definition. -/
def sylvesterReflexiveSimplex (n : ℕ) : Set (RealSpace n) :=
  weightedReflexivePolytope (sylvesterWeights n)

/-- [source] CLS2011 [locator] Exercise 2.4.7, p.92, the requested conclusion.
[relation] the exact weights satisfy every hypothesis of Exercise 2.4.6 and give the actual full-dimensional reflexive simplex.
[status] statement; unproved [scope] n≥3 is the source's hypothesis, including the n=3 example. -/
def exercise_2_4_7_Statement (n : ℕ) : Prop :=
  3 ≤ n → ReflexiveWeights (sylvesterWeights n) ∧
    IsSimplex (sylvesterReflexiveSimplex n) ∧ FullDimensional (sylvesterReflexiveSimplex n) ∧
    Reflexive (sylvesterReflexiveSimplex n)

/-- [source] CLS2011 [locator] Exercise 2.4.7 postscript, p.92, result attributed to reference [216].
[relation] maximal actual n-dimensional Lebesgue volume among full-dimensional reflexive lattice simplices.
[status] statement; unproved; cited external-result target.
[scope] n≥4; using ordinary instead of lattice-normalized volume multiplies both sides by the same n!, so the comparison is unchanged. -/
def sylvesterMaximumVolumeStatement (n : ℕ) : Prop :=
  4 ≤ n → ∀ P : Set (RealSpace n), Reflexive P → IsSimplex P → FullDimensional P →
    MeasureTheory.volume P ≤ MeasureTheory.volume (sylvesterReflexiveSimplex n)

/-- [source] CLS2011 [locator] Exercise 2.4.7 postscript, p.92, conjecture attributed to reference [216].
[relation] the historical conjectured comparison of actual lattice-point counts.
[status] historical_conjecture; unproved; excluded from admissible proof backlog.
[scope] this records the source's conjecture with n≥4 and does not claim its present-day status or use it as an assumption elsewhere. -/
def sylvesterMaximumLatticePointsHistoricalConjecture (n : ℕ) : Prop :=
  4 ≤ n → ∀ P : Set (RealSpace n), Reflexive P → IsSimplex P → FullDimensional P →
    (LatticePoints P).Finite ∧ (LatticePoints (sylvesterReflexiveSimplex n)).Finite ∧
      (LatticePoints P).ncard ≤ (LatticePoints (sylvesterReflexiveSimplex n)).ncard

end Toric.CLS.Chapter02.WeightedReflexive
