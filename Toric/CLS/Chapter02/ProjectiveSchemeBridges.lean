module
public import Toric.CLS.Chapter02.WeightedProjective

/-! CLS §2.0, mechanically separated from ProjectiveBasics.
Original declarations are retained with recorded elaboration repairs. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped BigOperators TensorProduct

namespace Toric.CLS.Chapter02

variable {n m r s t : ℕ}

/-- [source] CLS2011 [locator] Z-grading on C[V]_{xbar_i}, p.51.
[relation] actual homogeneous fraction set of prescribed integer degree d-k.
[status] definition [scope] numerator degree and denominator exponent are recorded separately. -/
def localizedHomogeneousFractions (V : Set (ProjectivePoint s)) (i : Fin s) (e : ℤ) :
    Set (Localization.Away (coordinateClass V i)) :=
  {z | ∃ d k : ℕ, ∃ f : ProjectivePolynomial s,
    f.IsHomogeneous d ∧ (d : ℤ) - (k : ℤ) = e ∧
      z = principalFraction (coordinateClass V i) (homogeneousClass V f) k}

/-- [source] CLS2011 [locator] Z-grading on C[V]_{xbar_i}, p.51.
[relation] actual complex submodule spanned by homogeneous fractions of the specified degree.
[status] definition [scope] equality with the displayed fraction set and direct-sum decomposition are separate targets. -/
def coordinateLocalizationPiece (V : Set (ProjectivePoint s)) (i : Fin s) (e : ℤ) :
    Submodule ℂ (Localization.Away (coordinateClass V i)) :=
  Submodule.span ℂ (localizedHomogeneousFractions V i e)

/-- [source] CLS2011 [locator] Z-grading and (2.0.6), p.51.
[relation] complete integer grading and exact identification of its zero piece with the actual chart subalgebra.
[status] statement; unproved [scope] no grading data is assumed or installed; even a zero localization is included. -/
def coordinateLocalizationGradingStatement (V : Set (ProjectivePoint s)) (i : Fin s) : Prop :=
  Nonempty (GradedAlgebra (coordinateLocalizationPiece V i)) ∧
    (∀ e : ℤ, (coordinateLocalizationPiece V i e : Set (Localization.Away (coordinateClass V i))) =
      localizedHomogeneousFractions V i e) ∧
    (coordinateLocalizationPiece V i 0 : Set (Localization.Away (coordinateClass V i))) =
      (by
        change Set (Localization.Away (homogeneousClass V (MvPolynomial.X i)))
        exact (ChartCoordinateAlgebra V i).carrier)

/-- [source] CLS2011 [locator] affine charts and relation with Proj, pp.51--52.
[relation] reuse mathlib's canonical scheme chart isomorphism for the actual standard polynomial Proj.
[status] construction from an existing mathlib theorem [scope] this connects schemes to homogeneous localization, without asserting all scheme points are complex points. -/
def ambientProjectiveChartSchemeIso (i : Fin s) :=
  AlgebraicGeometry.Proj.basicOpenIsoSpec (standardGrading s)
    (MvPolynomial.X i : ProjectivePolynomial s)
    (m := 1) (MvPolynomial.isHomogeneous_X (R := ℂ) i) (by decide : 0 < 1)

/-- [source] CLS2011 [locator] weighted projective space and Proj connection, pp.52--53.
[relation] reuse mathlib's canonical affine-chart scheme isomorphism for the actual weighted grading.
[status] construction from an existing mathlib theorem [scope] the coordinate's weight must be strictly positive. -/
def weightedProjectiveChartSchemeIso (q : Fin s → ℕ) (i : Fin s) (hi : 0 < q i) :=
  AlgebraicGeometry.Proj.basicOpenIsoSpec (weightedGrading q)
    (MvPolynomial.X i : ProjectivePolynomial s)
    (MvPolynomial.isWeightedHomogeneous_X (R := ℂ) q i) hi

/-- [source] CLS2011 [locator] affine charts and Lemma 2.0.3, pp.51--52.
[relation] classical chart points are exactly complex algebra points of the actual zero-degree localization.
[status] statement; unproved [scope] the normalized coordinate values fix the point correspondence uniquely. -/
def chartComplexPointsStatement (V : Set (ProjectivePoint s)) (i : Fin s) : Prop :=
  IsProjectiveVariety V →
    ∃ e : projectiveChart V i ≃ (ChartCoordinateAlgebra V i →ₐ[ℂ] ℂ),
      ∀ p, ∀ j : Fin s, e p (chartCoordinateRatio V i j) = normalizedRepresentative i p.val j

/-- [source] CLS2011 [locator] irreducible projective varieties, p.51.
[relation] the prime homogeneous-ideal predicate agrees with nonempty closed-set irreducibility.
[status] statement; unproved [scope] irreducibility is not confused with smoothness, normality or projective normality. -/
def projectiveIrreducibilityStatement (V : Set (ProjectivePoint s)) : Prop :=
  IsIrreducibleProjectiveVariety V ↔ IsProjectiveVariety V ∧ V.Nonempty ∧
    ∀ A B : Set (ProjectivePoint s), IsProjectiveVariety A → IsProjectiveVariety B →
      V ⊆ A ∪ B → V ⊆ A ∨ V ⊆ B

/-- [source] CLS2011 [locator] homogeneous-coordinate maps and affine chart transitions, pp.51--54.
[relation] representative independence of the specified normalized chart coordinates.
[status] statement; unproved [scope] both chosen and arbitrary representatives must use the same nonzero chart coordinate. -/
def normalizedChartDescentStatement (p : ProjectivePoint s) (i : Fin s) : Prop :=
  ∀ x : Fin s → ℂ, ∀ hx : x ≠ 0, projectiveMk x hx = p →
    (p.rep i ≠ 0 ↔ x i ≠ 0) ∧
    (x i ≠ 0 → normalizedRepresentative i p = fun j => x j / x i)

/-- [source] CLS2011 [locator] intersections of affine pieces, p.52.
[relation] exact normalized-coordinate transition formula on a nonempty chart overlap.
[status] statement; unproved [scope] denominator nonvanishing is explicit in both charts. -/
def affineChartTransitionStatement (p : ProjectivePoint s) (i j : Fin s) : Prop :=
  p.rep i ≠ 0 → p.rep j ≠ 0 →
    ∀ k : Fin s, normalizedRepresentative j p k =
      normalizedRepresentative i p k / normalizedRepresentative i p j

/-- [source] CLS2011 [locator] affine pieces are Zariski open, p.51.
[relation] the actual coordinate chart is open in the explicitly generated projective Zariski topology.
[status] statement; unproved [scope] valid for every ambient subset V with its induced equation topology. -/
def projectiveChartOpenStatement (V : Set (ProjectivePoint s)) (i : Fin s) : Prop :=
  @IsOpen V (projectiveZariskiTopology V) {p : V | p.val ∈ projectiveChart V i}

/-- [source] CLS2011 [locator] inverse to (2.0.3), p.51.
[relation] the normalized affine point itself is the homogeneous-coordinate inverse image.
[status] statement; unproved [scope] supplies its nonzero proof, chart membership and exact normalized coordinate identity. -/
def normalizedChartInverseStatement (V : Set (ProjectivePoint s)) (i : Fin s) : Prop :=
  ∀ x : affinePiece V i, ∃ hx : x.val ≠ 0,
    projectiveMk x.val hx ∈ projectiveChart V i ∧
      normalizedRepresentative i (projectiveMk x.val hx) = x.val

/-- [source] CLS2011 [locator] bihomogeneous equations on products, pp.52--53.
[relation] exact independent scaling in the x and y blocks, and representative-invariant vanishing.
[status] statement; unproved [scope] the two complex units are quantified independently. -/
def bihomogeneousScalingStatement (f : BiprojectivePolynomial s t) (a b : ℕ) : Prop :=
  IsBihomogeneous f a b →
    (∀ lam μ : ℂˣ, ∀ x : Fin s → ℂ, ∀ y : Fin t → ℂ,
      MvPolynomial.aeval (Sum.elim ((lam : ℂ) • x) ((μ : ℂ) • y)) f =
        (lam : ℂ) ^ a * (μ : ℂ) ^ b * MvPolynomial.aeval (Sum.elim x y) f) ∧
    (∀ p : ProjectivePoint s × ProjectivePoint t,
      biprojectiveVanishes f p ↔ birepresentativeEval p f = 0)

/-- [source] CLS2011 [locator] I(V) is a bihomogeneous ideal, p.52.
[relation] the actual vanishing ideal is homogeneous for the actual two-block grading.
[status] statement; unproved [scope] every subset V is permitted; no arbitrary grading predicate is supplied. -/
def biprojectiveIdealHomogeneityStatement (V : Set (ProjectivePoint s × ProjectivePoint t)) : Prop :=
  (biprojectiveVanishingIdeal V).IsHomogeneous (standardBigrading s t)

/-- [source] CLS2011 [locator] weighted homogeneous ideals, p.53.
[relation] the actual weighted vanishing ideal respects the actual weight-q grading.
[status] statement; unproved [scope] degree-zero and empty-variety cases are included. -/
def weightedProjectiveIdealHomogeneityStatement (q : Fin s → ℕ)
    (V : Set (WeightedProjectivePoint q)) : Prop :=
  (weightedProjectiveVanishingIdeal q V).IsHomogeneous (weightedGrading q)

/-- [source] CLS2011 [locator] Example 2.0.1, p.50; Example 1.1.6, p.13.
[relation] exact equality of the rational normal curve's homogeneous vanishing ideal with the specified minors ideal.
[status] statement; unproved [scope] positive degree; supplements the image and cone identifications without replacing them. -/
def rationalNormalCurveIdealStatement (d : ℕ) : Prop :=
  0 < d → projectiveVanishingIdeal (rationalNormalCurve d) =
    Ideal.span (Chapter01.Section11.degreeMinors d)

/-- [source] CLS2011 [locator] later weighted projective embeddings, p.54.
[relation] actual finite vector of weighted monomials on the affine coordinate space.
[status] definition [scope] the exponent vectors are natural, and their common weighted degree is stated separately. -/
def weightedMonomialCoordinates (A : Fin r → (Fin s →₀ ℕ)) (x : Fin s → ℂ) : Fin r → ℂ :=
  fun j => ∏ i : Fin s, x i ^ (A j i)

/-- [source] CLS2011 [locator] weighted embedding forward reference, p.54.
[relation] a finite family of actual monomials of one positive weighted degree realizes a projective embedding.
[status] forward-reference statement; unproved [scope] all source weights are positive and primitive;
the isomorphism is bound on every nonzero representative to the specified monomial coordinate map. -/
def weightedProjectiveEmbeddingExistenceStatement (q : Fin s → ℕ) : Prop :=
  IsPrimitivePositiveWeights q →
    ∃ d r : ℕ, 0 < d ∧ 0 < r ∧ ∃ A : Fin r → (Fin s →₀ ℕ),
      (∀ j : Fin r, (∑ i : Fin s, A j i * q i) = d) ∧
      ∃ W : Set (ProjectivePoint r), IsProjectiveVariety W ∧
        ∃ e : WeightedProjectiveIso q W,
          ∀ x : Fin s → ℂ, ∀ hx : x ≠ 0,
            ∃ hA : weightedMonomialCoordinates A x ≠ 0,
              (e.toEquiv (weightedProjectiveMk q x hx)).val =
                projectiveMk (weightedMonomialCoordinates A x) hA

end Toric.CLS.Chapter02
