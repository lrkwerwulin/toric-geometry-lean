module
public import Toric.CLS.Chapter01.Background
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# CLS §1.0 examples and exercises: explicit statement targets

These are propositions to be proved, not theorem proofs. The examples keep
actual equations and maps. Principal opens are represented by their closed
affine graph; an open torus is not incorrectly asserted to be a closed subset
of its original affine ambient space. Exercise 1.0.10 keeps the hypotheses on
the formal expansion map and its jet quotients explicit.

Source: Cox--Little--Schenck, Toric Varieties (2011), §1.0, pp.3--10;
source SHA256 b636f63835f372e9cadbc9f667f47882c43f0c87ed92c12e1f968620b0ad53de.
-/

@[expose] public noncomputable section

open scoped BigOperators TensorProduct

namespace Toric.CLS.Chapter01

variable {n m s : ℕ}

/-- [source] CLS2011 [locator] Example 1.0.2, p.5.
[relation] product of the actual affine coordinate variables.
[status] definition [scope] the empty product is 1 when n=0. -/
def coordinateProduct (n : ℕ) : MvPolynomial (Fin n) ℂ :=
  ∏ i : Fin n, MvPolynomial.X i

/-- [source] CLS2011 [locator] Example 1.0.2, p.5.
[relation] actual open torus locus in affine n-space.
[status] definition [scope] this locus need not be closed in the given ambient space. -/
def polynomialTorus (n : ℕ) : Set (Fin n → ℂ) := { p | ∀ i, p i ≠ 0 }

/-- [source] CLS2011 [locator] Example 1.0.2, p.5.
[relation] polynomial open-locus and Laurent coordinate-ring descriptions.
[status] statement; unproved [scope] the coordinate ring is taken from the closed graph realizing the open locus. -/
def example1_0_2Statement (n : ℕ) : Prop :=
  polynomialTorus n = Set.univ \ MvPolynomial.zeroLocus ℂ
      (Ideal.span ({coordinateProduct n} : Set (MvPolynomial (Fin n) ℂ))) ∧
    Nonempty (Localization.Away (coordinateProduct n) ≃ₐ[ℂ]
      AddMonoidAlgebra ℂ (Lattice n)) ∧
    Nonempty (CoordinateRing (principalOpenGraph Set.univ (coordinateProduct n)) ≃ₐ[ℂ]
      AddMonoidAlgebra ℂ (Lattice n))

/-- [source] CLS2011 [locator] Examples 1.0.4, 1.0.5, 1.0.8, pp.5--7.
[relation] actual affine cusp equation x^3=y^2.
[status] definition [scope] coordinates 0 and 1 are the book's x and y. -/
def cusp : Set (Fin 2 → ℂ) := { p | p 0 ^ 3 = p 1 ^ 2 }

/-- [source] CLS2011 [locator] Example 1.0.4, p.5.
[relation] class of the first coordinate polynomial in the cusp coordinate ring.
[status] definition [scope] quotient by the actual vanishing ideal. -/
def cuspX : CoordinateRing cusp :=
  Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ cusp) (MvPolynomial.X (0 : Fin 2))

/-- [source] CLS2011 [locator] Example 1.0.4, p.5.
[relation] class of the second coordinate polynomial in the cusp coordinate ring.
[status] definition [scope] quotient by the actual vanishing ideal. -/
def cuspY : CoordinateRing cusp :=
  Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ cusp) (MvPolynomial.X (1 : Fin 2))

/-- [source] CLS2011 [locator] Example 1.0.4, p.5.
[relation] exact defining ideal, irreducibility and nonnormality assertions.
[status] statement; unproved [scope] no irreducibility premise is silently assumed. -/
def example1_0_4Statement : Prop :=
  IsIrreducibleAffineVariety cusp ∧
    MvPolynomial.vanishingIdeal ℂ cusp =
      Ideal.span ({MvPolynomial.X (0 : Fin 2) ^ 3 - MvPolynomial.X (1 : Fin 2) ^ 2} :
        Set (MvPolynomial (Fin 2) ℂ)) ∧
    ¬ IsNormalAffineVariety cusp

/-- [source] CLS2011 [locator] Examples 1.0.4--1.0.5, p.5.
[relation] actual fraction y-bar/x-bar.
[status] definition [scope] the domain instance is explicit and is supplied once the
separately stated cusp irreducibility has been proved. -/
def cuspIntegralFraction [IsDomain (CoordinateRing cusp)] : FractionRing (CoordinateRing cusp) :=
  algebraMap (CoordinateRing cusp) (FractionRing (CoordinateRing cusp)) cuspY /
    algebraMap (CoordinateRing cusp) (FractionRing (CoordinateRing cusp)) cuspX

/-- [source] CLS2011 [locator] Example 1.0.4, p.5.
[relation] the displayed integral element lies outside the coordinate ring and squares to x-bar.
[status] statement; unproved [scope] the fraction field is enabled by the explicit domain instance. -/
def cuspIntegralFractionStatement [IsDomain (CoordinateRing cusp)] : Prop :=
  cuspIntegralFraction ^ 2 =
      algebraMap (CoordinateRing cusp) (FractionRing (CoordinateRing cusp)) cuspX ∧
    cuspIntegralFraction ∉ Set.range
      (algebraMap (CoordinateRing cusp) (FractionRing (CoordinateRing cusp))) ∧
    IsIntegral (CoordinateRing cusp) cuspIntegralFraction

/-- [source] CLS2011 [locator] Example 1.0.5, p.5; Exercise 1.0.6, p.9.
[relation] actual parametrization t maps to (t^2,t^3), including membership in the cusp.
[status] definition [scope] the elementary ring identity only constructs the map; normalization is not proved. -/
def cuspParametrization : ↥(Set.univ : Set (Fin 1 → ℂ)) → cusp :=
  fun t => ⟨![t.val 0 ^ 2, t.val 0 ^ 3], by
    change (t.val 0 ^ 2) ^ 3 = (t.val 0 ^ 3) ^ 2
    ring⟩

/-- [source] CLS2011 [locator] Example 1.0.5, p.5; Exercise 1.0.6, p.9.
[relation] the actual integral closure is generated over C by y-bar/x-bar.
[status] statement; unproved [scope] both sides live in the actual cusp fraction field. -/
def example1_0_5IntegralClosureStatement [IsDomain (CoordinateRing cusp)] : Prop :=
  ∀ z : FractionRing (CoordinateRing cusp),
    IsIntegral (CoordinateRing cusp) z ↔
      z ∈ Algebra.adjoin ℂ ({cuspIntegralFraction} : Set (FractionRing (CoordinateRing cusp)))

/-- [source] CLS2011 [locator] Example 1.0.5, p.5; Exercise 1.0.6, p.9.
[relation] affine-line normalization with the specified point map and canonical coordinate-ring inclusion.
[status] statement; unproved [scope] the algebra isomorphism is linked to t maps to (t^2,t^3) by evaluation. -/
def example1_0_5NormalizationMapStatement : Prop :=
  PolynomialMapOn Set.univ cusp cuspParametrization ∧
    ∃ e : CoordinateRing (Set.univ : Set (Fin 1 → ℂ)) ≃ₐ[ℂ]
        normalizationCoordinateAlgebra cusp,
      ∀ t : ↥(Set.univ : Set (Fin 1 → ℂ)), ∀ g : CoordinateRing cusp,
        coordinateEvaluation Set.univ t (e.symm (algebraMap (CoordinateRing cusp)
          (normalizationCoordinateAlgebra cusp) g)) =
            coordinateEvaluation cusp (cuspParametrization t) g

/-- [source] CLS2011 [locator] Example 1.0.8, p.7.
[relation] the origin is exactly the singular locus of the cusp.
[status] statement; unproved [scope] equality is with the explicit zero vector in C^2. -/
def example1_0_8Statement : Prop :=
  ∀ p : cusp, IsSingularAt cusp p ↔ (p : Fin 2 → ℂ) = 0

/-- [source] CLS2011 [locator] Example 1.0.8, p.7, displayed Jacobian row.
[relation] exact linear map represented by the row (3a^2,-2b).
[status] statement; unproved [scope] holds at every ambient point p=(a,b), including the cusp origin. -/
def example1_0_8JacobianStatement (p : Fin 2 → ℂ) : Prop :=
  differentialAt p (MvPolynomial.X (0 : Fin 2) ^ 3 -
      MvPolynomial.X (1 : Fin 2) ^ 2) =
    (3 * p 0 ^ 2) • LinearMap.proj (0 : Fin 2) -
      (2 * p 1) • LinearMap.proj (1 : Fin 2)

/-- [source] CLS2011 [locator] Example 1.0.10, p.8.
[relation] product with affine space gives a polynomial algebra over the coordinate ring.
[status] statement; unproved [scope] V may be reducible. -/
def example1_0_10AffineStatement (V : Set (Fin n → ℂ)) (m : ℕ) : Prop :=
  IsAffineVariety V →
    Nonempty (CoordinateRing (affineProduct V (Set.univ : Set (Fin m → ℂ))) ≃ₐ[ℂ]
      MvPolynomial (Fin m) (CoordinateRing V)) ∧
    MvPolynomial.vanishingIdeal ℂ (affineProduct V (Set.univ : Set (Fin m → ℂ))) =
      Ideal.map (MvPolynomial.rename (Fin.castAdd m)).toRingHom
        (MvPolynomial.vanishingIdeal ℂ V)

/-- [source] CLS2011 [locator] Example 1.0.10, p.8.
[relation] product with the torus gives the corresponding Laurent coefficient extension.
[status] statement; unproved [scope] the torus is represented by its closed affine graph. -/
def example1_0_10TorusStatement (V : Set (Fin n → ℂ)) (m : ℕ) : Prop :=
  IsAffineVariety V →
    Nonempty (CoordinateRing (affineProduct V
      (principalOpenGraph (Set.univ : Set (Fin m → ℂ)) (coordinateProduct m))) ≃ₐ[ℂ]
        AddMonoidAlgebra (CoordinateRing V) (Lattice m))

/-- [source] CLS2011 [locator] Example 1.0.11, pp.8--9.
[relation] actual parabola used to distinguish the two Zariski topologies.
[status] definition [scope] first and second coordinates are the source x and y. -/
def parabola : Set (Fin 2 → ℂ) := { p | p 1 = p 0 ^ 2 }

/-- [source] CLS2011 [locator] Example 1.0.11, pp.8--9.
[relation] the parabola is affine closed but not closed in the product of the two line Zariski topologies.
[status] statement; unproved [scope] both factors use their specified generated Zariski topology. -/
def example1_0_11Statement : Prop :=
  IsAffineVariety parabola ∧
    (letI : TopologicalSpace ↥(Set.univ : Set (Fin 1 → ℂ)) := zariskiTopologyOn Set.univ
     ¬ IsClosed { p : ↥(Set.univ : Set (Fin 1 → ℂ)) ×
         ↥(Set.univ : Set (Fin 1 → ℂ)) | p.2.val 0 = (p.1.val 0) ^ 2 })

/-- [source] CLS2011 [locator] Exercise 1.0.1, p.9.
[relation] the exercise asks for exactly Lemma 1.0.1.
[status] statement; unproved [scope] alias of the full source target, not an additional axiom. -/
def exercise1_0_1Statement (R : Type*) [CommRing R] [Algebra ℂ R] : Prop :=
  lemma1_0_1Statement R

/-- [source] CLS2011 [locator] Exercise 1.0.2, p.9, equivalence of fractions.
[relation] exact zero-divisor-safe localization equality criterion.
[status] statement; unproved [scope] R is a commutative complex algebra; S excludes 0. -/
def exercise1_0_2EquivalenceStatement (R : Type*) [CommRing R] [Algebra ℂ R]
    (S : Submonoid R) : Prop :=
  (0 : R) ∉ S → ∀ g h : R, ∀ s t : S,
    (Localization.mk g s = Localization.mk h t ↔
      ∃ u : S, (u : R) * ((t : R) * g - (s : R) * h) = 0)

/-- [source] CLS2011 [locator] Exercise 1.0.2(a), p.9.
[relation] addition and multiplication formulas in the actual quotient localization.
[status] statement; unproved [scope] the quotient already has its mathlib complex-algebra structure. -/
def exercise1_0_2aStatement (R : Type*) [CommRing R] [Algebra ℂ R]
    (S : Submonoid R) : Prop :=
  (0 : R) ∉ S → ∀ g h : R, ∀ s t : S,
    Localization.mk g s + Localization.mk h t =
      Localization.mk ((t : R) * g + (s : R) * h) (s * t) ∧
    Localization.mk g s * Localization.mk h t = Localization.mk (g * h) (s * t)

/-- [source] CLS2011 [locator] Exercise 1.0.2(b), p.9.
[relation] reducedness survives localization.
[status] statement; unproved [scope] zero divisors are allowed in R. -/
def exercise1_0_2bStatement (R : Type*) [CommRing R] [Algebra ℂ R]
    (S : Submonoid R) : Prop :=
  (0 : R) ∉ S → IsReduced R → IsReduced (Localization S)

/-- [source] CLS2011 [locator] Exercise 1.0.3(a), p.9.
[relation] principal localization remains finitely generated and reduced.
[status] statement; unproved [scope] the nonzero f hypothesis and both properties of R are explicit. -/
def exercise1_0_3aStatement (R : Type*) [CommRing R] [Algebra ℂ R] (f : R) : Prop :=
  Algebra.FiniteType ℂ R → IsReduced R → f ≠ 0 →
    Algebra.FiniteType ℂ (Localization.Away f) ∧ IsReduced (Localization.Away f)

/-- [source] CLS2011 [locator] Exercise 1.0.3(b), p.9; Specm convention after (1.0.1), p.4.
[relation] point-level principal-open identification via algebra homomorphisms to C.
[status] statement; unproved [scope] compatibility with the actual localization map fixes the equivalence. -/
def exercise1_0_3bStatement (R : Type*) [CommRing R] [Algebra ℂ R] (f : R) : Prop :=
  Algebra.FiniteType ℂ R → IsReduced R → f ≠ 0 →
    ∃ e : (Localization.Away f →ₐ[ℂ] ℂ) ≃ { p : R →ₐ[ℂ] ℂ // p f ≠ 0 },
      ∀ p : Localization.Away f →ₐ[ℂ] ℂ, ∀ a : R,
        (e p).val a = p (algebraMap R (Localization.Away f) a)

/-- [source] CLS2011 [locator] Exercise 1.0.3(b), p.9; principal-open construction, pp.4--5.
[relation] affine realization of the localization with the prescribed map to the original affine variety.
[status] statement; unproved [scope] every chosen coordinate-ring realization R≃C[V] is respected;
the evaluation identity fixes the geometric map as the principal-open graph projection. -/
def exercise1_0_3bGeometryStatement (R : Type*) [CommRing R] [Algebra ℂ R]
    (f : R) (V : Set (Fin n → ℂ)) (e : R ≃ₐ[ℂ] CoordinateRing V) : Prop :=
  IsAffineVariety V → f ≠ 0 →
    ∃ g : MvPolynomial (Fin n) ℂ,
      Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ V) g = e f ∧
      IsAffineVariety (principalOpenGraph V g) ∧
        ∃ E : Localization.Away f ≃ₐ[ℂ] CoordinateRing (principalOpenGraph V g),
          ∀ p : principalOpenGraph V g, ∀ a : R,
            coordinateEvaluation (principalOpenGraph V g) p
              (E (algebraMap R (Localization.Away f) a)) =
            coordinateEvaluation V (principalOpenGraphProjection V g p) (e a)

/-- [source] CLS2011 [locator] Exercise 1.0.3(c), p.9, and Equation (1.0.2), p.4.
[relation] exact image of the localization inside the fraction field.
[status] statement; unproved [scope] R is a domain; the embedding extends the canonical inclusion. -/
def exercise1_0_3cStatement (R : Type*) [CommRing R] [IsDomain R] [Algebra ℂ R]
    (f : R) : Prop :=
  f ≠ 0 → ∃ e : Localization.Away f →+* FractionRing R,
    Function.Injective e ∧
      (∀ a : R, e (algebraMap R (Localization.Away f) a) = algebraMap R (FractionRing R) a) ∧
      ∀ x : FractionRing R,
        (∃ z : Localization.Away f, e z = x) ↔
          ∃ g : R, ∃ k : ℕ,
            x = algebraMap R (FractionRing R) g / (algebraMap R (FractionRing R) f) ^ k

/-- [source] CLS2011 [locator] Exercise 1.0.4(a), p.9.
[relation] actual multiplicative subset of functions nonzero at p.
[status] definition [scope] closure is proved solely by evaluation being an algebra homomorphism. -/
def evaluationNonvanishingSubmonoid (V : Set (Fin n → ℂ)) (p : V) :
    Submonoid (CoordinateRing V) where
  carrier := { g | coordinateEvaluation V p g ≠ 0 }
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change coordinateEvaluation V p (a * b) ≠ 0
    rw [map_mul]
    exact mul_ne_zero ha hb

/-- [source] CLS2011 [locator] Exercise 1.0.4(a), p.9.
[relation] the specified multiplicative subset is the prime complement used by the actual local ring.
[status] statement; unproved [scope] zero is excluded and the precise localization structure is retained. -/
def exercise1_0_4aStatement (V : Set (Fin n → ℂ)) (p : V) : Prop :=
  (0 : CoordinateRing V) ∉ evaluationNonvanishingSubmonoid V p ∧
    evaluationNonvanishingSubmonoid V p = (evaluationIdeal V p).primeCompl ∧
      IsLocalization (evaluationNonvanishingSubmonoid V p) (localRingAt V p)

/-- [source] CLS2011 [locator] Exercise 1.0.4(b), p.9.
[relation] well-defined evaluation on the local ring, with exactly the local maximal ideal as its kernel.
[status] statement; unproved [scope] uniqueness is fixed by extending the actual coordinate-ring evaluation. -/
def exercise1_0_4bStatement (V : Set (Fin n → ℂ)) (p : V) : Prop :=
  (∃! e : localRingAt V p →ₐ[ℂ] ℂ,
    (∀ a : CoordinateRing V,
      e (algebraMap (CoordinateRing V) (localRingAt V p) a) = coordinateEvaluation V p a) ∧
      RingHom.ker e.toRingHom = localMaximalIdeal V p) ∧
    ∀ J : Ideal (localRingAt V p), J.IsMaximal ↔ J = localMaximalIdeal V p

/-- [source] CLS2011 [locator] Exercise 1.0.4(c), p.9; §1.0, p.6.
[relation] local ring is exactly the rational functions whose denominator is nonzero at p.
[status] statement; unproved [scope] the explicitly required domain instance follows from the separately stated irreducibility criterion. -/
def exercise1_0_4cStatement (V : Set (Fin n → ℂ)) (p : V)
    [IsDomain (CoordinateRing V)] : Prop :=
  IsIrreducibleAffineVariety V →
    ∃ e : localRingAt V p →+* FractionRing (CoordinateRing V),
      Function.Injective e ∧
      (∀ a : CoordinateRing V,
        e (algebraMap (CoordinateRing V) (localRingAt V p) a) =
          algebraMap (CoordinateRing V) (FractionRing (CoordinateRing V)) a) ∧
      ∀ x : FractionRing (CoordinateRing V),
        (∃ z : localRingAt V p, e z = x) ↔
          ∃ a b : CoordinateRing V, coordinateEvaluation V p b ≠ 0 ∧
            x = algebraMap (CoordinateRing V) (FractionRing (CoordinateRing V)) a /
              algebraMap (CoordinateRing V) (FractionRing (CoordinateRing V)) b

/-- [source] CLS2011 [locator] Exercise 1.0.5, p.9.
[relation] a unique factorization domain is integrally closed.
[status] statement; unproved [scope] domain and UFD instances are explicit source hypotheses. -/
def exercise1_0_5Statement (R : Type*) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] : Prop := IsIntegrallyClosed R

/-- [source] CLS2011 [locator] Exercise 1.0.6, p.9.
[relation] both assertions requested by the exercise, using the specified integral element and parametrization.
[status] statement; unproved [scope] no unconnected isomorphism is substituted for the normalization map. -/
def exercise1_0_6Statement [IsDomain (CoordinateRing cusp)] : Prop :=
  example1_0_5IntegralClosureStatement ∧ example1_0_5NormalizationMapStatement

/-- [source] CLS2011 [locator] Exercise 1.0.7(a), p.9.
[relation] localization of a normal domain is normal.
[status] statement; unproved [scope] the multiplicative set excludes zero. -/
def exercise1_0_7aStatement (R : Type*) [CommRing R] [IsDomain R]
    (S : Submonoid R) : Prop :=
  (0 : R) ∉ S → IsIntegrallyClosed R → IsIntegrallyClosed (Localization S)

/-- [source] CLS2011 [locator] Exercise 1.0.7(b), p.9.
[relation] intersection of normal subrings with the specified common fraction field is normal.
[status] statement; unproved [scope] all rings are actual subrings of the same field K. -/
def exercise1_0_7bStatement (ι : Type*) (K : Type*) [Field K] (R : ι → Subring K) : Prop :=
  (∀ i, IsIntegrallyClosed (R i) ∧ IsFractionRing (R i) K) →
    IsIntegrallyClosed (↥(⨅ i, R i))

/-- [source] CLS2011 [locator] Exercise 1.0.8, p.9.
[relation] the tangent-space computation of affine n-space at every point.
[status] statement; unproved [scope] all points, including n=0. -/
def exercise1_0_8Statement (n : ℕ) : Prop :=
  ∀ p : ↥(Set.univ : Set (Fin n → ℂ)), tangentDimension Set.univ p = n

/-- [source] CLS2011 [locator] Equation (1.0.3), p.7; Exercise 1.0.9, p.9.
[relation] actual linear map represented by the Jacobian matrix.
[status] definition [scope] rows are the previously defined polynomial differentials. -/
def jacobianLinearMap (f : Fin s → MvPolynomial (Fin n) ℂ) (p : Fin n → ℂ) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin s → ℂ) :=
  LinearMap.pi (fun i => differentialAt p (f i))

/-- [source] CLS2011 [locator] Exercise 1.0.9, p.9, and Equation (1.0.3), p.7.
[relation] Jacobian rank criterion with the actual matrix-map rank.
[status] statement; unproved [scope] V is irreducible and the polynomials generate its vanishing ideal. -/
def exercise1_0_9Statement (V : Set (Fin n → ℂ)) (p : V)
    (f : Fin s → MvPolynomial (Fin n) ℂ) : Prop :=
  IsIrreducibleAffineVariety V → MvPolynomial.vanishingIdeal ℂ V = Ideal.span (Set.range f) →
    (IsSmoothAt V p ↔
      Module.finrank ℂ (LinearMap.range (jacobianLinearMap f (p : Fin n → ℂ))) =
        n - affineDimension V)

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, formal coordinate maximal ideal.
[relation] ideal generated by the actual power-series variables.
[status] definition [scope] d is the number of formal local coordinates. -/
def formalCoordinateIdeal (d : ℕ) : Ideal (MvPowerSeries (Fin d) ℂ) :=
  Ideal.span (Set.range (MvPowerSeries.X : Fin d → MvPowerSeries (Fin d) ℂ))

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, second bullet.
[relation] exact compatibility condition saying a formal expansion map induces all stated jet isomorphisms.
[status] definition [scope] actual algebra maps and quotient rings; compatibility fixes each induced map. -/
def HasFormalJetIsomorphisms (V : Set (Fin n → ℂ)) (p : V)
    (φ : localRingAt V p →ₐ[ℂ] MvPowerSeries (Fin (affineDimension V)) ℂ) : Prop :=
  ∀ k : ℕ,
    ∃ e : (localRingAt V p ⧸ (localMaximalIdeal V p) ^ k) ≃ₐ[ℂ]
        (MvPowerSeries (Fin (affineDimension V)) ℂ ⧸ formalCoordinateIdeal (affineDimension V) ^ k),
      ∀ a : localRingAt V p,
        e (Ideal.Quotient.mk ((localMaximalIdeal V p) ^ k) a) =
          Ideal.Quotient.mk (formalCoordinateIdeal (affineDimension V) ^ k) (φ a)

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, second bullet.
[relation] existence of the formal expansion map used in all three parts.
[status] statement; unproved [scope] smoothness and irreducibility are explicit, not hidden in the map type. -/
def smoothFormalExpansionStatement (V : Set (Fin n → ℂ)) (p : V) : Prop :=
  IsIrreducibleAffineVariety V → IsSmoothAt V p →
    ∃ φ : localRingAt V p →ₐ[ℂ] MvPowerSeries (Fin (affineDimension V)) ℂ,
      HasFormalJetIsomorphisms V p φ

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, third bullet.
[relation] Krull intersection assertion for every ideal of the local ring.
[status] statement; unproved [scope] powers start at one, as in the source. -/
def localKrullIntersectionStatement (V : Set (Fin n → ℂ)) (p : V) : Prop :=
  IsAffineVariety V → ∀ I : Ideal (localRingAt V p),
    I = ⨅ k : ℕ, I ⊔ (localMaximalIdeal V p) ^ (k + 1)

/-- [source] CLS2011 [locator] Exercise 1.0.10(a), p.10.
[relation] the source formal expansion map is injective.
[status] statement; unproved [scope] the map is required to induce the source jet isomorphisms. -/
def exercise1_0_10aStatement (V : Set (Fin n → ℂ)) (p : V)
    (φ : localRingAt V p →ₐ[ℂ] MvPowerSeries (Fin (affineDimension V)) ℂ) : Prop :=
  IsIrreducibleAffineVariety V → IsSmoothAt V p →
    HasFormalJetIsomorphisms V p φ → Function.Injective φ

/-- [source] CLS2011 [locator] Exercise 1.0.10(b), p.10.
[relation] divisibility descends from formal expansions to the actual local ring.
[status] statement; unproved [scope] the images are taken under the specified formal expansion map. -/
def exercise1_0_10bStatement (V : Set (Fin n → ℂ)) (p : V)
    (φ : localRingAt V p →ₐ[ℂ] MvPowerSeries (Fin (affineDimension V)) ℂ) : Prop :=
  IsIrreducibleAffineVariety V → IsSmoothAt V p → HasFormalJetIsomorphisms V p φ →
    ∀ a b : localRingAt V p, φ b ∣ φ a → b ∣ a

/-- [source] CLS2011 [locator] Exercise 1.0.10(c), p.10.
[relation] the smooth-point local ring is integrally closed.
[status] statement; unproved [scope] actual local ring; no formal-series conclusion is substituted for it. -/
def exercise1_0_10cStatement (V : Set (Fin n → ℂ)) (p : V) : Prop :=
  IsIrreducibleAffineVariety V → IsSmoothAt V p → IsIntegrallyClosed (localRingAt V p)

/-- [source] CLS2011 [locator] Exercise 1.0.11, p.10.
[relation] closure commutes with taking the product with an affine variety.
[status] statement; unproved [scope] S is a subset of the stated closed variety V. -/
def exercise1_0_11Statement (V : Set (Fin n → ℂ)) (W : Set (Fin m → ℂ))
    (S : Set (Fin n → ℂ)) : Prop :=
  IsAffineVariety V → IsAffineVariety W → S ⊆ V →
    affineProduct (ZariskiClosure S) W = ZariskiClosure (affineProduct S W)

/-- [source] CLS2011 [locator] Exercise 1.0.12, p.10.
[relation] the product of two irreducible complex affine varieties is irreducible.
[status] statement; unproved [scope] both irreducibility conditions are explicit. -/
def exercise1_0_12Statement (V : Set (Fin n → ℂ)) (W : Set (Fin m → ℂ)) : Prop :=
  IsIrreducibleAffineVariety V → IsIrreducibleAffineVariety W →
    IsIrreducibleAffineVariety (affineProduct V W)

end Toric.CLS.Chapter01
