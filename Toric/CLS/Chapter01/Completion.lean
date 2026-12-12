module

public import Toric.CLS.Chapter01.BackgroundExercises
public import Mathlib.RingTheory.AdicCompletion.Algebra

/-!
# CLS Chapter 1: the actual completion in Exercise 1.0.10

This module supplies the inverse-limit object omitted by a finite-jet-only
formulation of the second bullet.  `AdicCompletion` is Mathlib's subtype of
compatible families in the quotients by the powers of the specified ideal.
Its ring operations, coefficient algebra, canonical map, projections and lift
are the actual Mathlib constructions.  The source comparison is stated for
the same formal expansion at every finite level and on the completion.

The mathematical assertions below are unproved proposition definitions.
No existence of a comparison map or of an isomorphism is built into the data.
-/

@[expose] public noncomputable section

namespace Toric.CLS.Chapter01.Completion

variable {n : ℕ}

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, second bullet, finite quotients.
[relation] actual quotient of the local ring by the kth power of its maximal ideal.
[status] definition [scope] k ranges over all natural numbers, including the zero quotient at k = 0. -/
abbrev localJet (V : Set (Fin n → ℂ)) (p : V) (k : ℕ) :=
  localRingAt V p ⧸ (localMaximalIdeal V p) ^ k

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, inverse-limit display.
[relation] actual transition homomorphism in the system of local jets.
[status] definition [scope] the direction is from the larger exponent to the smaller exponent. -/
def localJetTransition (V : Set (Fin n → ℂ)) (p : V)
    {k l : ℕ} (hkl : k ≤ l) : localJet V p l →ₐ[ℂ] localJet V p k :=
  Ideal.Quotient.factorₐ ℂ (Ideal.pow_le_pow_right hkl)

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, definition of the completed local ring.
[relation] actual maximal-ideal-adic inverse limit, using Mathlib's compatible-family construction.
[status] definition [scope] the ideal and the ring are the previously constructed localMaximalIdeal and localRingAt. -/
abbrev localCompletion (V : Set (Fin n → ℂ)) (p : V) :=
  AdicCompletion (localMaximalIdeal V p) (localRingAt V p)

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, canonical map to the completion.
[relation] actual complex-algebra map sending an element to its compatible residue classes.
[status] definition [scope] defined for every specified point; no injectivity or smoothness is presumed. -/
def localCompletionMap (V : Set (Fin n → ℂ)) (p : V) :
    localRingAt V p →ₐ[ℂ] localCompletion V p where
  toFun := AdicCompletion.of (localMaximalIdeal V p) (localRingAt V p)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, inverse-limit projections.
[relation] actual kth quotient projection from the completed local ring.
[status] definition [scope] Mathlib's evalₐ removes the harmless factor I^k times the top ideal. -/
def localCompletionProjection (V : Set (Fin n → ℂ)) (p : V) (k : ℕ) :
    localCompletion V p →ₐ[ℂ] localJet V p k :=
  (AdicCompletion.evalₐ (localMaximalIdeal V p) k).restrictScalars ℂ

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, canonical-map well-definedness.
[relation] fixes the canonical map by its residue at every finite level.
[status] statement; unproved [scope] all elements of the actual local ring and all exponents. -/
def localCompletionCanonicalDiagramStatement (V : Set (Fin n → ℂ)) (p : V) : Prop :=
  ∀ k : ℕ, ∀ a : localRingAt V p,
    localCompletionProjection V p k (localCompletionMap V p a) =
      Ideal.Quotient.mk ((localMaximalIdeal V p) ^ k) a

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, inverse-limit compatibility.
[relation] the actual quotient projections commute with all transition homomorphisms.
[status] statement; unproved [scope] compatibility for every pair of ordered exponents. -/
def localCompletionTransitionStatement (V : Set (Fin n → ℂ)) (p : V) : Prop :=
  ∀ (k l : ℕ) (hkl : k ≤ l),
    (localJetTransition V p hkl).comp (localCompletionProjection V p l) =
      localCompletionProjection V p k

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, inverse-limit display.
[relation] exact compatible-residue-family characterization of the constructed completion.
[status] statement; unproved [scope] existence and uniqueness are conclusions for every compatible family, not fields or assumptions on the completion. -/
def localCompletionInverseLimitStatement (V : Set (Fin n → ℂ)) (p : V) : Prop :=
  ∀ q : (k : ℕ) → localJet V p k,
    (∀ (k l : ℕ) (hkl : k ≤ l), localJetTransition V p hkl (q l) = q k) →
      ∃! x : localCompletion V p, ∀ k : ℕ, localCompletionProjection V p k x = q k

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, inverse-limit construction.
[relation] actual algebra homomorphism induced by a compatible family of maps to the local jets.
[status] definition [scope] the only supplied condition is the transition compatibility required to define the lift. -/
def localCompletionLift (V : Set (Fin n → ℂ)) (p : V)
    {A : Type*} [CommRing A] [Algebra ℂ A]
    (f : (k : ℕ) → A →ₐ[ℂ] localJet V p k)
    (hf : ∀ {k l : ℕ} (hkl : k ≤ l), (localJetTransition V p hkl).comp (f l) = f k) :
    A →ₐ[ℂ] localCompletion V p :=
  AdicCompletion.liftAlgHom (localMaximalIdeal V p) f hf

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, universal property of the inverse limit.
[relation] the constructed lift is the unique complex-algebra map with the prescribed finite projections.
[status] statement; unproved [scope] all complex algebras and compatible algebra-map families. -/
def localCompletionLiftStatement (V : Set (Fin n → ℂ)) (p : V)
    {A : Type*} [CommRing A] [Algebra ℂ A]
    (f : (k : ℕ) → A →ₐ[ℂ] localJet V p k)
    (hf : ∀ {k l : ℕ} (hkl : k ≤ l), (localJetTransition V p hkl).comp (f l) = f k) : Prop :=
  (∀ k : ℕ,
    (localCompletionProjection V p k).comp (localCompletionLift V p f hf) = f k) ∧
  ∀ F : A →ₐ[ℂ] localCompletion V p,
    (∀ k : ℕ, (localCompletionProjection V p k).comp F = f k) →
      F = localCompletionLift V p f hf

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, formal-series comparison in the second bullet.
[relation] actual completion of the formal power-series ring at the ideal generated by its variables.
[status] definition [scope] finitely many formal variables over the complex numbers. -/
abbrev formalSeriesCompletion (d : ℕ) :=
  AdicCompletion (formalCoordinateIdeal d) (MvPowerSeries (Fin d) ℂ)

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, formal-series inverse-limit comparison.
[relation] actual canonical map from a series to all of its finite jets.
[status] definition [scope] the ideal is formalCoordinateIdeal, not an unspecified topology or filtration. -/
def formalSeriesCompletionMap (d : ℕ) :
    MvPowerSeries (Fin d) ℂ →ₐ[ℂ] formalSeriesCompletion d :=
  IsScalarTower.toAlgHom ℂ (MvPowerSeries (Fin d) ℂ) (formalSeriesCompletion d)

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, inference from all finite jets to power series.
[relation] the separatedness and completeness fact needed on the target of the formal expansion.
[status] statement; unproved [scope] completion is with respect to the powers of the actual coordinate ideal. -/
def formalSeriesAdicCompletenessStatement (d : ℕ) : Prop :=
  IsAdicComplete (formalCoordinateIdeal d) (MvPowerSeries (Fin d) ℂ)

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, formal-series inverse-limit comparison.
[relation] actual completion of the series ring is isomorphic to that same ring, compatibly with the canonical map.
[status] statement; unproved [scope] the isomorphism is a complex-algebra isomorphism and is fixed by its value on every series. -/
def formalSeriesCompletionComparisonStatement (d : ℕ) : Prop :=
  ∃! e : formalSeriesCompletion d ≃ₐ[ℂ] MvPowerSeries (Fin d) ℂ,
    ∀ f : MvPowerSeries (Fin d) ℂ, e (formalSeriesCompletionMap d f) = f

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, second bullet, compatible expansion and completion isomorphism.
[relation] specifies the same expansion map, finite-jet isomorphisms and completed algebra isomorphism in one commuting diagram.
[status] definition [scope] no isomorphism or expansion is assumed to exist; this is a concrete compatibility relation on displayed maps. -/
def HasCompatibleCompletionComparison (V : Set (Fin n → ℂ)) (p : V)
    (φ : localRingAt V p →ₐ[ℂ] MvPowerSeries (Fin (affineDimension V)) ℂ)
    (e : localCompletion V p ≃ₐ[ℂ] MvPowerSeries (Fin (affineDimension V)) ℂ) : Prop :=
  (∀ a : localRingAt V p, e (localCompletionMap V p a) = φ a) ∧
  ∀ k : ℕ,
    ∃ eₖ : localJet V p k ≃ₐ[ℂ]
        (MvPowerSeries (Fin (affineDimension V)) ℂ ⧸
          formalCoordinateIdeal (affineDimension V) ^ k),
      (∀ a : localRingAt V p,
        eₖ (Ideal.Quotient.mk ((localMaximalIdeal V p) ^ k) a) =
          Ideal.Quotient.mk (formalCoordinateIdeal (affineDimension V) ^ k) (φ a)) ∧
      ∀ x : localCompletion V p,
        eₖ (localCompletionProjection V p k x) =
          Ideal.Quotient.mk (formalCoordinateIdeal (affineDimension V) ^ k) (e x)

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, second bullet, "This implies that the completion ... is isomorphic".
[relation] a specified formal expansion inducing every jet isomorphism extends uniquely to the actual completion isomorphism.
[status] statement; unproved [scope] the finite-jet condition is explicit; no smoothness is additionally needed after that condition is supplied. -/
def formalJetsDetermineCompletionStatement (V : Set (Fin n → ℂ)) (p : V)
    (φ : localRingAt V p →ₐ[ℂ] MvPowerSeries (Fin (affineDimension V)) ℂ) : Prop :=
  HasFormalJetIsomorphisms V p φ →
    ∃! e : localCompletion V p ≃ₐ[ℂ] MvPowerSeries (Fin (affineDimension V)) ℂ,
      HasCompatibleCompletionComparison V p φ e

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, second bullet, smooth completed local ring.
[relation] complete source assertion, with an expansion and completion isomorphism tied to the same finite-jet identifications.
[status] statement; unproved [scope] V is irreducible affine, p is smooth, and the number of formal variables is the source dimension dim V. -/
def smoothLocalCompletionStatement (V : Set (Fin n → ℂ)) (p : V) : Prop :=
  IsIrreducibleAffineVariety V → IsSmoothAt V p →
    ∃ φ : localRingAt V p →ₐ[ℂ] MvPowerSeries (Fin (affineDimension V)) ℂ,
    ∃ e : localCompletion V p ≃ₐ[ℂ] MvPowerSeries (Fin (affineDimension V)) ℂ,
      HasFormalJetIsomorphisms V p φ ∧ HasCompatibleCompletionComparison V p φ e

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, first bullet.
[relation] the actual complex formal power-series ring is a unique factorization domain and hence integrally closed.
[status] statement; unproved [scope] all finite numbers d of formal variables; the domain property is a conclusion, not an instance hypothesis. -/
def formalPowerSeriesFactorialStatement (d : ℕ) : Prop :=
  IsDomain (MvPowerSeries (Fin d) ℂ) ∧
    UniqueFactorizationMonoid (MvPowerSeries (Fin d) ℂ) ∧
      IsIntegrallyClosed (MvPowerSeries (Fin d) ℂ)

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, first paragraph before the three bullets.
[relation] the actual formal power-series ring is local and its unique maximal ideal is generated by the formal variables.
[status] statement; unproved [scope] localness and maximality are conclusions; the maximal ideal is the explicitly defined formalCoordinateIdeal. -/
def formalPowerSeriesLocalStatement (d : ℕ) : Prop :=
  IsLocalRing (MvPowerSeries (Fin d) ℂ) ∧
    (formalCoordinateIdeal d).IsMaximal ∧
      ∀ I : Ideal (MvPowerSeries (Fin d) ℂ), I.IsMaximal ↔ I = formalCoordinateIdeal d

/-- [source] CLS2011 [locator] Exercise 1.0.10, p.10, final sentence after part (c).
[relation] the actual local ring at a smooth point of an irreducible affine variety is a unique factorization domain.
[status] statement; unproved [scope] affine irreducibility and smoothness are explicit hypotheses; both the domain property and unique factorization are conclusions. -/
def smoothLocalFactorialStatement (V : Set (Fin n → ℂ)) (p : V) : Prop :=
  IsIrreducibleAffineVariety V → IsSmoothAt V p →
    IsDomain (localRingAt V p) ∧ UniqueFactorizationMonoid (localRingAt V p)

end Toric.CLS.Chapter01.Completion
