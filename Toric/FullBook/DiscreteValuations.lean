module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Ideal.Height

/-!
# CLS §4.0: discrete valuations and codimension-one local rings

The valuation takes values in Z with a top value at zero. Its restriction to
nonzero field elements is constructed as the book's surjective group map.
The valuation ring and the localization images are actual subrings.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Toric.FullBook.DiscreteValuations

universe u
variable (K : Type u) [Field K]

/-- [source] CLS2011 [locator] Definition 4.0.2.
[relation] a Z-valued additive valuation, extended by infinity at zero, attaining every integer.
[status] structure definition [scope] the corresponding surjective homomorphism on K* is constructed below. -/
structure DiscreteValuation where
  valuation : AddValuation K (WithTop ℤ)
  surjective : ∀ z : ℤ, ∃ x : K, valuation x = z

variable {K}

/-- [source] CLS2011 [locator] Definition 4.0.2.
[relation] actual integer value on a nonzero field element.
[status] construction [scope] removing infinity is justified by the unit's nonzero proof. -/
def order (v : DiscreteValuation K) (x : Kˣ) : ℤ :=
  (v.valuation (x : K)).untop (v.valuation.ne_top_iff.mpr x.ne_zero)

/-- [source] CLS2011 [locator] Definition 4.0.2.
[relation] restriction and extension recover the same valuation on K*.
[status] proved construction [scope] actual integer coercion into Z with infinity. -/
theorem order_coe (v : DiscreteValuation K) (x : Kˣ) :
    (order v x : WithTop ℤ) = v.valuation (x : K) :=
  WithTop.coe_untop _ _

/-- [source] CLS2011 [locator] Definition 4.0.2.
[relation] multiplication adds the integer orders on the book's group K*.
[status] proved construction [scope] Multiplicative is only the notation converting Z's additive law to a group law. -/
def orderHom (v : DiscreteValuation K) : Kˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (order v x)
  map_one' := by
    change order v 1 = 0
    apply WithTop.coe_injective
    rw [order_coe]
    exact v.valuation.map_one
  map_mul' x y := by
    change order v (x*y) = order v x + order v y
    apply WithTop.coe_injective
    rw [WithTop.coe_add,order_coe,order_coe,order_coe]
    exact v.valuation.map_mul _ _

/-- [source] CLS2011 [locator] onto condition in Definition 4.0.2.
[relation] the constructed homomorphism to Z attains every integer.
[status] proved construction [scope] a finite valuation value forces a nonzero field element. -/
theorem orderHom_surjective (v : DiscreteValuation K) : Function.Surjective (orderHom v) := by
  intro z
  obtain ⟨x,hx⟩ := v.surjective (Multiplicative.toAdd z)
  have hn : x ≠ 0 := by
    intro h
    subst x
    simpa using hx
  refine ⟨Units.mk0 x hn, ?_⟩
  change order v (Units.mk0 x hn) = Multiplicative.toAdd z
  apply WithTop.coe_injective
  rw [order_coe]
  exact hx

/-- [source] CLS2011 [locator] the sum inequality in Definition 4.0.2.
[relation] the constructed order has exactly the book's inequality whenever x+y is nonzero.
[status] proved construction [scope] zero is excluded only from the group-valued formulation. -/
theorem order_add (v : DiscreteValuation K) (x y : Kˣ) (h : (x : K) + y ≠ 0) :
    min (order v x) (order v y) ≤ order v (Units.mk0 ((x : K)+y) h) := by
  apply WithTop.coe_le_coe.mp
  rw [WithTop.coe_min,order_coe,order_coe,order_coe]
  exact v.valuation.map_add _ _

/-- [source] CLS2011 [locator] the valuation ring in Definition 4.0.2.
[relation] the actual subring of K consisting of elements with nonnegative valuation, including zero.
[status] construction [scope] ring closure and locality are inherited from the genuine valuation-subring construction. -/
def integer (v : DiscreteValuation K) : ValuationSubring K :=
  (AddValuation.toValuation v.valuation).valuationSubring

/-- [source] CLS2011 [locator] the displayed ring in Definition 4.0.2.
[relation] exact membership in the constructed valuation ring.
[status] proved construction [scope] infinity at zero makes the inequality valid also for zero. -/
theorem mem_integer (v : DiscreteValuation K) (x : K) :
    x ∈ integer v ↔ (0 : WithTop ℤ) ≤ v.valuation x := Iff.rfl

/-- [source] CLS2011 [locator] Proposition 4.0.3(a).
[relation] an element of the actual valuation ring is a unit exactly when its valuation is zero.
[status] proved construction [scope] the element is already in the nonnegative valuation subring. -/
theorem integer_isUnit_iff (v : DiscreteValuation K) (x : integer v) :
    IsUnit x ↔ v.valuation (x : K) = 0 :=
  (Valuation.valuationSubring.integers (AddValuation.toValuation v.valuation)).isUnit_iff_valuation_eq_one

/-- [source] CLS2011 [locator] Proposition 4.0.3(b).
[relation] the actual maximal ideal consists exactly of elements of positive valuation, including zero.
[status] proved construction [scope] the ring's local structure is provided by its valuation-subring instance. -/
theorem integer_mem_maximalIdeal (v : DiscreteValuation K) (x : integer v) :
    x ∈ IsLocalRing.maximalIdeal (integer v) ↔ (0 : WithTop ℤ) < v.valuation (x : K) :=
  Valuation.mem_maximalIdeal_iff K (AddValuation.toValuation v.valuation)

/-- [source] CLS2011 [locator] Definition 4.0.2 and Proposition 4.0.3.
[relation] discreteness makes the constructed valuation subring a DVR in Mathlib's ring-theoretic sense.
[status] statement; unproved [scope] this is not supplied as an instance on the input valuation. -/
def integerDVRStatement (v : DiscreteValuation K) : Prop := IsDiscreteValuationRing (integer v)

/-- [source] CLS2011 [locator] Proposition 4.0.3(c)--(f).
[relation] integral closedness, principal ideals, Noetherianity and the exact proper prime ideals of the actual subring.
[status] statement; unproved [scope] the first two clauses are proved separately above; the remaining four are retained here. -/
def integerPropertiesStatement (v : DiscreteValuation K) : Prop :=
  IsIntegrallyClosed (integer v) ∧ IsPrincipalIdealRing (integer v) ∧
    IsNoetherianRing (integer v) ∧
    ∀ P : Ideal (integer v), P.IsPrime → P = ⊥ ∨ P = IsLocalRing.maximalIdeal (integer v)

/-- [source] CLS2011 [locator] fraction field in Definition 4.0.2.
[relation] the original field is the field of fractions of the constructed integer subring.
[status] statement; unproved [scope] uses the actual inclusion of this subring in K. -/
def fractionFieldStatement (v : DiscreteValuation K) : Prop := IsFractionRing (integer v) K

/-- [source] CLS2011 [locator] Theorem 4.0.4; Stacks lemma-characterize-dvr.
[relation] all four conditions refer to the same Noetherian local domain of Krull dimension one.
[status] statement; unproved [scope] regularity uses the actual minimal-generator/Krull-dimension definition. -/
def equivalencesStatement (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsLocalRing R] : Prop :=
  ringKrullDim R = 1 →
    (IsDiscreteValuationRing R ↔ IsIntegrallyClosed R) ∧
    (IsDiscreteValuationRing R ↔ (IsLocalRing.maximalIdeal R).IsPrincipal) ∧
    (IsDiscreteValuationRing R ↔ IsRegularLocalRing R)

/-- [source] CLS2011 [locator] equations (4.0.2)--(4.0.3).
[relation] the actual localization at the complement of the specified prime ideal.
[status] construction [scope] the affine generic-divisor interpretation is a separate comparison. -/
abbrev atPrime (R : Type u) [CommRing R] (P : Ideal R) [P.IsPrime] := Localization.AtPrime P

/-- [source] CLS2011 [locator] Proposition 4.0.7(a).
[relation] height-one localization of a Noetherian normal domain is a DVR.
[status] statement; unproved [scope] Noetherianity is explicit, as supplied by the book's affine coordinate-ring setting. -/
def heightOneDVRStatement (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] (P : Ideal R) [P.IsPrime] : Prop :=
  P.height = 1 → IsDiscreteValuationRing (atPrime R P)

/-- [source] CLS2011 [locator] localizations inside the fraction field, Theorem 4.0.14.
[relation] the canonical localization map into the same actual fraction field.
[status] construction [scope] denominators outside a prime ideal are nonzero. -/
def atPrimeToFraction (R : Type u) [CommRing R] [IsDomain R] (P : Ideal R) [P.IsPrime] :
    atPrime R P →+* FractionRing R :=
  IsLocalization.lift (fun y : P.primeCompl => IsUnit.mk0 (algebraMap R (FractionRing R) y)
    ((IsFractionRing.to_map_eq_zero_iff (K := FractionRing R)).not.mpr
      (fun h => y.property (h ▸ P.zero_mem))))

/-- [source] CLS2011 [locator] the intersection in Theorem 4.0.14.
[relation] the actual image subring of each localization in the common fraction field.
[status] construction [scope] all compared subrings have the same ambient field. -/
def atPrimeImage (R : Type u) [CommRing R] [IsDomain R] (P : Ideal R) [P.IsPrime] :
    Subring (FractionRing R) := (atPrimeToFraction R P).range

/-- [source] CLS2011 [locator] Theorem 4.0.14; Stacks lemma-normal-domain-intersection-localizations-height-1.
[relation] membership in the original ring is equivalent to membership in every actual height-one localization image.
[status] statement; unproved [scope] no arbitrary embeddings or substitute subrings are used. -/
def intersectionStatement (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] : Prop :=
  ∀ x : FractionRing R,
    (∃ r : R, algebraMap R (FractionRing R) r = x) ↔
      ∀ P : PrimeSpectrum R, P.asIdeal.height = 1 →
        x ∈ atPrimeImage R P.asIdeal

end Toric.FullBook.DiscreteValuations
