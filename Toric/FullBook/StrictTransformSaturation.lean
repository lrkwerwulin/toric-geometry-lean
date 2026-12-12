module

public import Toric.FullBook.AffineStrictTransform

/-! # Algebraic saturation and the affine rings of strict transforms -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.StrictTransformSaturation

universe u
variable {R : Type u} [CommRing R]

/-- [source] Stacks, algebra.tex and divisors.tex [locator] localization contraction in the affine strict-transform description.
[relation] membership in the actual saturation is annihilation into the ideal by some power of the exceptional equation.
[status] statement; unproved [scope] no domain or reducedness hypothesis is imposed. -/
def membershipStatement (J : Ideal R) (a : R) : Prop :=
  ∀ r : R, r ∈ AffineStrictTransform.saturation J a ↔ ∃ n : ℕ, a ^ n * r ∈ J

/-- [source] Stacks, divisors.tex [locator] quotient by sections supported on the exceptional divisor.
[relation] the actual map from R to the localization of R/J away from the exceptional equation.
[status] construction [scope] this map detects the elements killed away from the divisor. -/
def quotientLocalizationMap (J : Ideal R) (a : R) :
    R →+* Localization.Away (Ideal.Quotient.mk J a) :=
  (algebraMap (R ⧸ J) (Localization.Away (Ideal.Quotient.mk J a))).comp (Ideal.Quotient.mk J)

/-- [source] Stacks, divisors.tex [locator] affine quotient by exceptional power torsion in lemma-strict-transform.
[relation] the kernel of the specified quotient-localization map is exactly the saturation ideal.
[status] statement; unproved [scope] identifies the actual kernel, not just its radical. -/
def quotientKernelStatement (J : Ideal R) (a : R) : Prop :=
  RingHom.ker (quotientLocalizationMap J a) = AffineStrictTransform.saturation J a

/-- [source] Stacks, algebra.tex [locator] ideal contraction after localization.
[relation] saturation is the least ideal containing J from which multiplication by a can be cancelled.
[status] statement; unproved [scope] the closure condition is explicit for every ring element. -/
def leastSaturatedStatement (J : Ideal R) (a : R) : Prop :=
  IsLeast {K : Ideal R | J ≤ K ∧ ∀ r : R, a * r ∈ K → r ∈ K}
    (AffineStrictTransform.saturation J a)

/-- [source] CLS2011; Stacks localization [locator] exceptional-factor removal in Examples 5.1.16 and 5.2.11.
[relation] a power of the exceptional equation can be removed when its image is regular modulo the candidate strict ideal.
[status] statement; unproved [scope] regularity in R/K is required; common factors are not cancelled without it. -/
def removeExceptionalFactorStatement (K : Ideal R) (a : R) (n : ℕ) : Prop :=
  Ideal.Quotient.mk K a ∈ nonZeroDivisors (R ⧸ K) →
    AffineStrictTransform.saturation ((Ideal.span {a}) ^ n * K) a = K

variable (I J : Ideal R) (a : I)

/-- [source] Stacks, divisors.tex [locator] affine ring of the strict transform in lemma-strict-transform.
[relation] quotient of the actual blowup chart by the saturated total-transform ideal.
[status] construction [scope] the saturating element is the actual image of a in R[I/a]. -/
abbrev ChartRing :=
  (AffineBlowup.chartAlgebra I a) ⧸
    AffineStrictTransform.saturation (J.map (AffineBlowup.chartBaseMap I a))
      (AffineBlowup.chartBaseMap I a a.val)

/-- [source] Stacks, divisors.tex [locator] the strict-transform affine chart as a closed subscheme of the blowup chart.
[relation] the actual closed immersion defined by the saturated ideal quotient.
[status] construction [scope] no reduced quotient replaces this scheme-theoretic quotient. -/
def chartInclusion : Spec (CommRingCat.of (ChartRing I J a)) ⟶
    Spec (CommRingCat.of (AffineBlowup.chartAlgebra I a)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
    (AffineStrictTransform.saturation (J.map (AffineBlowup.chartBaseMap I a))
      (AffineBlowup.chartBaseMap I a a.val))))

/-- [source] Stacks, divisors.tex [locator] affine strict-transform description in the proof of lemma-strict-transform.
[relation] the actual restriction of the strict transform to a standard blowup chart has the constructed saturated quotient ring.
[status] statement; unproved [scope] the comparison commutes with the actual closed immersion into the chart. -/
def chartComparisonStatement : Prop :=
  ∃ e : pullback (AffineStrictTransform.inclusion I J) (AffineStrictTransform.chartMorphism I a) ≅
      Spec (CommRingCat.of (ChartRing I J a)),
    e.hom ≫ chartInclusion I J a =
      pullback.snd (AffineStrictTransform.inclusion I J) (AffineStrictTransform.chartMorphism I a)

end Toric.FullBook.StrictTransformSaturation
