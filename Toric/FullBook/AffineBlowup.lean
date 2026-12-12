module

public import Toric.FullBook.ReesGrading
public import Toric.FullBook.EffectiveCartierIdeals
public import Toric.FullBook.ProjectiveGeometry

/-! # Blowup of an affine scheme in an actual ideal

This is Proj of the constructed ideal-power Rees algebra. Both the base
morphism and the exceptional closed subscheme are canonical constructions.
The universal property and geometric comparison theorems remain targets.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.AffineBlowup

universe u

/-- [source] Stacks, divisors.tex [locator] lemma-blowing-up-affine.
[relation] the actual affine base Spec(R).
[status] construction [scope] arbitrary commutative rings. -/
abbrev Base (R : Type u) [CommRing R] : Scheme.{u} := Spec (CommRingCat.of R)

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- [source] Stacks, divisors.tex [locator] definition-blow-up and lemma-blowing-up-affine.
[relation] the actual Proj scheme of the direct sum of the actual ideal powers.
[status] construction [scope] not an unspecified scheme satisfying blowup properties. -/
def scheme : Scheme.{u} := Proj (ReesGrading.grading I)

/-- [source] Stacks, divisors.tex [locator] the affine blowup morphism.
[relation] the canonical Proj-to-degree-zero map followed by the specified base-ring map.
[status] construction [scope] both ring maps are actual maps of the constructed Rees algebra. -/
def projection : scheme I ⟶ Base R :=
  Proj.toSpecZero (ReesGrading.grading I) ≫
    Spec.map (CommRingCat.ofHom (ReesGrading.baseToZero I))

/-- [source] Stacks, divisors.tex [locator] ideal sheaf defining the center of an affine blowup.
[relation] the actual quasi-coherent ideal data obtained from I through the canonical Spec global-section isomorphism.
[status] construction [scope] the ideal is transported by the fixed canonical ring map. -/
def baseIdeal : (Base R).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (I.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)

/-- [source] Stacks, divisors.tex [locator] definition-blow-up, center.
[relation] the actual closed subscheme defined by the transported ideal I.
[status] construction [scope] nilpotent scheme structure is retained. -/
def center : Scheme.{u} := (baseIdeal I).subscheme

/-- [source] Stacks, divisors.tex [locator] center inclusion in the blowup definition.
[relation] the canonical closed immersion of the center into Spec(R).
[status] construction [scope] its defining ideal is the actual transported I. -/
def centerInclusion : center I ⟶ Base R := (baseIdeal I).subschemeι

/-- [source] Stacks, divisors.tex [locator] affine center of the blowup.
[relation] the constructed center identifies over Spec(R) with Spec(R/I).
[status] statement; unproved [scope] the required scheme isomorphism commutes with the quotient-ring closed immersion. -/
def centerComparisonStatement : Prop :=
  ∃ e : center I ≅ Spec (CommRingCat.of (R ⧸ I)),
    e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = centerInclusion I

/-- [source] Stacks, divisors.tex [locator] definition-blow-up, exceptional divisor.
[relation] the actual pullback ideal of the center under the constructed blowup projection.
[status] construction [scope] uses the canonical ideal pullback, with the full closed-subsheme structure. -/
def exceptionalIdeal : (scheme I).IdealSheafData := (baseIdeal I).comap (projection I)

/-- [source] Stacks, divisors.tex [locator] exceptional divisor b^(-1)(Z).
[relation] the actual closed subscheme cut out by the pulled-back center ideal.
[status] construction [scope] effectivity and the Cartier property are stated separately. -/
def exceptional : Scheme.{u} := (exceptionalIdeal I).subscheme

/-- [source] Stacks, divisors.tex [locator] exceptional divisor inclusion.
[relation] the canonical closed immersion of the exceptional subscheme in the blowup.
[status] construction [scope] not merely the set-theoretic inverse image. -/
def exceptionalInclusion : exceptional I ⟶ scheme I := (exceptionalIdeal I).subschemeι

/-- [source] Stacks, divisors.tex [locator] b^(-1)(Z) in definition-blow-up.
[relation] the exceptional subscheme is canonically the actual fiber product with the center.
[status] proved construction [scope] the isomorphism is Mathlib's ideal-pullback comparison. -/
def exceptionalPullbackIso :
    exceptional I ≅ pullback (projection I) (centerInclusion I) :=
  (baseIdeal I).comapIso (projection I)

/-- [source] Stacks, divisors.tex [locator] complement of the center.
[relation] the actual open complement of the ideal's closed support.
[status] construction [scope] this retains the same center ideal as the blowup. -/
def centerComplement : (Base R).Opens := (baseIdeal I).support.compl

/-- [source] Stacks, divisors.tex [locator] blowing up is an isomorphism outside the center.
[relation] the actual restriction of the canonical projection to the center complement is an isomorphism.
[status] statement; unproved [scope] no replacement morphism or merely bijective point map is used. -/
def isIsoAwayStatement : Prop := IsIso (morphismRestrict (projection I) (centerComplement I))

/-- [source] Stacks, algebra.tex and divisors.tex [locator] definition-blow-up and lemma-blowing-up-affine.
[relation] the actual standard Proj open D_+(a^(1)).
[status] construction [scope] a may be zero or a zerodivisor; the resulting open may be empty. -/
def chartOpen (a : I) : (scheme I).Opens :=
  Proj.basicOpen (ReesGrading.grading I) (ReesGrading.degreeOne I a)

/-- [source] Stacks, algebra.tex [locator] definition-blow-up, second clause.
[relation] the affine blowup algebra R[I/a] is the actual degree-zero homogeneous localization at a^(1).
[status] construction [scope] this differs from simply localizing R at a. -/
abbrev chartAlgebra (a : I) :=
  HomogeneousLocalization.Away (ReesGrading.grading I) (ReesGrading.degreeOne I a)

/-- [source] Stacks, algebra.tex [locator] base-ring map into R[I/a].
[relation] the canonical ring homomorphism from R into the actual affine blowup algebra.
[status] construction [scope] composed through the specified degree-zero Rees map. -/
def chartBaseMap (a : I) : R →+* chartAlgebra I a :=
  (HomogeneousLocalization.fromZeroRingHom (ReesGrading.grading I)
    (Submonoid.powers (ReesGrading.degreeOne I a))).comp (ReesGrading.baseToZero I)

/-- [source] Stacks, algebra.tex [locator] x/a^d in the description after definition-blow-up.
[relation] the actual homogeneous fraction with numerator x in I^d and denominator a^d.
[status] construction [scope] valid even when a is zero or a zerodivisor. -/
def fraction (a : I) (d : ℕ) (x : ReesGrading.coefficientPiece I d) : chartAlgebra I a :=
  HomogeneousLocalization.Away.mk (ReesGrading.grading I)
    (show ReesGrading.degreeOne I a ∈ ReesGrading.grading I 1 from
      ⟨⟨a.val, by simpa [ReesGrading.coefficientPiece] using a.property⟩, rfl⟩)
    d (ReesGrading.component I d x)
    (by simpa using ReesGrading.component_mem I d x)

/-- [source] Stacks, algebra.tex [locator] description following definition-blow-up.
[relation] every element of the actual affine blowup algebra has the prescribed fraction form.
[status] statement; unproved [scope] numerators belong to the actual powers I^d. -/
def fractionSurjectiveStatement (a : I) : Prop :=
  ∀ z : chartAlgebra I a, ∃ d : ℕ, ∃ x : ReesGrading.coefficientPiece I d,
    fraction I a d x = z

/-- [source] Stacks, algebra.tex [locator] equality criterion following definition-blow-up.
[relation] equality of two fractions is the literal power-torsion relation in R.
[status] statement; unproved [scope] the extra power of a is essential in rings with zerodivisors. -/
def fractionEqualityStatement (a : I) : Prop :=
  ∀ (d e : ℕ) (x : ReesGrading.coefficientPiece I d) (y : ReesGrading.coefficientPiece I e),
    fraction I a d x = fraction I a e y ↔
      ∃ k : ℕ, a.val ^ k * (a.val ^ e * x.val - a.val ^ d * y.val) = 0

/-- [source] Stacks, divisors.tex [locator] affine chart comparison in lemma-blowing-up-affine.
[relation] the standard blowup open is canonically the spectrum of the constructed affine blowup algebra.
[status] proved construction [scope] uses the actual Proj structure sheaf and degree-one membership. -/
def chartIsoSpec (a : I) :
    (chartOpen I a).toScheme ≅ Spec (CommRingCat.of (chartAlgebra I a)) :=
  Proj.basicOpenIsoSpec (ReesGrading.grading I) _
    ⟨⟨a.val, by simpa [ReesGrading.coefficientPiece] using a.property⟩, rfl⟩ (by decide : 0 < 1)

/-- [source] Stacks, divisors.tex [locator] lemma-blowing-up-affine.
[relation] the degree-one opens associated to every element of I cover the actual blowup scheme.
[status] statement; unproved [scope] no finite generation is needed for this cover. -/
def chartsCoverStatement : Prop := (⨆ a : I, chartOpen I a) = ⊤

/-- [source] Stacks, divisors.tex [locator] lemma-blowing-up-gives-effective-Cartier-divisor.
[relation] the actual exceptional ideal is locally generated by a nonzerodivisor.
[status] statement; unproved [scope] uses the general effective-Cartier-ideal definition, without an integrality assumption. -/
def exceptionalCartierStatement : Prop :=
  EffectiveCartierIdeals.IsEffectiveCartierIdeal (exceptionalIdeal I)

/-- [source] Stacks, divisors.tex [locator] lemma-universal-property-blowing-up.
[relation] every morphism whose pulled-back center is effective Cartier factors uniquely through the constructed projection.
[status] statement; unproved [scope] uniqueness is equality of actual scheme morphisms over Spec(R). -/
def universalPropertyStatement : Prop :=
  ∀ (Y : Scheme.{u}) (f : Y ⟶ Base R),
    EffectiveCartierIdeals.IsEffectiveCartierIdeal ((baseIdeal I).comap f) →
      ∃! g : Y ⟶ scheme I, g ≫ projection I = f

/-- [source] Stacks, divisors.tex [locator] projectivity of a finite-type blowup.
[relation] the canonical projection is projective when the center ideal is finitely generated.
[status] statement; unproved [scope] projective means a closed immersion into finite projective space over the actual base. -/
def projectiveStatement : Prop :=
  I.FG → ProjectiveGeometry.IsProjectiveOverAffine R (projection I)

end Toric.FullBook.AffineBlowup
