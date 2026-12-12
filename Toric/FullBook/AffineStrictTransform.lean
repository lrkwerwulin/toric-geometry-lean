module

public import Toric.FullBook.AffineBlowup

/-! # Strict transforms of actual closed subschemes under an affine blowup

For a closed subscheme of Spec(R), take its total transform, restrict away
from the exceptional locus and take the scheme-theoretic closure. The
construction uses actual ideal pullback and pushforward, retaining scheme
structure rather than taking a closure of only the underlying points.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.AffineStrictTransform

universe u
variable {R : Type u} [CommRing R] (I J : Ideal R)

/-- [source] Stacks, divisors.tex; CLS2011 [locator] definition-strict-transform; Examples 5.1.16 and 5.2.11.
[relation] the actual ideal of the scheme-theoretic total transform of Spec(R/J).
[status] construction [scope] pullback is along the canonical Rees blowup projection. -/
def totalIdeal : (AffineBlowup.scheme I).IdealSheafData :=
  (AffineBlowup.baseIdeal J).comap (AffineBlowup.projection I)

/-- [source] Stacks, divisors.tex [locator] definition-strict-transform, complement of the exceptional divisor.
[relation] the actual inverse image of the complement of the center.
[status] construction [scope] defined independently of the closed subscheme being transformed. -/
def awayOpen : (AffineBlowup.scheme I).Opens :=
  AffineBlowup.projection I ⁻¹ᵁ AffineBlowup.centerComplement I

/-- [source] Stacks, divisors.tex [locator] closed-subscheme case of definition-strict-transform.
[relation] the strict-transform ideal is the scheme-theoretic closure of the total transform away from the exceptional locus.
[status] construction [scope] ideal map is the kernel of the actual composite closed/open morphism, not set-theoretic closure. -/
def strictIdeal : (AffineBlowup.scheme I).IdealSheafData :=
  ((totalIdeal I J).comap (awayOpen I).ι).map (awayOpen I).ι

/-- [source] Stacks, divisors.tex [locator] total transform of a closed subscheme.
[relation] the actual closed subscheme given by the pulled-back ideal J.
[status] construction [scope] exceptional components remain in the total transform. -/
def total : Scheme.{u} := (totalIdeal I J).subscheme

/-- [source] Stacks, divisors.tex; CLS2011 [locator] strict/proper transform in Examples 5.1.16 and 5.2.11.
[relation] the actual closed subscheme defined by the strict-transform ideal.
[status] construction [scope] retains nilpotent and multiplicity data of the scheme-theoretic closure. -/
def strict : Scheme.{u} := (strictIdeal I J).subscheme

/-- [source] Stacks, divisors.tex [locator] inclusion of strict transform in total transform.
[relation] the total-transform ideal is contained in its closure-contracted ideal.
[status] proved [scope] follows from the actual pullback/pushforward Galois connection. -/
theorem total_le_strict : totalIdeal I J ≤ strictIdeal I J :=
  Scheme.IdealSheafData.le_map_comap (totalIdeal I J) (awayOpen I).ι

/-- [source] Stacks, divisors.tex [locator] strict transform as a closed subscheme of the total transform.
[relation] the actual closed-subscheme inclusion induced by the proved ideal containment.
[status] construction [scope] its source and target are the two constructed transforms. -/
def strictToTotal : strict I J ⟶ total I J :=
  Scheme.IdealSheafData.inclusion (total_le_strict I J)

/-- [source] Stacks, divisors.tex [locator] strict transform inside the blowup.
[relation] the actual closed immersion from the strict transform into the ambient blowup.
[status] construction [scope] uses its defining ideal. -/
def inclusion : strict I J ⟶ AffineBlowup.scheme I := (strictIdeal I J).subschemeι

/-- [source] Stacks, divisors.tex [locator] compatibility of transform inclusions.
[relation] inclusion through the total transform equals the defining strict-transform inclusion.
[status] proved [scope] equality of actual scheme morphisms. -/
theorem strictToTotal_over :
    strictToTotal I J ≫ (totalIdeal I J).subschemeι = inclusion I J := by
  exact Scheme.IdealSheafData.inclusion_subschemeι (total_le_strict I J)

/-- [source] Stacks, divisors.tex [locator] morphism from the strict transform to the original closed subscheme.
[relation] the actual map through the total-transform fiber product and its second projection.
[status] construction [scope] target is the actual closed center Spec(R/J) model, not an arbitrary copy. -/
def toOriginal : strict I J ⟶ AffineBlowup.center J :=
  strictToTotal I J ≫ ((AffineBlowup.baseIdeal J).comapIso (AffineBlowup.projection I)).hom ≫
    pullback.snd (AffineBlowup.projection I) (AffineBlowup.centerInclusion J)

/-- [source] Stacks, divisors.tex [locator] the strict-transform commutative square.
[relation] the constructed map to the original subscheme commutes with both maps to Spec(R).
[status] statement; unproved [scope] every morphism in the square has been constructed explicitly. -/
def squareStatement : Prop :=
  toOriginal I J ≫ AffineBlowup.centerInclusion J = inclusion I J ≫ AffineBlowup.projection I

/-- [source] Stacks, divisors.tex [locator] closure agrees with the total transform off the exceptional divisor.
[relation] the two actual ideal data restrict to the same ideal on the center-complement preimage.
[status] statement; unproved [scope] equality includes the full scheme structure. -/
def agreementAwayStatement : Prop :=
  (strictIdeal I J).comap (awayOpen I).ι = (totalIdeal I J).comap (awayOpen I).ι

/-- [source] Stacks, divisors.tex [locator] lemma-strict-transform, first clause for closed affine subschemes.
[relation] the strict transform is the actual blowup of Spec(R/J) in the image of I, compatibly over Spec(R).
[status] statement; unproved [scope] the comparison uses the concrete quotient ring and its actual image ideal. -/
def blowupComparisonStatement : Prop :=
  ∃ e : strict I J ≅ AffineBlowup.scheme (I.map (Ideal.Quotient.mk J)),
    e.hom ≫ AffineBlowup.projection (I.map (Ideal.Quotient.mk J)) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) =
      inclusion I J ≫ AffineBlowup.projection I

/-- [source] Stacks, divisors.tex [locator] affine coordinate ideals of closed transforms.
[relation] the actual ideal in an affine coordinate ring obtained by pulling back and applying the canonical Gamma-Spec isomorphism.
[status] construction [scope] applicable to every actual affine chart morphism, whether or not an isomorphism has yet been proved. -/
def idealInAffineCoordinates {A : Type u} [CommRing A] {Y : Scheme.{u}}
    (K : Y.IdealSheafData) (i : Spec (CommRingCat.of A) ⟶ Y) : Ideal A :=
  ((K.comap i).ideal ⟨⊤, isAffineOpen_top _⟩).map
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom

/-- [source] Stacks, algebra.tex and divisors.tex [locator] strict transforms in an affine blowup chart.
[relation] the canonical chart morphism from Spec(R[I/a]) to the actual blowup.
[status] construction [scope] uses the existing standard Proj chart isomorphism. -/
def chartMorphism (a : I) : Spec (CommRingCat.of (AffineBlowup.chartAlgebra I a)) ⟶ AffineBlowup.scheme I :=
  (AffineBlowup.chartIsoSpec I a).inv ≫ (AffineBlowup.chartOpen I a).ι

/-- [source] Stacks, algebra.tex [locator] contraction of an ideal after principal localization.
[relation] the actual ideal saturation K:a^infinity, defined by localization and contraction.
[status] construction [scope] retains power torsion rather than dividing by a in the original ring. -/
def saturation {A : Type u} [CommRing A] (K : Ideal A) (a : A) : Ideal A :=
  Ideal.comap (algebraMap A (Localization.Away a)) (K.map (algebraMap A (Localization.Away a)))

/-- [source] Stacks, divisors.tex [locator] affine strict-transform description in the proof of lemma-strict-transform.
[relation] the strict-transform ideal on the actual blowup chart is the saturation of the total-transform ideal by its exceptional equation.
[status] statement; unproved [scope] all coordinate identifications and the saturating element are specified. -/
def chartSaturationStatement : Prop :=
  ∀ a : I, idealInAffineCoordinates (strictIdeal I J) (chartMorphism I a) =
    saturation (J.map (AffineBlowup.chartBaseMap I a)) (AffineBlowup.chartBaseMap I a a.val)

end Toric.FullBook.AffineStrictTransform
