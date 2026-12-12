module

public import Toric.FullBook.RelativeProjective
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! # Actual trivial projective bundles over a complex scheme -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.RelativeProjectiveSpace

variable (X : Scheme) (b : X ⟶ Spec (CommRingCat.of ℂ)) (n : ℕ)

/-- [source] CLS2011 [locator] trivial projective bundles in Example 7.0.7.
[relation] the actual scheme product X times P^n over the complex field.
[status] construction [scope] uses the specified complex structure map of X. -/
def space : Scheme := pullback b (ProjectiveGeometry.projectiveProjection ℂ n)

/-- [source] CLS2011 [locator] the projection of the trivial projective bundle.
[relation] the actual first projection of the scheme fiber product.
[status] construction [scope] its target is the original base X. -/
def projection : space X b n ⟶ X := pullback.fst _ _

/-- [source] CLS2011 [locator] the projective fiber coordinate in Example 7.0.7.
[relation] the actual second projection to the fixed complex projective space.
[status] construction [scope] later local coordinate formulas use this specified arrow. -/
def toProjective : space X b n ⟶ ProjectiveGeometry.projectiveSpace ℂ n := pullback.snd _ _

/-- [source] CLS2011 [locator] the product over the complex field in section 7.0.
[relation] both projection composites have the same complex structure morphism.
[status] proved [scope] the defining scheme-pullback equation. -/
theorem square : projection X b n ≫ b =
    toProjective X b n ≫ ProjectiveGeometry.projectiveProjection ℂ n := pullback.condition

/-- [source] CLS2011 [locator] local trivial projective bundles in section 7.0.
[relation] base change along a specified morphism is the actual induced map of scheme products.
[status] construction [scope] the projective coordinate remains fixed. -/
def map {Y : Scheme} (f : Y ⟶ X) : space Y (f ≫ b) n ⟶ space X b n :=
  pullback.lift (projection Y (f ≫ b) n ≫ f) (toProjective Y (f ≫ b) n)
    (by simpa only [Category.assoc] using square Y (f ≫ b) n)

/-- [source] CLS2011 [locator] the base projection under projective-bundle base change.
[relation] the induced product map covers the original base morphism.
[status] proved [scope] equality of actual scheme maps. -/
theorem map_projection {Y : Scheme} (f : Y ⟶ X) :
    map X b n f ≫ projection X b n = projection Y (f ≫ b) n ≫ f := by
  exact pullback.lift_fst _ _ _

/-- [source] CLS2011 [locator] the projective coordinate under base change.
[relation] the induced product map fixes the projective factor.
[status] proved [scope] equality of actual scheme maps. -/
theorem map_toProjective {Y : Scheme} (f : Y ⟶ X) :
    map X b n f ≫ toProjective X b n = toProjective Y (f ≫ b) n := by
  exact pullback.lift_snd _ _ _

/-- [source] CLS2011 [locator] projectivity of a trivial projective bundle, Example 7.0.7.
[relation] the actual product projection is projective in the book's relative definition.
[status] statement; unproved [scope] retains the original structure map, not only properness. -/
def projectivityStatement : Prop := RelativeProjective.IsProjective (projection X b n) b

/-- [source] CLS2011 [locator] the projective fibers of the trivial bundle in Example 7.0.7.
[relation] every actual scheme fiber is projective n-space over the point's residue field.
[status] statement; unproved [scope] the comparison preserves the residue-field structure morphism. -/
def fiberStatement : Prop := ∀ x : X,
  ∃ e : (projection X b n).fiber x ≅ ProjectiveGeometry.projectiveSpace (X.residueField x) n,
    e.hom ≫ ProjectiveGeometry.projectiveProjection (X.residueField x) n =
      (projection X b n).fiberToSpecResidueField x

/-- [source] CLS2011 [locator] Example 7.0.10.
[relation] polynomial Proj over an affine base is the actual product with complex projective space.
[status] statement; unproved [scope] a comparison over Spec Gamma(X); the coordinate refinement is kept separate. -/
def affineComparisonStatement : Prop := IsAffine X →
  ∃ e : space X b n ≅ ProjectiveGeometry.projectiveSpace Γ(X, ⊤) n,
    e.hom ≫ ProjectiveGeometry.projectiveProjection Γ(X, ⊤) n = projection X b n ≫ X.toSpecΓ

/-- [source] CLS2011 [locator] the rank-one case of Lemma 7.0.8(a), for the trivial bundle.
[relation] the actual trivial projective zero-space projection is an isomorphism.
[status] statement; unproved [scope] this is not the yet-unconstructed general projective line-bundle case. -/
def zeroStatement : Prop := IsIso (projection X b 0)

end Toric.FullBook.RelativeProjectiveSpace
