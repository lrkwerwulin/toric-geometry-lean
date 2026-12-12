module

public import Toric.FullBook.ProjectiveQuotientMaps

/-! # The linear-system morphism obtained by projectivizing evaluation -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry

namespace Toric.FullBook.EvaluationProjectivization

variable (X : Scheme) (b : X ⟶ Spec (CommRingCat.of ℂ)) (L : X.Modules)
  (W : Submodule ℂ (LineBundleSections.GlobalSections X b L)) (n : ℕ)

/-- [source] CLS2011 [locator] equation (7.0.4) and the following evaluation construction.
[relation] the actual evaluation epimorphism, both original sheaf projectivizations and their universal quotients, together with the product comparison over X.
[status] structure definition [scope] existence and agreement with basis coordinates are separate targets; the source sheaf is the actual scalar extension of W. -/
structure Realization where
  source : SheafProjectivization.Data X b (LineBundleSections.linearSystemSheaf X b L W) n
  target : SheafProjectivization.Data X b L 0
  sourceUniversal : ProjectiveUniversalQuotients.Data source
  targetUniversal : ProjectiveUniversalQuotients.Data target
  evaluation_epi : Epi (LineBundleSections.evaluation X b L W)
  lineProjection_iso : IsIso target.projectiveBundle.projection
  productIso : source.projectiveBundle.total ≅ RelativeProjectiveSpace.space X b n
  product_over : productIso.hom ≫ RelativeProjectiveSpace.projection X b n =
    source.projectiveBundle.projection

/-- [source] CLS2011 [locator] the injection X to X times P(W-dual) after (7.0.4).
[relation] the graph-like morphism is constructed from the inverse line projection and the canonical map induced by actual evaluation.
[status] construction conditional on the specified realization [scope] the sheaf homomorphism is the previously constructed evaluation, not a freely chosen epimorphism. -/
def toProduct (A : Realization X b L W n) : X ⟶ RelativeProjectiveSpace.space X b n := by
  letI := A.evaluation_epi
  letI := A.lineProjection_iso
  exact inv A.target.projectiveBundle.projection ≫
    ProjectiveQuotientMaps.induced (LineBundleSections.evaluation X b L W)
      A.sourceUniversal A.targetUniversal ≫ A.productIso.hom

/-- [source] CLS2011 [locator] the first projection of the injection after (7.0.4).
[relation] the constructed product morphism is a section of the actual first projection to X.
[status] proved [scope] uses the original projectivization base triangle and the given product comparison. -/
theorem toProduct_projection (A : Realization X b L W n) :
    toProduct X b L W n A ≫ RelativeProjectiveSpace.projection X b n = 𝟙 X := by
  let := A.evaluation_epi
  let := A.lineProjection_iso
  simp only [toProduct, Category.assoc, A.product_over,
    ProjectiveQuotientMaps.induced_over, IsIso.inv_hom_id]

/-- [source] CLS2011 [locator] the second projection giving phi_(L,W) after (7.0.4).
[relation] projection to the projective factor of the actual evaluation-induced product morphism.
[status] construction [scope] a chosen basis identifies the target with standard P^n; coordinate compatibility is stated below. -/
def morphism (A : Realization X b L W n) : X ⟶ ProjectiveGeometry.projectiveSpace ℂ n :=
  toProduct X b L W n A ≫ RelativeProjectiveSpace.toProjective X b n

/-- [source] CLS2011 [locator] the complex morphism obtained after equation (7.0.4).
[relation] the constructed second projection respects the original complex structure.
[status] proved [scope] both projection maps are the actual scheme fiber-product projections. -/
theorem morphism_over (A : Realization X b L W n) :
    morphism X b L W n A ≫ ProjectiveGeometry.projectiveProjection ℂ n = b := by
  rw [morphism, Category.assoc, ← RelativeProjectiveSpace.square,
    ← Category.assoc, toProduct_projection, Category.id_comp]

/-- [source] CLS2011 [locator] equation (7.0.4), the following paragraph, and Exercise 7.0.6.
[relation] the evaluation-projectivization construction exists and its second projection has exactly all original basis-section local coefficient maps.
[status] statement; unproved [scope] includes the actual product embedding and all local formulas; a basis is explicit and arbitrary-W basis-free projective space remains separate. -/
def fullStatement (e : Module.Basis (Fin (n + 1)) ℂ W) : Prop :=
  SheafFoundations.Invertible X L → LineBundleSections.NoBasepoints X b L W →
    ∃ (A : Realization X b L W n)
      (D : LinearSystemMaps.LocalData X L (LinearSystemMaps.basisSections X b L W e)),
      IsClosedImmersion (toProduct X b L W n A) ∧
      ∀ i : Fin (n + 1), (D.opens i).ι ≫ morphism X b L W n A =
        LinearSystemMaps.localMap X b L (LinearSystemMaps.basisSections X b L W e) D i

end Toric.FullBook.EvaluationProjectivization
