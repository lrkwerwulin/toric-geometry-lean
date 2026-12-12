module

public import Toric.FullBook.TorusCharacterScaling
public import Toric.FullBook.FanGeometry

/-! # Canonical torus translations on the actual fan colimit -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.FanTorusAction

open FanoMirrorStatements ConeMorphismStatements FanSchemeStatements

variable {n : ℕ} (fan : FiniteRationalFan n)

/-- [source] CLS2011 [locator] gluing the torus action in section 3.1; fixed points in 7.2.9.
[relation] character scaling on all affine charts is a natural endomorphism of the actual chart diagram.
[status] construction [scope] naturality uses the exponent-preserving face maps. -/
def chartTranslation (t : Torus ℂ n) : chartDiagram ℂ fan ⟶ chartDiagram ℂ fan where
  app σ := TorusCharacterScaling.map (dualSemigroup σ.val) t
  naturality {σ τ} i :=
    (TorusCharacterScaling.map_natural (dualSemigroup τ.val) (faceInclusion (leOfHom i))
      (fun _ => rfl) t).symm

variable (hX : HasColimit (chartDiagram ℂ fan))

/-- [source] CLS2011 [locator] torus action on X_Sigma, section 3.1.
[relation] the actual colimit map induced by the compatible chart translations.
[status] construction [scope] gives scheme morphisms for every complex torus point; a joint product-scheme action is not claimed here. -/
def translation (t : Torus ℂ n) : gluedFanScheme ℂ fan hX ⟶ gluedFanScheme ℂ fan hX :=
  letI := hX
  colimMap (chartTranslation fan t)

/-- [source] CLS2011 [locator] compatibility of the torus action with each affine chart.
[relation] the global translation restricts to the prescribed character scaling.
[status] proved [scope] exact factorization through the actual colimit inclusion. -/
theorem chart_translation (t : Torus ℂ n) (σ : ConeIndex fan) :
    chartInclusion ℂ fan hX σ ≫ translation fan hX t =
      TorusCharacterScaling.map (dualSemigroup σ.val) t ≫ chartInclusion ℂ fan hX σ := by
  letI := hX
  simp [translation, chartInclusion, chartTranslation]

/-- [source] CLS2011 [locator] identity law of the torus action on X_Sigma.
[relation] translation by the identity is the identity scheme morphism.
[status] proved [scope] follows on all charts from the algebra identity law. -/
theorem translation_one : translation fan hX 1 = 𝟙 _ := by
  letI := hX
  apply colimit.hom_ext
  intro σ
  change chartInclusion ℂ fan hX σ ≫ translation fan hX 1 = chartInclusion ℂ fan hX σ ≫ 𝟙 _
  rw [chart_translation, TorusCharacterScaling.map_one, Category.id_comp, Category.comp_id]

/-- [source] CLS2011 [locator] multiplication law of the torus action on X_Sigma.
[relation] composition of translations agrees with multiplication of their torus parameters.
[status] proved [scope] checked on the actual chart inclusions, without an arbitrary action parameter. -/
theorem translation_mul (t u : Torus ℂ n) :
    translation fan hX t ≫ translation fan hX u = translation fan hX (t * u) := by
  letI := hX
  apply colimit.hom_ext
  intro σ
  change chartInclusion ℂ fan hX σ ≫ (translation fan hX t ≫ translation fan hX u) =
    chartInclusion ℂ fan hX σ ≫ translation fan hX (t * u)
  calc
    _ = (TorusCharacterScaling.map (dualSemigroup σ.val) t ≫ chartInclusion ℂ fan hX σ) ≫
        translation fan hX u := by rw [← Category.assoc, chart_translation]
    _ = TorusCharacterScaling.map (dualSemigroup σ.val) t ≫
        (TorusCharacterScaling.map (dualSemigroup σ.val) u ≫ chartInclusion ℂ fan hX σ) := by
          rw [Category.assoc, chart_translation]
    _ = TorusCharacterScaling.map (dualSemigroup σ.val) (t * u) ≫ chartInclusion ℂ fan hX σ := by
          rw [← Category.assoc, TorusCharacterScaling.map_comp]
    _ = _ := (chart_translation fan hX (t * u) σ).symm

/-- [source] CLS2011 [locator] invertibility of torus translations on X_Sigma.
[relation] the global translation is an actual scheme automorphism, with inverse parameter t inverse.
[status] construction [scope] both inverse identities use the proved global action laws. -/
def translationIso (t : Torus ℂ n) : gluedFanScheme ℂ fan hX ≅ gluedFanScheme ℂ fan hX where
  hom := translation fan hX t
  inv := translation fan hX t⁻¹
  hom_inv_id := by rw [translation_mul, mul_inv_cancel, translation_one]
  inv_hom_id := by rw [translation_mul, inv_mul_cancel, translation_one]

/-- [source] CLS2011 [locator] the torus action is over the complex base.
[relation] the constructed global translation commutes with the actual complex structure map.
[status] statement; unproved [scope] the same fixed structure morphism is used for all parameters. -/
def overBaseStatement : Prop := ∀ t : Torus ℂ n,
  translation fan hX t ≫ gluedStructureMap ℂ fan hX = gluedStructureMap ℂ fan hX

end Toric.FullBook.FanTorusAction
