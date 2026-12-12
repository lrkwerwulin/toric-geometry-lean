module

public import Toric.FullBook.BundleFramePoints

/-! # The full algebraic action and fiber-linearity definition of a toric vector bundle -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.ToricVectorBundles

open FanoMirrorStatements FanSchemeStatements

variable {n : ℕ} (fan : FiniteRationalFan n) (hX : HasColimit (chartDiagram ℂ fan))

/-- [source] CLS2011 [locator] the ORIGINAL base torus action in the definition after (7.3.1).
[relation] an actual joint algebraic action on the original fan scheme agrees with every independently constructed complex torus translation.
[status] structure definition [scope] existence of this joint enhancement is a separate target; no arbitrary base action is used. -/
structure BaseAction where
  joint : TorusSchemeActions.Data (n := n) (gluedStructureMap ℂ fan hX)
  translation_eq : ∀ t : Torus ℂ n,
    TorusSchemeActions.translation (gluedStructureMap ℂ fan hX) joint t = FanTorusAction.translation fan hX t

/-- [source] CLS2011 [locator] the torus of X_Sigma acts algebraically, paragraph after (7.3.1).
[relation] the actual chartwise fan translations extend to one joint regular algebraic torus action.
[status] statement; unproved [scope] the original scheme, its complex structure and all complex translations are fixed. -/
def baseActionExistenceStatement : Prop := Nonempty (BaseAction fan hX)

variable {I : Type} {r : ℕ}
  {D : TransitionMatrices.Data (gluedFanScheme ℂ fan hX) I r}
  (B : AlgebraicVectorBundles.Bundle (gluedFanScheme ℂ fan hX) D)

/-- [source] CLS2011 [locator] the unnumbered toric-vector-bundle definition after (7.3.1).
[relation] a joint regular torus action on the original bundle total space is fiber-linear and its original projection is equivariant.
[status] structure definition [scope] linearity is tested on ALL regular vectors on ALL test schemes in the actual original frames; the total space is not assumed toric. -/
structure Data (A : BaseAction fan hX) where
  joint : TorusSchemeActions.Data (n := n) (B.projection ≫ gluedStructureMap ℂ fan hX)
  equivariant : TorusSchemeActions.Equivariant (gluedStructureMap ℂ fan hX) B.projection A.joint joint
  linear : BundleFramePoints.LinearOnFibers B (gluedStructureMap ℂ fan hX) A.joint joint

/-- [source] CLS2011 [locator] the distinction between toric vector bundles and toric total spaces after (7.3.1).
[relation] the original bundle total space, over C, is isomorphic to an actual finite-fan toric scheme.
[status] definition [scope] the larger torus and its fan are conclusions of this predicate; no arbitrary toricness certificate or dimension-only surrogate is used. -/
def TotalIsToric : Prop :=
  ∃ (m : ℕ) (totalFan : FiniteRationalFan m)
    (hT : HasColimit (chartDiagram ℂ totalFan))
    (e : B.total ≅ gluedFanScheme ℂ totalFan hT),
      e.hom ≫ gluedStructureMap ℂ totalFan hT = B.projection ≫ gluedStructureMap ℂ fan hX

end Toric.FullBook.ToricVectorBundles
