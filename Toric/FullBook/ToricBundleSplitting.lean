module

public import Toric.FullBook.ToricVectorBundles
public import Toric.FullBook.GeometricBundleSums

/-! # The geometric and sheaf-level toric-total-space splitting assertion -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Toric.FullBook.ToricBundleSplitting

open FanoMirrorStatements FanSchemeStatements

variable {n : ℕ} (fan : FiniteRationalFan n) (hX : HasColimit (chartDiagram ℂ fan))
  {I : Type} {r : ℕ} {D : TransitionMatrices.Data (gluedFanScheme ℂ fan hX) I r}
  (B : AlgebraicVectorBundles.Bundle (gluedFanScheme ℂ fan hX) D)
  (S : AlgebraicVectorBundles.SectionSheaf (gluedFanScheme ℂ fan hX) D B)

/-- [source] CLS2011 [locator] the direct-sum conclusion attributed to Oda after (7.3.1).
[relation] the original bundle is isomorphic over X to the actual geometric sum of r original line bundles, with the SAME linear isomorphism on its sheaf of sections.
[status] structure definition [scope] all component sections on every open must agree with the actual geometric component morphisms. -/
structure Splitting where
  lines : Fin r → GeometricBundleSums.LineData (gluedFanScheme ℂ fan hX)
  totalIso : Over.mk B.projection ≅ GeometricBundleSums.sumOver (gluedFanScheme ℂ fan hX) lines
  sheafIso : S.moduleSheaf ≅ FiniteSheafSums.directSum (gluedFanScheme ℂ fan hX)
    (fun i => (lines i).sections.moduleSheaf)
  compatible : ∀ (U : (gluedFanScheme ℂ fan hX).Opens) (s : Γ(S.moduleSheaf, U)) (i : Fin r),
    (S.toSections.hom.app (op U) s).left ≫ totalIso.hom.left ≫
        GeometricBundleSums.component (gluedFanScheme ℂ fan hX) lines i =
      ((lines i).sections.toSections.hom.app (op U)
        ((sheafIso.hom ≫ FiniteSheafSums.projection (gluedFanScheme ℂ fan hX)
          (fun j => (lines j).sections.moduleSheaf) i).app U s)).left

/-- [source] CLS2011 [locator] unnumbered toric-total-space decomposition assertion after (7.3.1), printed p.337.
[relation] a toric vector bundle whose ORIGINAL total space is toric is a geometric direct sum of line bundles, with matching linear sheaf decomposition.
[status] statement; unproved [scope] the total-space toric fan and complex-compatible isomorphism are the literal toricness premise; summands and both compatible isomorphisms are conclusions. -/
def decompositionStatement (A : ToricVectorBundles.BaseAction fan hX)
    (_V : ToricVectorBundles.Data fan hX B A) : Prop :=
  ToricVectorBundles.TotalIsToric fan hX B → Nonempty (Splitting fan hX B S)

/-- [source] CLS2011 [locator] the sheaf consequence of the decomposition assertion after (7.3.1).
[relation] an actual geometric splitting gives a decomposition of the original section sheaf into r invertible sheaves.
[status] proved conditional on the specified splitting [scope] does not prove the splitting existence assertion. -/
theorem sheafDecomposition (H : Splitting fan hX B S) :
    ∃ F : Fin r → (gluedFanScheme ℂ fan hX).Modules,
      (∀ i, SheafFoundations.Invertible (gluedFanScheme ℂ fan hX) (F i)) ∧
      Nonempty (S.moduleSheaf ≅ FiniteSheafSums.directSum (gluedFanScheme ℂ fan hX) F) :=
  ⟨fun i => (H.lines i).sections.moduleSheaf, fun i => (H.lines i).invertible, ⟨H.sheafIso⟩⟩

end Toric.FullBook.ToricBundleSplitting
