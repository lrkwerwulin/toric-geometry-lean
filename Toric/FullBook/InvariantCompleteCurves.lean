module

public import Toric.FullBook.ToricWallCurves
public import Toric.FullBook.FanTorusAction
public import Toric.FullBook.NefDivisors

/-! # Actual torus-invariant complete curves and exhaustive wall tests -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.CartierDivisorStatements

namespace Toric.FullBook.InvariantCompleteCurves

variable {n : ℕ} (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram ℂ fan))
variable (G : ToricAmbientVarieties.Geometry fan h)
variable [IsIntegral (gluedFanScheme ℂ fan h)]

/-- [source] CLS2011 [locator] torus-invariant irreducible complete curves in section 6.3.
[relation] the ORIGINAL canonical reduced complete closed curve support is preserved by EVERY actual fan translation by a complex torus point.
[status] definition [scope] uses the original constructed scheme maps, not an arbitrary action or a definition that merely declares a curve to be a wall label. This is the source complex-point action convention. -/
def IsInvariant (C : CompleteCurves.Curve (ToricAmbientVarieties.ambient fan h G)) : Prop :=
  ∀ t : Torus ℂ n,
    FanTorusAction.translation fan h t ''
      (C.support : Set (ToricAmbientVarieties.ambient fan h G).scheme) =
        (C.support : Set (ToricAmbientVarieties.ambient fan h G).scheme)

/-- [source] CLS2011 [locator] invariant orbit closures, Theorem 3.2.6(d) and Proposition 3.2.7.
[relation] EVERY original complex-torus translation preserves the already specified canonical reduced orbit-closure support.
[status] statement; unproved [scope] concerns the actual global fan translations and actual mapped monomial-kernel prime closure, not a renamed abstract invariant subvariety. -/
def orbitInvariantStatement : Prop := ∀ (τ : ConeIndex fan) (t : Torus ℂ n),
  FanTorusAction.translation fan h t ''
    (GlobalOrbitClosures.support fan h τ : Set (gluedFanScheme ℂ fan h)) =
      GlobalOrbitClosures.support fan h τ

/-- [source] CLS2011 [locator] the classification of complete invariant curves by walls preceding Proposition 6.3.8.
[relation] an ORIGINAL actual complete reduced closed curve is invariant under the ORIGINAL torus action exactly when it is the canonical orbit closure of an ORIGINAL wall between two full-dimensional cones.
[status] statement; unproved [scope] equality is in the actual complete-curve type, including its canonical support. No completeness or smoothness of the whole fan is imposed. -/
def classificationStatement : Prop :=
  ∀ C : CompleteCurves.Curve (ToricAmbientVarieties.ambient fan h G),
    IsInvariant fan h G C ↔ ∃ W : ToricWalls.Wall fan,
      ∃ P : ToricWallCurves.Properties fan h W, C = ToricWallCurves.curve fan h W G P

variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G))

/-- [source] CLS2011 [locator] Theorem 6.3.12(c).
[relation] the ORIGINAL Cartier divisor has nonnegative actual normalization-pullback intersection against every actual invariant complete curve.
[status] definition [scope] invariance is independently tested by the original scheme translations, not built in by replacing curves with an arbitrary wall-index family. -/
def Nonnegative (D : CartierDivisor (gluedFanScheme ℂ fan h)) : Prop :=
  ∀ C : CompleteCurves.Curve (ToricAmbientVarieties.ambient fan h G),
    IsInvariant fan h G C →
      0 ≤ NumericalEquivalence.divisorEvaluation (ToricAmbientVarieties.ambient fan h G) K D C

/-- [source] CLS2011 [locator] Theorem 6.3.13.
[relation] the ORIGINAL divisor has strictly positive actual geometric intersection against EVERY actual invariant irreducible complete curve.
[status] definition [scope] keeps strict positivity and the source independent invariant-curve domain, not only a supplied finite collection. -/
def Positive (D : CartierDivisor (gluedFanScheme ℂ fan h)) : Prop :=
  ∀ C : CompleteCurves.Curve (ToricAmbientVarieties.ambient fan h G),
    IsInvariant fan h G C →
      0 < NumericalEquivalence.divisorEvaluation (ToricAmbientVarieties.ambient fan h G) K D C

/-- [source] CLS2011 [locator] Theorem 6.3.12(c) and its wall-based proof using Proposition 6.3.8.
[relation] the independently defined invariant-curve nonnegativity test is EXACTLY the test on every original canonical wall curve.
[status] proved conditional on the precise orbit/wall classification [scope] shows why wall tests are exhaustive; no arbitrary numerical pairing or unproved classification is silently assumed. -/
theorem nonnegative_iff_walls (hc : classificationStatement fan h G)
    (D : CartierDivisor (gluedFanScheme ℂ fan h)) : Nonnegative fan h G K D ↔
    ∀ (W : ToricWalls.Wall fan) (P : ToricWallCurves.Properties fan h W),
      0 ≤ NumericalEquivalence.divisorEvaluation (ToricAmbientVarieties.ambient fan h G)
        K D (ToricWallCurves.curve fan h W G P) := by
  constructor
  · intro hd W P
    exact hd _ ((hc _).2 ⟨W, P, rfl⟩)
  · intro hd C hi
    obtain ⟨W, P, rfl⟩ := (hc C).1 hi
    exact hd W P

end Toric.FullBook.InvariantCompleteCurves
