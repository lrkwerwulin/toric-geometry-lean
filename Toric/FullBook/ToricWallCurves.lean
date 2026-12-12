module

public import Toric.FullBook.GlobalOrbitClosures
public import Toric.FullBook.ToricWalls

/-! # The actual complete orbit-closure curve of a wall -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements

namespace Toric.FullBook.ToricWallCurves

variable {n : ℕ} (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram ℂ fan))
variable (W : ToricWalls.Wall fan)

/-- [source] CLS2011 [locator] V(tau) is a smooth complete P^1 in the paragraphs preceding Proposition 6.3.8.
[relation] properties of the FIXED canonical reduced orbit-closure scheme of the ORIGINAL wall, including a complex-compatible isomorphism to actual polynomial-Proj P^1.
[status] proposition structure [scope] contains no replacement curve, closed embedding or numerical value. The ambient fan need not be complete or smooth. -/
structure Properties : Prop where
  integral : IsIntegral (GlobalOrbitClosures.scheme fan h W.face)
  proper : IsProper (GlobalOrbitClosures.inclusion fan h W.face ≫ gluedStructureMap ℂ fan h)
  dimension : topologicalKrullDim (GlobalOrbitClosures.scheme fan h W.face) = (1 : WithBot ℕ∞)
  smooth : Smooth (GlobalOrbitClosures.inclusion fan h W.face ≫ gluedStructureMap ℂ fan h)
  projectiveLine : ∃ e : GlobalOrbitClosures.scheme fan h W.face ≅ ProjectiveGeometry.projectiveSpace ℂ 1,
    e.hom ≫ ProjectiveGeometry.projectiveProjection ℂ 1 =
      GlobalOrbitClosures.inclusion fan h W.face ≫ gluedStructureMap ℂ fan h

/-- [source] CLS2011 [locator] the complete smooth orbit curve preceding Proposition 6.3.8.
[relation] the ORIGINAL reduced wall orbit closure has all specified curve and P^1 properties.
[status] statement; unproved [scope] all properties concern the already constructed original orbit closure, not a newly supplied curve satisfying the desired intersection formula. -/
def propertiesStatement : Prop := Properties fan h W

variable (G : ToricAmbientVarieties.Geometry fan h) (P : Properties fan h W)

/-- [source] CLS2011 [locator] C=V(tau) in Proposition 6.3.8.
[relation] the SAME canonical reduced wall orbit closure is packaged as an original complete curve of the original ambient fan scheme.
[status] construction conditional on explicit geometric properties [scope] its closed support, underlying scheme, inclusion and complex base are all fixed by the native fan/orbit constructions. -/
def curve : CompleteCurves.Curve (ToricAmbientVarieties.ambient fan h G) where
  support := GlobalOrbitClosures.support fan h W.face
  integral := P.integral
  proper := P.proper
  dimension := P.dimension

/-- [source] CLS2011 [locator] no normalization is needed for V(tau), preceding Proposition 6.3.8.
[relation] the ORIGINAL proper wall curve is already smooth over its actual complex structure.
[status] proved conditional on the explicit original-orbit properties [scope] does not replace the curve by an abstract smooth model. -/
theorem curve_smooth : ProperCurves.IsSmooth
    (CompleteCurves.properCurve (ToricAmbientVarieties.ambient fan h G) (curve fan h W G P)) :=
  P.smooth

/-- [source] CLS2011 [locator] V(tau) is isomorphic to P^1 before Proposition 6.3.8.
[relation] the original actual proper curve has an isomorphism to standard Proj P^1 OVER C.
[status] proved conditional on the precise original-orbit properties [scope] fixes the complex structure, not merely the abstract scheme isomorphism type. -/
theorem curve_projectiveLine :
    ∃ e : (CompleteCurves.properCurve (ToricAmbientVarieties.ambient fan h G)
        (curve fan h W G P)).scheme ≅ ProjectiveGeometry.projectiveSpace ℂ 1,
      e.hom ≫ ProjectiveGeometry.projectiveProjection ℂ 1 =
        (CompleteCurves.properCurve (ToricAmbientVarieties.ambient fan h G)
          (curve fan h W G P)).base := P.projectiveLine

end Toric.FullBook.ToricWallCurves
