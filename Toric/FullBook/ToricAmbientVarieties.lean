module

public import Toric.FullBook.CompleteCurves
public import Toric.FullBook.FanGeometry
public import Toric.ToricCartierStatements
public import Toric.FullBook.ToricVectorBundles

/-! # The original glued fan scheme as a normal complex ambient variety -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ToricBoundaryStatements

namespace Toric.FullBook.ToricAmbientVarieties

variable {n : ℕ} (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram ℂ fan))

/-- [source] CLS2011 [locator] Theorem 3.1.5 and the original torus of X_Sigma used in section 6.3.
[relation] geometric properties of the FIXED original fan colimit and its FIXED chart and torus maps.
[status] proposition structure [scope] contains no replacement variety or arbitrary open torus; all these properties are conclusions in existenceStatement. Fan completeness and smoothness are not required. -/
structure Geometry : Prop where
  finiteType : fanFiniteTypeStatement ℂ fan h
  separated : fanSeparatedStatement ℂ fan h
  integralNormal : fanIntegralNormalStatement ℂ fan h
  charts : chartOpenImmersionStatement ℂ fan h
  cover : chartCoverStatement ℂ fan h
  torusOpen : IsOpenImmersion (fanTorusInclusion ℂ fan h)
  torusDense : DenseRange (fanTorusInclusion ℂ fan h)
  jointAction : Nonempty (ToricVectorBundles.BaseAction fan h)
  dimension : topologicalKrullDim (gluedFanScheme ℂ fan h) = (n : WithBot ℕ∞)

/-- [source] CLS2011 [locator] Theorem 3.1.5 and the toric-variety definition preceding section 3.2.
[relation] the ORIGINAL finite rational fan has its actual chart colimit with all specified geometric properties.
[status] statement; unproved [scope] colimit existence and all geometric properties are conclusions, not data attached to a newly invented variety. -/
def existenceStatement : Prop := ∃ h : HasColimit (chartDiagram ℂ fan), Geometry fan h

variable (G : Geometry fan h)

/-- [source] CLS2011 [locator] Definition 3.0.10, Theorem 3.1.5 and the normal ambient X_Sigma in Definition 6.3.6.
[relation] the SAME original fan colimit is packaged as the normal ambient variety for actual intersection numbers.
[status] construction conditional on the explicit geometric properties [scope] the scheme, base and chart maps are not replaced, and ambient properness is not assumed. -/
def ambient : CompleteCurves.Ambient where
  scheme := gluedFanScheme ℂ fan h
  base := gluedStructureMap ℂ fan h
  integral := G.integralNormal.1
  normal := by
    intro x
    let := G.integralNormal.1
    exact ⟨inferInstance, G.integralNormal.2 x⟩
  locallyFiniteType := G.finiteType.1
  quasiCompact := G.finiteType.2
  separated := G.separated

end Toric.FullBook.ToricAmbientVarieties
