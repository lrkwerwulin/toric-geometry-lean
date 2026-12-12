module

public import Toric.FullBook.ProjectivePointBlowupFans
public import Toric.FullBook.GlobalOrbitClosures
public import Toric.FullBook.AffineBlowup
public import Toric.FullBook.ProjectiveCoordinateMap

/-! # The ACTUAL blowdown, center ideal and local Rees models for Exercise 6.4.6 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements
open scoped Classical

namespace Toric.FullBook.ProjectivePointBlowupGeometry

variable (s : ℕ) (κ : Fin (ProjectivePointBlowupFans.dimension s + 1))

/-- [source] CLS2011 [locator] the selected coordinate fixed point in Exercise6.4.6.
[relation] actual homogeneous coordinates X_kappa=1,X_i=0 otherwise, as sections of Spec(C).
[status] construction [scope] the coefficient map is the canonical Gamma-Spec map, not an arbitrary projective point or field automorphism. -/
def pointCoordinates : MvPolynomial (Fin (ProjectivePointBlowupFans.dimension s + 1)) ℂ →+*
    Γ(Spec (CommRingCat.of ℂ), ⊤) :=
  MvPolynomial.eval₂Hom (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
    (fun i => if i = κ then 1 else 0)

/-- [source] CLS2011 [locator] the selected coordinate point in Exercise6.4.6.
[relation] its EXACT original coordinate nonvanishing opens cover the actual source Spec(C).
[status] proved [scope] the kappa coordinate is literally one, so the projective morphism is actually constructed. -/
theorem pointCoordinates_cover : ProjectiveCoordinateMap.Covers (pointCoordinates s κ) := by
  change (⨆ i, ProjectiveCoordinateMap.coordinateOpen (pointCoordinates s κ) i) = ⊤
  have hκ : ProjectiveCoordinateMap.coordinateOpen (pointCoordinates s κ) κ = ⊤ := by
    simp [ProjectiveCoordinateMap.coordinateOpen, pointCoordinates]
  apply top_unique
  rw [← hκ]
  exact le_iSup (ProjectiveCoordinateMap.coordinateOpen (pointCoordinates s κ)) κ

/-- [source] CLS2011 [locator] an ORIGINAL torus coordinate fixed point of projective space in Exercise6.4.6.
[relation] the actual scheme morphism Spec(C) to polynomial Proj defined by the ORIGINAL coordinate vector delta_kappa.
[status] proved construction [scope] all original coordinate choices kappa are included. -/
def point : Spec (CommRingCat.of ℂ) ⟶ ProjectiveGeometry.projectiveSpace ℂ (ProjectivePointBlowupFans.dimension s) :=
  ProjectiveCoordinateMap.morphism (pointCoordinates s κ) (pointCoordinates_cover s κ)

/-- [source] CLS2011 [locator] original fan-to-scheme geometry needed for Exercise6.4.6.
[relation] actual original fan colimits and their fixed identity-lattice affine chart descent, with original normal complex geometry.
[status] structure definition [scope] no desired blowup universal property, Picard rank, intersection, nef cone or Mori cone is a field. -/
structure Data where
  fans : ProjectivePointBlowupFans.Data s κ
  baseColimit : HasColimit (chartDiagram ℂ fans.baseFan)
  colimit : HasColimit (chartDiagram ℂ fans.fan)
  choice : FanMorphisms.Choice fans.fan fans.baseFan
    (AddMonoidHom.id (Lattice (ProjectivePointBlowupFans.dimension s)))
  compatible : FanMorphisms.ChartsCompatible fans.fan fans.baseFan
    (AddMonoidHom.id (Lattice (ProjectivePointBlowupFans.dimension s))) choice baseColimit
  baseGeometry : ToricAmbientVarieties.Geometry fans.baseFan baseColimit
  geometry : ToricAmbientVarieties.Geometry fans.fan colimit

variable (B : Data s κ)

/-- [source] CLS2011; Mathlib401d [locator] original affine fan charts in the local blowup comparison for Exercise6.4.6.
[relation] EVERY original fan-diagram chart is its ACTUAL affine spectrum.
[status] proved [scope] exposes the native Spec instance through the fixed original diagram, without an extra affine-model certificate. -/
local instance chartAffine (C : ConeIndex B.fans.baseFan) :
    IsAffine ((chartDiagram ℂ B.fans.baseFan).obj C) := by
  change IsAffine (Spec _)
  infer_instance

/-- [source] CLS2011 [locator] original base projective variety in Exercise6.4.6.
[relation] the ACTUAL original projective-fan colimit; comparison to polynomial Proj is constrained below.
[status] construction [scope] an unspecified abstract projective variety is not supplied. -/
abbrev base : Scheme := gluedFanScheme ℂ B.fans.baseFan B.baseColimit

/-- [source] CLS2011 [locator] original fixed-point blowup model for Exercise6.4.6.
[relation] the ACTUAL original star-subdivided fan colimit.
[status] construction [scope] blowup identification requires the actual center, local Rees comparisons and universal property below; it is not true by this name. -/
abbrev space : Scheme := gluedFanScheme ℂ B.fans.fan B.colimit

/-- [source] CLS2011 [locator] blowdown morphism used in Exercise6.4.6.
[relation] the ACTUAL native identity-lattice chart descent from the ORIGINAL star subdivision to the ORIGINAL projective fan.
[status] construction [scope] no arbitrary morphism bearing the blowdown name is a field. -/
def projection : space s κ B ⟶ base s κ B :=
  FanMorphisms.morphism B.fans.fan B.fans.baseFan
    (AddMonoidHom.id (Lattice (ProjectivePointBlowupFans.dimension s))) B.choice B.baseColimit
    B.compatible B.colimit

/-- [source] CLS2011; Stacks divisors [locator] the original fixed-point center in Exercise6.4.6; reduced closed center.
[relation] the ACTUAL vanishing ideal of the original mapped center-cone monomial prime closure.
[status] construction [scope] polynomial coordinate-point comparison and closedness are conclusions, not a selected center chosen by desired Picard behavior. -/
def centerIdeal : (base s κ B).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (GlobalOrbitClosures.support B.fans.baseFan B.baseColimit (ProjectivePointBlowupFans.centerCone s κ B.fans))

/-- [source] CLS2011; Stacks divisors [locator] the exceptional inverse-image center in Exercise6.4.6.
[relation] ACTUAL ideal pullback of the SAME original center under the CONSTRUCTED blowdown.
[status] construction [scope] nilpotent scheme structure and the entire original ideal are retained. -/
def exceptionalIdeal : (space s κ B).IdealSheafData := (centerIdeal s κ B).comap (projection s κ B)

/-- [source] CLS2011 [locator] identify the ORIGINAL projective base and selected coordinate center in Exercise6.4.6.
[relation] an actual base isomorphism to polynomial Proj preserves the ORIGINAL complex structure and identifies the ACTUAL center subscheme with the EXACT original coordinate point delta_kappa.
[status] statement; unproved [scope] no unrelated abstract isomorphism can move the center to an unspecified point. -/
def projectiveCenterStatement : Prop :=
  ∃ e : base s κ B ≅ ProjectiveGeometry.projectiveSpace ℂ (ProjectivePointBlowupFans.dimension s),
    e.hom ≫ ProjectiveGeometry.projectiveProjection ℂ (ProjectivePointBlowupFans.dimension s) =
      gluedStructureMap ℂ B.fans.baseFan B.baseColimit ∧
    ∃ q : (centerIdeal s κ B).subscheme ≅ Spec (CommRingCat.of ℂ),
      q.hom ≫ point s κ = (centerIdeal s κ B).subschemeι ≫ e.hom

/-- [source] Stacks divisors [locator] definition-blow-up and lemma-universal-property-blowing-up, needed for Exercise6.4.6.
[relation] the ACTUAL pulled-back original center ideal is effective Cartier and EVERY actual morphism with effective-Cartier pulled-back center factors UNIQUELY through the CONSTRUCTED original blowdown.
[status] statement; unproved [scope] all testing schemes and actual scheme morphisms are covered; no free blowup predicate or quotient of point maps is used. -/
def universalPropertyStatement : Prop :=
  EffectiveCartierIdeals.IsEffectiveCartierIdeal (exceptionalIdeal s κ B) ∧
  ∀ (Y : Scheme) (f : Y ⟶ base s κ B),
    EffectiveCartierIdeals.IsEffectiveCartierIdeal ((centerIdeal s κ B).comap f) →
      ∃! g : Y ⟶ space s κ B, g ≫ projection s κ B = f

/-- [source] Stacks divisors [locator] affine local Rees construction of the original blowup in Exercise6.4.6.
[relation] the actual original center ideal on the ACTUAL affine fan chart, in its intrinsic global-section coordinate ring.
[status] construction [scope] no unrelated polynomial ideal or reduced point-set substitute is selected. -/
def chartIdeal (C : ConeIndex B.fans.baseFan) : Ideal Γ((chartDiagram ℂ B.fans.baseFan).obj C, ⊤) :=
  ((centerIdeal s κ B).comap (chartInclusion ℂ B.fans.baseFan B.baseColimit C)).ideal
    ⟨⊤, isAffineOpen_top _⟩

/-- [source] Stacks divisors [locator] lemma-blowing-up-affine, needed for the actual global blowup in Exercise6.4.6.
[relation] on EVERY ORIGINAL affine fan chart, the ACTUAL base change of the CONSTRUCTED blowdown is the ACTUAL Proj of powers of the SAME original local center ideal, with projection preserved.
[status] statement; unproved [scope] this fixes full local Rees scheme structures and original base-ring maps, not only an abstract split-bundle or point-set identification. -/
def localReesStatement : Prop := ∀ C : ConeIndex B.fans.baseFan,
  ∃ e : pullback (projection s κ B) (chartInclusion ℂ B.fans.baseFan B.baseColimit C) ≅
      AffineBlowup.scheme (chartIdeal s κ B C),
    e.hom ≫ AffineBlowup.projection (chartIdeal s κ B C) ≫
      ((chartDiagram ℂ B.fans.baseFan).obj C).isoSpec.inv =
        pullback.snd (projection s κ B) (chartInclusion ℂ B.fans.baseFan B.baseColimit C)

/-- [source] CLS2011; Stacks divisors [locator] original projective-space fixed-point blowup of Exercise6.4.6.
[relation] the ACTUAL original fan blowdown preserves C, identifies its original coordinate center, has the full center-ideal universal property and ALL original local Rees models, is proper and is an isomorphism away from the SAME actual center.
[status] statement; unproved [scope] actual scheme/map/center/exceptional objects are constructed BEFORE these geometric properties. Picard/nef/Mori computations are still separately required. -/
def fullStatement : Prop := projectiveCenterStatement s κ B ∧ universalPropertyStatement s κ B ∧
  localReesStatement s κ B ∧ IsProper (projection s κ B) ∧
  IsIso (morphismRestrict (projection s κ B) (centerIdeal s κ B).support.compl) ∧
  projection s κ B ≫ gluedStructureMap ℂ B.fans.baseFan B.baseColimit =
    gluedStructureMap ℂ B.fans.fan B.colimit

/-- [source] CLS2011 [locator] original geometric fixed-point blowup setup of Exercise6.4.6, for EVERY coordinate fixed point and dimension n>=2.
[relation] exact original fan/geometry/chart descent and all actual coordinate-center/local-Rees/universal-property identifications exist as conclusions.
[status] statement; unproved [scope] only original dimension parameter and fixed-point label are inputs; no desired geometry or numerical cone certificate is supplied. This does not yet state the remaining Picard/nef/Mori answers. -/
def existenceStatement : Prop := ∃ B : Data s κ,
  IsSmooth B.fans.baseFan ∧ IsComplete B.fans.baseFan ∧ IsSmooth B.fans.fan ∧ IsComplete B.fans.fan ∧
    ProjectivePointBlowupFans.primitiveClassificationStatement s κ B.fans ∧ fullStatement s κ B

end Toric.FullBook.ProjectivePointBlowupGeometry
