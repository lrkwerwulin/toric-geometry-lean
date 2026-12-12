module

public import Toric.FullBook.TautologicalCharacters
public import Toric.FullBook.TautologicalIncidence

/-! # The coordinate-preserving O(-1) realization of the explicit fan -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ConeMorphismStatements

namespace Toric.FullBook.TautologicalGeometry

variable (n : ℕ) (A : TautologicalFan.Data n)

/-- [source] CLS2011 [locator] Example 7.3.2, the chart above x_j nonzero.
[relation] the original displayed maximal cone with its actual fan membership.
[status] construction [scope] includes the rank-zero base case. -/
def chartIndex (j : Fin (n + 1)) : ConeIndex A.fan :=
  ⟨TautologicalFan.maximalCone n j, (A.cones_iff _).mpr ⟨j, .refl _⟩⟩

/-- [source] CLS2011 [locator] y_j on the jth original affine chart of V.
[relation] the restriction of the prescribed global recession character as an actual chart function.
[status] construction [scope] uses the canonical Gamma-Spec map and the original exponent. -/
def fiberSection (j : Fin (n + 1)) :
    Γ(coneScheme ℂ (A.fan.rational _ (chartIndex n A j).property), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ
    (dualSemigroup (chartIndex n A j).val)))).inv.hom
      (chi (FanGlobalFunctions.inclusion A.fan (chartIndex n A j)
        (TautologicalCharacters.exponent n A j)))

/-- [source] CLS2011 [locator] x_i/x_j on the jth chart in Example 7.3.2.
[relation] the exact integral exponent (v_i-v_j,0), where the v_i are the base simplex vertices.
[status] construction [scope] vertices here already have last coordinate zero. -/
def ratioExponent (j i : Fin (n + 1)) : Lattice (n + 1) :=
  TautologicalPolyhedron.vertex n i - TautologicalPolyhedron.vertex n j

/-- [source] CLS2011 [locator] the projective chart coordinates in Example 7.3.2.
[relation] the specified ratios are regular on their original maximal cone charts.
[status] statement; unproved [scope] all i and j are quantified, including i=0 or j=0. -/
def RatiosRegular : Prop := ∀ j i, ratioExponent n j i ∈ dualSemigroup (TautologicalFan.maximalCone n j)

/-- [source] CLS2011 [locator] the ratio character x_i/x_j on the toric chart.
[relation] the actual regular monomial with the original ratio exponent.
[status] construction [scope] its dual membership is the explicit RatiosRegular premise. -/
def ratioSection (hr : RatiosRegular n) (j i : Fin (n + 1)) :
    Γ(coneScheme ℂ (A.fan.rational _ (chartIndex n A j).property), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ
    (dualSemigroup (chartIndex n A j).val)))).inv.hom
      (chi ⟨ratioExponent n j i, hr j i⟩)

/-- [source] CLS2011 [locator] the actual projective coordinate x_i/x_j.
[relation] the regular ratio transported to the top of its open subscheme.
[status] construction [scope] no homogeneous coordinate is mistaken for a global regular function. -/
def projectiveRatio (j i : Fin (n + 1)) : Γ((ProjectiveLineBundleData.chart n j).toScheme, ⊤) :=
  (ProjectiveLineBundleData.chart n j).ι.appLE (ProjectiveLineBundleData.chart n j) ⊤ (by simp)
    (ProjectiveLineBundleData.ratioOn n (ProjectiveLineBundleData.chart n j) i j le_rfl)

variable (h : HasColimit (chartDiagram ℂ A.fan)) (hr : RatiosRegular n)

/-- [source] CLS2011 [locator] V is the tautological bundle O(-1), Example 7.3.2.
[relation] an isomorphism from the original fan scheme to the actual prescribed-transition line bundle, fixing every local base ratio and fiber character.
[status] structure definition [scope] the complex structure and every original affine chart are retained; existence is separately stated. -/
structure Realization where
  tautological : ProjectiveLineBundles.Realization n (-1)
  totalIso : gluedFanScheme ℂ A.fan h ≅ tautological.bundle.total
  over_complex : totalIso.hom ≫ tautological.bundle.projection ≫
    ProjectiveGeometry.projectiveProjection ℂ n = gluedStructureMap ℂ A.fan h
  local_coordinates : ∀ j : Fin (n + 1),
    ∃ u : coneScheme ℂ (A.fan.rational _ (chartIndex n A j).property) ⟶
      AlgebraicVectorBundles.chartDomain (ProjectiveLineBundleData.Base n)
        tautological.bundle.projection (ProjectiveLineBundleData.chart n j),
      u ≫ (tautological.bundle.projection ⁻¹ᵁ ProjectiveLineBundleData.chart n j).ι =
        chartInclusion ℂ A.fan h (chartIndex n A j) ≫ totalIso.hom ∧
      (u ≫ AlgebraicVectorBundles.frameToGlobal (ProjectiveLineBundleData.Base n)
        tautological.bundle.projection (ProjectiveLineBundleData.chart n j)
        (tautological.bundle.frame j)).appTop
          (AlgebraicVectorBundles.coordinate (ProjectiveLineBundleData.Base n) (0 : Fin 1)) =
        fiberSection n A j ∧
      ∀ i, (u ≫ morphismRestrict tautological.bundle.projection
        (ProjectiveLineBundleData.chart n j)).appTop (projectiveRatio n j i) = ratioSection n A hr j i

variable (B : Realization n A h hr)

/-- [source] CLS2011 [locator] V to P^n, Example 7.3.2.
[relation] the actual projection through the specified coordinate-preserving tautological-bundle isomorphism.
[status] construction [scope] this projection is constrained by all the original toric character ratios. -/
def projection : gluedFanScheme ℂ A.fan h ⟶ ProjectiveLineBundleData.Base n :=
  B.totalIso.hom ≫ B.tautological.bundle.projection

/-- [source] CLS2011 [locator] V to P^n times C^(n+1), Example 7.3.2.
[relation] the actual morphism pairing the prescribed base projection with the original n+1 global characters.
[status] construction [scope] AffineSpace.homOfVector fixes the map on all its affine coordinates. -/
def incidenceMap : gluedFanScheme ℂ A.fan h ⟶ TautologicalIncidence.Ambient n :=
  TautologicalIncidence.map n (projection n A h hr B) (TautologicalCharacters.coordinate n A h)

/-- [source] CLS2011 [locator] the incidence description in Example 7.3.2 and Exercise 7.3.2(c).
[relation] this exact morphism is a closed immersion representing the equations x_i y_j=x_j y_i for every testing scheme.
[status] statement; unproved [scope] the equations determine the full scheme image, not merely its closed complex points. -/
def incidenceStatement : Prop := TautologicalIncidence.Represents n (incidenceMap n A h hr B)

/-- [source] CLS2011 [locator] Example 6.0.19, the zero section of the tautological bundle.
[relation] the canonical map into the ambient product with every affine coordinate equal to zero.
[status] construction [scope] the projective component is the identity. -/
def zeroMap : ProjectiveLineBundleData.Base n ⟶ TautologicalIncidence.Ambient n :=
  TautologicalIncidence.map n (𝟙 _) (fun _ => 0)

/-- [source] CLS2011 [locator] the zero section in the tautological incidence model.
[relation] the original fan scheme has the unique section whose incidence image is (x,0).
[status] statement; unproved [scope] existence and uniqueness refer to the constructed incidence map. -/
def zeroSectionStatement : Prop :=
  ∃! s : ProjectiveLineBundleData.Base n ⟶ gluedFanScheme ℂ A.fan h,
    s ≫ incidenceMap n A h hr B = zeroMap n ∧ s ≫ projection n A h hr B = 𝟙 _

/-- [source] CLS2011 [locator] V is O(-1), Example 7.3.2.
[relation] the original fan, colimit, regular ratios and prescribed tautological realization exist.
[status] statement; unproved [scope] all dimensions including n=0 are retained. -/
def fullExistenceStatement : Prop :=
  ∃ (A : TautologicalFan.Data n) (h : HasColimit (chartDiagram ℂ A.fan)) (hr : RatiosRegular n)
    (B : Realization n A h hr), incidenceStatement n A h hr B ∧ zeroSectionStatement n A h hr B ∧
      TautologicalCharacters.affinizationStatement n A h

end Toric.FullBook.TautologicalGeometry
