module

public import Toric.FullBook.ProjectiveBundleFan
public import Toric.FullBook.DualCartierFamilies
public import Toric.FullBook.SheafProjectivization

/-! # The precise toric projective-bundle comparison of CLS 7.3.3 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace Toric.FullBook.ToricProjectiveBundles

open FanoMirrorStatements FanSchemeStatements PolytopeSupportStatements ConeMorphismStatements
open ToricBoundaryStatements ToricCartierStatements

variable {n r : ℕ} (baseFan : FiniteRationalFan n) (R : RayEnumeration baseFan)
variable (a : Fin (r + 1) → DivisorCoefficients R) (d : ∀ i, LocalCartierData baseFan R (a i))
variable (A : ProjectiveBundleFan.Data baseFan R a)
variable (hB : HasColimit (chartDiagram ℂ baseFan))
variable (hp : FanMorphisms.ChartsCompatible A.fan baseFan BlockLattice.projection
  (ProjectiveBundleFan.projectionChoice baseFan R a A) hB)
variable (hT : HasColimit (chartDiagram ℂ A.fan))
variable [IsIntegral (gluedFanScheme ℂ baseFan hB)]
variable [IsOpenImmersion (fanTorusInclusion ℂ baseFan hB)]
variable (ho : chartOpenImmersionStatement ℂ baseFan hB) (hc : chartCoverStatement ℂ baseFan hB)
variable (hu : ∀ i, localEquationsUnitOnOverlapStatement ℂ baseFan hB R (a i) (d i) ho)
variable (hnu : ∀ i, localEquationsUnitOnOverlapStatement ℂ baseFan hB R
  (DualCartierFamilies.coefficients baseFan R a i) (DualCartierFamilies.localData baseFan R a d i) ho)
variable (hr : ProjectiveBundleCones.ratioMembershipStatement baseFan R a d)

/-- [source] CLS2011 [locator] the ratio t_j/t_i on the sigma_i chart in Proposition 7.3.3.
[relation] the specified integral exponent as an element of the actual chart dual semigroup.
[status] construction [scope] the named membership target remains an explicit proof input. -/
def ratioCharacter (σ : ConeIndex baseFan) (i j : Fin (r + 1)) :
    dualSemigroup (ProjectiveBundleCones.cone baseFan R a σ i) :=
  ⟨ProjectiveBundleCones.ratioExponent baseFan R a d σ i j, hr σ i j⟩

/-- [source] CLS2011 [locator] the local projective coordinates in Proposition 7.3.3.
[relation] the prescribed ratio character as an actual regular section on the toric affine chart.
[status] construction [scope] uses the canonical Gamma-Spec comparison of that chart's semigroup algebra. -/
def ratioSection (σ : ConeIndex baseFan) (i j : Fin (r + 1)) :
    Γ(coneScheme ℂ (A.fan.rational _ (ProjectiveBundleFan.liftedIndex baseFan R a A σ i).property), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ
    (dualSemigroup (ProjectiveBundleCones.cone baseFan R a σ i))))).inv.hom
      (chi (ratioCharacter baseFan R a d hr σ i j))

/-- [source] CLS2011 [locator] Proposition 7.3.3 and its dual-bundle construction.
[relation] the actual fan total space is the projective bundle of E, with the original dual Cartier transitions and all prescribed ratio coordinates.
[status] structure definition [scope] the base map, sheaves, GL data, projective frames and local characters are all fixed. -/
structure Realization where
  locallyFree : SheafFoundations.LocallyFreeRank (gluedFanScheme ℂ baseFan hB)
    (DualCartierFamilies.positiveSum baseFan R a d hB ho hc hu) (r + 1)
  transitions : TransitionMatrices.Data (gluedFanScheme ℂ baseFan hB) (ConeIndex baseFan) (r + 1)
  opens_eq : ∀ σ, transitions.opens σ = chartOpen ℂ baseFan hB ho σ
  vectorBundle : AlgebraicVectorBundles.Bundle (gluedFanScheme ℂ baseFan hB) transitions
  sections : AlgebraicVectorBundles.SectionSheaf (gluedFanScheme ℂ baseFan hB) transitions vectorBundle
  negativeSumIso : DualCartierFamilies.negativeSum baseFan R a d hB ho hc hnu ≅ sections.moduleSheaf
  dualIso : DualCartierFamilies.negativeSum baseFan R a d hB ho hc hnu ≅
    CoherentSheaves.dualSheaf (gluedFanScheme ℂ baseFan hB)
      (DualCartierFamilies.positiveSum baseFan R a d hB ho hc hu)
  transition_value : ∀ (σ τ : ConeIndex baseFan) (i j : Fin (r + 1))
      (x : gluedFanScheme ℂ baseFan hB) (hx : x ∈ transitions.opens σ ⊓ transitions.opens τ),
    algebraMap ((gluedFanScheme ℂ baseFan hB).presheaf.stalk x)
      (gluedFanScheme ℂ baseFan hB).functionField
      ((gluedFanScheme ℂ baseFan hB).presheaf.germ (transitions.opens σ ⊓ transitions.opens τ) x hx
        ((transitions.transition σ τ : Matrix (Fin (r + 1)) (Fin (r + 1))
          Γ(gluedFanScheme ℂ baseFan hB, transitions.opens σ ⊓ transitions.opens τ)) i j)) =
      if i = j then
        (rationalCharacterUnit ℂ (fanTorusInclusion ℂ baseFan hB)
          ((d i).linearPart σ - (d i).linearPart τ) : (gluedFanScheme ℂ baseFan hB).functionField)
      else 0
  projectiveBundle : ProjectiveBundleFrames.Bundle (gluedFanScheme ℂ baseFan hB)
    (gluedStructureMap ℂ baseFan hB) transitions
  totalIso : gluedFanScheme ℂ A.fan hT ≅ projectiveBundle.total
  over : totalIso.hom ≫ projectiveBundle.projection = ProjectiveBundleFan.projection baseFan R a A hB hp hT
  local_coordinates : ∀ (σ : ConeIndex baseFan) (i : Fin (r + 1)),
    ∃ u : coneScheme ℂ (A.fan.rational _ (ProjectiveBundleFan.liftedIndex baseFan R a A σ i).property) ⟶
        (projectiveBundle.projection ⁻¹ᵁ transitions.opens σ).toScheme,
      u ≫ (projectiveBundle.projection ⁻¹ᵁ transitions.opens σ).ι =
        chartInclusion ℂ A.fan hT (ProjectiveBundleFan.liftedIndex baseFan R a A σ i) ≫ totalIso.hom ∧
      let f := u ≫ ProjectiveBundleFrames.frameMap (gluedFanScheme ℂ baseFan hB)
        (gluedStructureMap ℂ baseFan hB) transitions projectiveBundle.projection projectiveBundle.frames σ
      ∃ hi : ⊤ ≤ f ⁻¹ᵁ ProjectiveRatios.chart ℂ r i,
        ∀ j : Fin (r + 1), f.appLE (ProjectiveRatios.chart ℂ r i) ⊤ hi
          (ProjectiveRatios.ratioOn ℂ r (ProjectiveRatios.chart ℂ r i) j i le_rfl) =
            ratioSection baseFan R a d A hr σ i j

/-- [source] CLS2011 [locator] P(E) as defined in (7.0.3) and realized in Proposition 7.3.3.
[relation] the fixed toric comparison supplies an actual sheaf-projectivization object with section sheaf E dual.
[status] construction [scope] uses the supplied geometric realization, not a new existence axiom. -/
def projectivization (P : Realization baseFan R a d A hB hp hT ho hc hu hnu hr) :
    SheafProjectivization.Data (gluedFanScheme ℂ baseFan hB) (gluedStructureMap ℂ baseFan hB)
      (DualCartierFamilies.positiveSum baseFan R a d hB ho hc hu) r where
  locallyFree := P.locallyFree
  index := ConeIndex baseFan
  transitions := P.transitions
  vectorBundle := P.vectorBundle
  sections := P.sections
  dualIso := P.negativeSumIso.symm ≪≫ P.dualIso
  projectiveBundle := P.projectiveBundle

/-- [source] CLS2011 [locator] Proposition 7.3.3.
[relation] the prescribed toric fan scheme is the actual projectivization of the original Cartier direct sum over the original base.
[status] statement; unproved [scope] the precise coordinate and dualization conditions are in Realization. -/
def realizationStatement : Prop := Nonempty (Realization baseFan R a d A hB hp hT ho hc hu hnu hr)

/-- [source] CLS2011 [locator] Proposition 7.3.3, with the fan and geometric constructions included.
[relation] all specified fan, colimit, Cartier, ratio-character and projective-bundle data exist from the original Cartier family.
[status] statement; unproved [scope] none of the desired geometric objects is assumed as an input. -/
def fullExistenceStatement : Prop :=
  ∃ (A : ProjectiveBundleFan.Data baseFan R a) (hB : HasColimit (chartDiagram ℂ baseFan))
    (hp : FanMorphisms.ChartsCompatible A.fan baseFan BlockLattice.projection
      (ProjectiveBundleFan.projectionChoice baseFan R a A) hB)
    (hT : HasColimit (chartDiagram ℂ A.fan)),
    ∃ hi : IsIntegral (gluedFanScheme ℂ baseFan hB),
      letI := hi
      ∃ ht : IsOpenImmersion (fanTorusInclusion ℂ baseFan hB),
        letI := ht
        ∃ (ho : chartOpenImmersionStatement ℂ baseFan hB) (hc : chartCoverStatement ℂ baseFan hB)
          (hu : ∀ i, localEquationsUnitOnOverlapStatement ℂ baseFan hB R (a i) (d i) ho)
          (hnu : ∀ i, localEquationsUnitOnOverlapStatement ℂ baseFan hB R
            (DualCartierFamilies.coefficients baseFan R a i) (DualCartierFamilies.localData baseFan R a d i) ho)
          (hr : ProjectiveBundleCones.ratioMembershipStatement baseFan R a d),
          ProjectiveFiberCones.coordinateConeStatement r ∧
            ProjectiveBundleCones.imageStatement baseFan R a ∧
            realizationStatement baseFan R a d A hB hp hT ho hc hu hnu hr

end Toric.FullBook.ToricProjectiveBundles
