module

public import Toric.FullBook.SplitBundleFan
public import Toric.FullBook.SplitBundleCharts
public import Toric.FullBook.FiniteSheafSums
public import Toric.ToricCartierStatements

/-! # The full decomposable toric vector-bundle statement after CLS (7.3.1) -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace Toric.FullBook.ToricSplitBundles

open FanoMirrorStatements FanSchemeStatements PolytopeSupportStatements
open ToricBoundaryStatements ToricCartierStatements

variable {n r : ℕ} (baseFan : FiniteRationalFan n) (R : RayEnumeration baseFan)
variable (a : Fin r → DivisorCoefficients R) (d : ∀ i, LocalCartierData baseFan R (a i))
variable (A : SplitBundleFan.Data baseFan R a d)
variable (hB : HasColimit (chartDiagram ℂ baseFan))
variable (hp : FanMorphisms.ChartsCompatible A.fan baseFan BlockLattice.projection
  (SplitBundleFan.projectionChoice baseFan R a d A) hB)
variable (hT : HasColimit (chartDiagram ℂ A.fan))
variable [IsIntegral (gluedFanScheme ℂ baseFan hB)]
variable [IsOpenImmersion (fanTorusInclusion ℂ baseFan hB)]
variable (ho : chartOpenImmersionStatement ℂ baseFan hB)
variable (hc : chartCoverStatement ℂ baseFan hB)
variable (hu : ∀ i, localEquationsUnitOnOverlapStatement ℂ baseFan hB R (a i) (d i) ho)

/-- [source] CLS2011 [locator] the direct sum (7.3.1).
[relation] the actual finite direct sum of the specified Cartier divisor sheaves.
[status] construction [scope] all original divisors and their gluing are retained. -/
def sectionSheaf : (gluedFanScheme ℂ baseFan hB).Modules :=
  FiniteSheafSums.directSum (gluedFanScheme ℂ baseFan hB) (fun i =>
    CartierSheafStatements.cartierSheaf (gluedFanScheme ℂ baseFan hB)
      (toricCartierDivisor ℂ baseFan hB R (a i) (d i) ho hc (hu i)))

/-- [source] CLS2011 [locator] the local bundle claim in Exercise 7.3.3.
[relation] every original epigraph chart is the specified trivial rank-r affine bundle.
[status] statement; unproved [scope] all r original fiber characters are fixed. -/
def localTrivializationsStatement : Prop := ∀ σ : ConeIndex baseFan,
  Nonempty (SplitBundleCharts.Trivialization σ.val (fun i => (d i).linearPart σ)
    (baseFan.rational σ.val σ.property)
    (A.fan.rational _ (SplitBundleFan.liftedIndex baseFan R a d A σ).property))

/-- [source] CLS2011 [locator] the geometric bundle with section sheaf (7.3.1), Exercise 7.3.3.
[relation] the actual fan projection is a rank-r bundle with the original diagonal transitions, fiber coordinates and Cartier direct-sum section sheaf.
[status] structure definition [scope] every local coordinate and the total-space map is constrained by the original toric construction. -/
structure Realization where
  transitions : TransitionMatrices.Data (gluedFanScheme ℂ baseFan hB) (ConeIndex baseFan) r
  opens_eq : ∀ σ, transitions.opens σ = chartOpen ℂ baseFan hB ho σ
  bundle : AlgebraicVectorBundles.Bundle (gluedFanScheme ℂ baseFan hB) transitions
  totalIso : gluedFanScheme ℂ A.fan hT ≅ bundle.total
  over : totalIso.hom ≫ bundle.projection = SplitBundleFan.projection baseFan R a d A hB hp hT
  sections : AlgebraicVectorBundles.SectionSheaf (gluedFanScheme ℂ baseFan hB) transitions bundle
  sheafIso : sectionSheaf baseFan R a d hB ho hc hu ≅ sections.moduleSheaf
  local_coordinate : ∀ (σ : ConeIndex baseFan),
    ∃ u : coneScheme ℂ
        (A.fan.rational _ (SplitBundleFan.liftedIndex baseFan R a d A σ).property) ⟶
      AlgebraicVectorBundles.chartDomain (gluedFanScheme ℂ baseFan hB)
        bundle.projection (transitions.opens σ),
      u ≫ (bundle.projection ⁻¹ᵁ transitions.opens σ).ι =
        chartInclusion ℂ A.fan hT (SplitBundleFan.liftedIndex baseFan R a d A σ) ≫ totalIso.hom ∧
      ∀ i : Fin r,
        (u ≫ AlgebraicVectorBundles.frameToGlobal (gluedFanScheme ℂ baseFan hB)
          bundle.projection (transitions.opens σ) (bundle.frame σ)).appTop
            (AlgebraicVectorBundles.coordinate (gluedFanScheme ℂ baseFan hB) i) =
          SplitBundleCharts.fiberSection σ.val (fun j => (d j).linearPart σ)
            (A.fan.rational _ (SplitBundleFan.liftedIndex baseFan R a d A σ).property) i
  transition_value : ∀ (σ τ : ConeIndex baseFan) (i j : Fin r) (x : gluedFanScheme ℂ baseFan hB)
      (hx : x ∈ transitions.opens σ ⊓ transitions.opens τ),
    algebraMap ((gluedFanScheme ℂ baseFan hB).presheaf.stalk x)
      (gluedFanScheme ℂ baseFan hB).functionField
      ((gluedFanScheme ℂ baseFan hB).presheaf.germ (transitions.opens σ ⊓ transitions.opens τ) x hx
        ((transitions.transition σ τ : Matrix (Fin r) (Fin r)
          Γ(gluedFanScheme ℂ baseFan hB, transitions.opens σ ⊓ transitions.opens τ)) i j)) =
      if i = j then
        (rationalCharacterUnit ℂ (fanTorusInclusion ℂ baseFan hB)
          ((d i).linearPart τ - (d i).linearPart σ) : (gluedFanScheme ℂ baseFan hB).functionField)
      else 0

/-- [source] CLS2011 [locator] Exercise 7.3.3 and the paragraph after (7.3.1).
[relation] the precise split toric bundle and its original section sheaf exist.
[status] statement; unproved [scope] actual rank-r geometric realization, not merely a count of summands. -/
def realizationStatement : Prop := Nonempty (Realization baseFan R a d A hB hp hT ho hc hu)

/-- [source] CLS2011 [locator] the full split vector-bundle assertion, Exercise 7.3.3.
[relation] the prescribed fan, actual projection, local trivializations and original Cartier direct-sum section sheaf exist together.
[status] statement; unproved [scope] the required fan, colimits, base geometry and Cartier gluing are conclusions. -/
def fullExistenceStatement : Prop :=
  ∃ (A : SplitBundleFan.Data baseFan R a d) (hB : HasColimit (chartDiagram ℂ baseFan))
    (hp : FanMorphisms.ChartsCompatible A.fan baseFan BlockLattice.projection
      (SplitBundleFan.projectionChoice baseFan R a d A) hB)
    (hT : HasColimit (chartDiagram ℂ A.fan)),
    ∃ hi : IsIntegral (gluedFanScheme ℂ baseFan hB),
      letI := hi
      ∃ ht : IsOpenImmersion (fanTorusInclusion ℂ baseFan hB),
        letI := ht
        ∃ (ho : chartOpenImmersionStatement ℂ baseFan hB)
          (hc : chartCoverStatement ℂ baseFan hB)
          (hu : ∀ i, localEquationsUnitOnOverlapStatement ℂ baseFan hB R (a i) (d i) ho),
          localTrivializationsStatement baseFan R a d A ∧
            realizationStatement baseFan R a d A hB hp hT ho hc hu

end Toric.FullBook.ToricSplitBundles
