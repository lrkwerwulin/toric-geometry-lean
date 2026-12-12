module

public import Toric.FullBook.CartierLineFan
public import Toric.FullBook.CartierLineTransitions
public import Toric.ToricCartierStatements

/-! # The precise geometric line-bundle statement of CLS 7.3.1 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace Toric.FullBook.ToricLineBundles

open FanoMirrorStatements FanSchemeStatements PolytopeSupportStatements
open ToricBoundaryStatements ToricCartierStatements

variable {n : ℕ} (baseFan : FiniteRationalFan n) (R : RayEnumeration baseFan)
variable (a : DivisorCoefficients R) (d : LocalCartierData baseFan R a)
variable (A : CartierLineFan.Data baseFan R a d)
variable (hB : HasColimit (chartDiagram ℂ baseFan))
variable (hp : FanMorphisms.ChartsCompatible A.fan baseFan ExtendedLattice.projection
  (CartierLineFan.projectionChoice baseFan R a d A) hB)
variable (hT : HasColimit (chartDiagram ℂ A.fan))
variable [IsIntegral (gluedFanScheme ℂ baseFan hB)]
variable [IsOpenImmersion (fanTorusInclusion ℂ baseFan hB)]
variable (ho : chartOpenImmersionStatement ℂ baseFan hB)
variable (hc : chartCoverStatement ℂ baseFan hB)
variable (hu : localEquationsUnitOnOverlapStatement ℂ baseFan hB R a d ho)

/-- [source] CLS2011 [locator] the local trivializations in Proposition 7.3.1.
[relation] each original epigraph chart has the specified affine-line isomorphism and fiber character.
[status] statement; unproved [scope] local rationality comes from the specified total-space fan. -/
def localTrivializationsStatement : Prop := ∀ σ : ConeIndex baseFan,
  Nonempty (CartierLineCharts.Trivialization σ.val (d.linearPart σ)
    (baseFan.rational σ.val σ.property)
    (A.fan.rational _ (CartierLineFan.liftedIndex baseFan R a d A σ).property))

/-- [source] CLS2011 [locator] Proposition 7.3.1, including the transition formula in its proof.
[relation] the actual fan projection is a geometric rank-one bundle with the specified chart opens, character transitions and Cartier section sheaf.
[status] structure definition [scope] the total-space isomorphism preserves the prescribed projection, and the section comparison is an isomorphism of actual module sheaves. -/
structure Realization where
  transitions : TransitionMatrices.Data (gluedFanScheme ℂ baseFan hB) (ConeIndex baseFan) 1
  opens_eq : ∀ σ, transitions.opens σ = chartOpen ℂ baseFan hB ho σ
  bundle : AlgebraicVectorBundles.Bundle (gluedFanScheme ℂ baseFan hB) transitions
  totalIso : gluedFanScheme ℂ A.fan hT ≅ bundle.total
  over : totalIso.hom ≫ bundle.projection = CartierLineFan.projection baseFan R a d A hB hp hT
  sections : AlgebraicVectorBundles.SectionSheaf (gluedFanScheme ℂ baseFan hB) transitions bundle
  sheafIso : CartierSheafStatements.cartierSheaf (gluedFanScheme ℂ baseFan hB)
      (toricCartierDivisor ℂ baseFan hB R a d ho hc hu) ≅ sections.moduleSheaf
  local_coordinate : ∀ σ : ConeIndex baseFan,
    ∃ u : coneScheme ℂ
        (A.fan.rational _ (CartierLineFan.liftedIndex baseFan R a d A σ).property) ⟶
      AlgebraicVectorBundles.chartDomain (gluedFanScheme ℂ baseFan hB)
        bundle.projection (transitions.opens σ),
      u ≫ (bundle.projection ⁻¹ᵁ transitions.opens σ).ι =
        chartInclusion ℂ A.fan hT (CartierLineFan.liftedIndex baseFan R a d A σ) ≫ totalIso.hom ∧
      (u ≫ AlgebraicVectorBundles.frameToGlobal (gluedFanScheme ℂ baseFan hB)
        bundle.projection (transitions.opens σ) (bundle.frame σ)).appTop
          (AlgebraicVectorBundles.coordinate (gluedFanScheme ℂ baseFan hB) (0 : Fin 1)) =
        CartierLineCharts.fiberSection σ.val (d.linearPart σ)
          (A.fan.rational _ (CartierLineFan.liftedIndex baseFan R a d A σ).property)
  transition_value : ∀ (σ τ : ConeIndex baseFan) (x : gluedFanScheme ℂ baseFan hB)
      (hx : x ∈ transitions.opens σ ⊓ transitions.opens τ),
    algebraMap ((gluedFanScheme ℂ baseFan hB).presheaf.stalk x)
      (gluedFanScheme ℂ baseFan hB).functionField
      ((gluedFanScheme ℂ baseFan hB).presheaf.germ
        (transitions.opens σ ⊓ transitions.opens τ) x hx
        ((transitions.transition σ τ : Matrix (Fin 1) (Fin 1)
          Γ(gluedFanScheme ℂ baseFan hB, transitions.opens σ ⊓ transitions.opens τ)) 0 0)) =
      (rationalCharacterUnit ℂ (fanTorusInclusion ℂ baseFan hB)
        (d.linearPart τ - d.linearPart σ) : (gluedFanScheme ℂ baseFan hB).functionField)

/-- [source] CLS2011 [locator] Proposition 7.3.1.
[relation] the constructed toric morphism has the exact rank-one bundle and Cartier section-sheaf realization.
[status] statement; unproved [scope] does not replace the total space by an unrelated bundle with an isomorphic abstract sheaf. -/
def realizationStatement : Prop := Nonempty (Realization baseFan R a d A hB hp hT ho hc hu)

/-- [source] CLS2011 [locator] Proposition 7.3.1 and its preceding fan construction.
[relation] the epigraph fan, scheme geometry, local trivializations and specified geometric line-bundle realization all exist.
[status] statement; unproved [scope] fan and colimit existence, chart geometry and Cartier gluing are conclusions, not extra input assumptions. -/
def fullExistenceStatement : Prop :=
  ∃ (A : CartierLineFan.Data baseFan R a d) (hB : HasColimit (chartDiagram ℂ baseFan))
    (hp : FanMorphisms.ChartsCompatible A.fan baseFan ExtendedLattice.projection
      (CartierLineFan.projectionChoice baseFan R a d A) hB)
    (hT : HasColimit (chartDiagram ℂ A.fan)),
    ∃ hi : IsIntegral (gluedFanScheme ℂ baseFan hB),
      letI := hi
      ∃ ht : IsOpenImmersion (fanTorusInclusion ℂ baseFan hB),
        letI := ht
        ∃ (ho : chartOpenImmersionStatement ℂ baseFan hB)
          (hc : chartCoverStatement ℂ baseFan hB)
          (hu : localEquationsUnitOnOverlapStatement ℂ baseFan hB R a d ho),
          localTrivializationsStatement baseFan R a d A ∧
            realizationStatement baseFan R a d A hB hp hT ho hc hu

end Toric.FullBook.ToricLineBundles
