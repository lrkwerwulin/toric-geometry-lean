module

public import Toric.FullBook.CentralQuadricSubdivision
public import Toric.FullBook.OrbitStarSchemes
public import Toric.FullBook.NormalFanToricSchemes
public import Toric.FullBook.OrbitConeCorrespondence

/-! # Actual orbit closure and polynomial P1 product for the derived central ray

This completes the SCHEME statement for the explicit algebraic reconstruction.
The source Figure 7 central-ray identification remains outside this scope.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements

namespace Toric.FullBook.QuadricExceptionalSurface

open CentralQuadricSubdivision

/-- [source] CLS2011 [locator] projective-line factors inExample3.2.8.
[relation] native polynomial Proj of C[X0,X1] with its actual standard grading.
[status] construction reuse [scope] no unspecified projective-line model. -/
abbrev line : Scheme := ProjectiveGeometry.projectiveSpace ℂ 1

/-- [source] CLS2011; Stacks constructions [locator] complex base for P1 times P1.
[relation] actual polynomial Proj projection to SpecC.
[status] construction reuse [scope] BOTH factors use this SAME complex structure map. -/
abbrev lineToBase := ProjectiveGeometry.projectiveProjection ℂ 1

/-- [source] CLS2011; Stacks schemes [locator] P1 times P1 inExample3.2.8.
[relation] ACTUAL fiber product of the two polynomial projective lines over SpecC.
[status] construction [scope] not a product over SpecZ, point-only set, or arbitrary isomorphic surface. -/
abbrev product : Scheme := pullback lineToBase lineToBase

/-- [source] CLS2011 [locator] complex structure of the literal product inExample3.2.8.
[relation] native first projection followed by the SAME original complex base map.
[status] construction [scope] fixes the base of the orbit-closure isomorphism. -/
def productToBase : product ⟶ Spec (CommRingCat.of ℂ) := pullback.fst _ _ ≫ lineToBase

/-- [source] Stacks schemes [locator] definition-fibre-product; actual product inExample3.2.8.
[relation] the TWO fixed native projections have the SAME original complex structure map.
[status] proved by native fiber-product construction [scope] explicit SpecC base, not just an abstract product universal property. -/
theorem product_projections :
    (pullback.fst lineToBase lineToBase) ≫ lineToBase =
      (pullback.snd lineToBase lineToBase) ≫ lineToBase := pullback.condition

/-- [source] Stacks schemes [locator] definition-fibre-product and lemma-fibre-products.
[relation] EVERY compatible pair of actual scheme morphisms to the TWO original polynomial lines has a UNIQUE lift to SAME actual complex fiber product.
[status] proved by native universal property [scope] arbitrary test scheme and all morphisms; no point-only substitute or assumed product model. -/
theorem product_universal (T : Scheme) (f g : T ⟶ line)
    (hfg : f ≫ lineToBase = g ≫ lineToBase) :
    ∃! l : T ⟶ product,
      l ≫ pullback.fst lineToBase lineToBase = f ∧
      l ≫ pullback.snd lineToBase lineToBase = g := by
  refine ⟨pullback.lift f g hfg, ⟨by simp, by simp⟩, ?_⟩
  intro m hm
  apply pullback.hom_ext
  · simpa only [pullback.lift_fst] using hm.1
  · simpa only [pullback.lift_snd] using hm.2

/-- [source] CLS2011 [locator] quotient torus coordinates in reconstructedExample3.2.8.
[relation] the jth coordinate of SAME specified rank-two quotient lattice.
[status] construction [scope] no GL change or reordering of quotient characters. -/
def coordinateProjection (j : Fin 2) : Lattice 2 →+ Lattice 1 where
  toFun m := ![m j]
  map_zero' := by ext i; fin_cases i; rfl
  map_add' u v := by ext i; fin_cases i; rfl

/-- [source] CLS2011 [locator] original quotient torus of P1 times P1 inExample3.2.8.
[relation] actual rank-two Laurent torus morphism to jth polynomial P1, with fixed coordinates[1:chi_j].
[status] construction [scope] product comparison must preserve BOTH specified character maps. -/
def coordinateTorusEmbedding (j : Fin 2) : ToricBoundaryStatements.torusScheme ℂ 2 ⟶ line :=
  ConeMorphismStatements.torusSchemeMorphism ℂ (coordinateProjection j) ≫
    NormalFanToricSchemes.standardTorusEmbedding

/-- [source] CLS2011 [locator] V(tau) equals P1 times P1 inExample3.2.8.
[relation] actual composite of SAME star/original reduced orbit-closure iso and SAME star/literal product iso.
[status] construction conditional on actual isomorphisms [scope] no independent arbitrary identification of the exceptional surface. -/
def exceptionalIso (fan : FiniteRationalFan 3) (h : HasColimit (chartDiagram ℂ fan))
    (τ : ConeIndex fan) (Y : OrbitStarSchemes.Realization fan τ 2)
    (eStar : gluedFanScheme ℂ Y.targetFan Y.colimit ≅ GlobalOrbitClosures.scheme fan h τ)
    (eProduct : gluedFanScheme ℂ Y.targetFan Y.colimit ≅ product) :
    GlobalOrbitClosures.scheme fan h τ ≅ product := eStar.symm ≪≫ eProduct

/-- [source] CLS2011 [locator] orbit-closure scheme conclusion inExample3.2.8, explicit reconstruction.
[relation] EVERY native presentation of the specified central subdivision has the actual dimensionTWO orbit, whole-span quotient star and SAME-C polynomial P1 product, preserving original quotient torus characters.
[status] statement; unproved [scope] all source/target geometry, exact quotient coordinates, actual orbit-closure and product isomorphisms are OUTPUTS. Figure7 central-ray match remains unverified; this is not full visual-source completion. -/
def originalInputStatement : Prop := fanStatement ∧ quotientStatement ∧
  (∃ (fan : FiniteRationalFan 3) (_hc : (fan.cones : Set (Cone 3)) = sourceCones)
    (h : HasColimit (chartDiagram ℂ fan)), ToricAmbientVarieties.Geometry fan h) ∧
  ∀ (fan : FiniteRationalFan 3) (_hc : (fan.cones : Set (Cone 3)) = sourceCones)
    (h : HasColimit (chartDiagram ℂ fan)) (_G : ToricAmbientVarieties.Geometry fan h)
    (htau : centralCone ∈ fan.cones),
    let τ : ConeIndex fan := ⟨centralCone,htau⟩
    GlobalOrbitClosures.complexOrbitClosureStatement fan h τ ∧
    GlobalOrbitClosures.genericChartCompatibilityStatement fan h τ ∧
    GlobalOrbitClosures.chartPullbackStatement fan h τ ∧
    topologicalKrullDim (ConeOrbitTensorIdentification.characterScheme centralCone) =
      (2 : WithBot ℕ∞) ∧
    IsImmersion (OrbitConeCorrespondence.orbitMorphism fan h τ) ∧
    topologicalKrullDim (Set.range (OrbitConeCorrespondence.orbitMorphism fan h τ)) =
      (2 : WithBot ℕ∞) ∧
    ∃ Y : OrbitStarSchemes.Realization fan τ 2,
      ConeSpanQuotient.projection centralCone Y.coordinates = quotientMap ∧
      (Y.targetFan.cones : Set (Cone 2)) = targetCones ∧
      IsComplete Y.targetFan ∧
      ∃ eStar : gluedFanScheme ℂ Y.targetFan Y.colimit ≅ GlobalOrbitClosures.scheme fan h τ,
        OrbitStarSchemes.OriginalTorusComparison fan τ h Y.targetFan Y.colimit Y.coordinates eStar ∧
        ∃ eProduct : gluedFanScheme ℂ Y.targetFan Y.colimit ≅ product,
          eProduct.hom ≫ productToBase = gluedStructureMap ℂ Y.targetFan Y.colimit ∧
          ToricBoundaryStatements.fanTorusInclusion ℂ Y.targetFan Y.colimit ≫ eProduct.hom ≫
            pullback.fst _ _ = coordinateTorusEmbedding 0 ∧
          ToricBoundaryStatements.fanTorusInclusion ℂ Y.targetFan Y.colimit ≫ eProduct.hom ≫
            pullback.snd _ _ = coordinateTorusEmbedding 1 ∧
          (exceptionalIso fan h τ Y eStar eProduct).hom ≫ productToBase =
            GlobalOrbitClosures.inclusion fan h τ ≫ gluedStructureMap ℂ fan h

end Toric.FullBook.QuadricExceptionalSurface
