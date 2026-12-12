module

public import Toric.FullBook.ProjectiveMonomialSchemes
public import Toric.FullBook.ToricAmbientVarieties

/-! # Proposition 3.1.6: original very-ample-dilation projective X_P and X_normalFan(P) -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.CLS.Chapter02
open Toric.CLS.Chapter02.Polytopes Toric.CLS.Chapter02.PolytopeVarieties

namespace Toric.FullBook.PolytopeFanComparison

variable {n : ℕ} (P : Set (RealSpace n))

/-- [source] CLS2011 [locator] original X_P inDefinition2.3.14 andProposition3.1.6.
[relation] ACTUAL homogeneous vanishing quotient Proj of original monomial closure for SAME chosen very-ample positive dilation and ALL its original lattice-point coordinates.
[status] construction [scope] scale/configuration are original explicit PolytopeEmbeddingData; not a normal-fan scheme by definition or an arbitrary model. -/
abbrev projectiveSpace (E : PolytopeEmbeddingData P) : Scheme :=
  ProjectiveMonomialSchemes.space E.configuration

/-- [source] CLS2011 [locator] original complex structure of projective X_P.
[relation] actual original homogeneous quotient Proj's fixed complex base.
[status] construction [scope] same source embedding and original vanishing ideal. -/
def projectiveBase (E : PolytopeEmbeddingData P) : projectiveSpace P E ⟶ Spec (CommRingCat.of ℂ) :=
  ProjectiveVanishingSchemes.base (ProjectiveMonomialSchemes.classicalVariety E.configuration)

/-- [source] CLS2011 [locator] FULLProposition3.1.6.
[relation] EVERY original full-dimensional lattice polytope and EVERY original very-ample positive-dilation projective realization has an actual SAME-C/original-character-preserving iso with original normal-fan chart colimit.
[status] statement; unproved [scope] ONLY original lattice/full-dimensional P are main hypotheses. All positive-dilation embedding/native exact normal fan/colimit/Geometry/comparison witnesses OUTPUTS; no assumed source model, affine chart comparison, projective normality or desired isomorphism. Rankzero retained. -/
def originalInputStatement : Prop := LatticePolytope P → FullDimensional P →
  Nonempty (PolytopeEmbeddingData P) ∧
  (∃ (fan : FiniteRationalFan n)
    (_hc : (fan.cones : Set (Cone n)) = NormalFans.normalFan P)
    (h : HasColimit (chartDiagram ℂ fan)), ToricAmbientVarieties.Geometry fan h) ∧
  ∀ E : PolytopeEmbeddingData P,
    ProjectiveMonomialSchemes.comparisonStatement E.configuration E.coordinateCount_pos ∧
    ∀ (fan : FiniteRationalFan n)
      (_hc : (fan.cones : Set (Cone n)) = NormalFans.normalFan P)
      (h : HasColimit (chartDiagram ℂ fan)) (_G : ToricAmbientVarieties.Geometry fan h),
      ∃ e : gluedFanScheme ℂ fan h ≅ projectiveSpace P E,
        e.hom ≫ projectiveBase P E = gluedStructureMap ℂ fan h ∧
        ToricBoundaryStatements.fanTorusInclusion ℂ fan h ≫ e.hom ≫
          ProjectiveVanishingSchemes.inclusion
            (ProjectiveMonomialSchemes.classicalVariety E.configuration) =
          ProjectiveMonomialSchemes.ambientMap E.configuration E.coordinateCount_pos

end Toric.FullBook.PolytopeFanComparison
