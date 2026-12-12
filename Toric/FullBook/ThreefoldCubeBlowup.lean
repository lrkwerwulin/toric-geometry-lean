module

public import Toric.FullBook.NonprojectiveThreefoldGeometry
public import Toric.FullBook.NormalFanToricSchemes
public import Toric.FullBook.GlobalOrbitClosures
public import Toric.FullBook.EffectiveCartierIdeals
public import Toric.FullBook.AffineBlowup
public import Toric.FullBook.BirationalMorphisms

/-! # Actual original normal-fan morphism and the point blowup of (P1)^3

The product is an ACTUAL iterated fiber product over Spec C, the center is
the ACTUAL reduced original positive-orthant orbit closure, and blowup
means its full ideal universal property AND every original affine Rees model.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.PolytopeSupportStatements

namespace Toric.FullBook.ThreefoldCubeBlowup

open NonprojectiveThreefoldCalculations NonprojectiveThreefoldFans

/-- [source] CLS2011 [locator] actual native maps in6.2.9/Exercise6.2.6(c).
[relation] original native source/normal-fan/product chart colimits, geometry and TWO actual identity-lattice chart descents.
[status] structure definition [scope] no desired blowup, product isomorphism, properness, birational comparison, generated divisor or projectivity is a field. All presentation witnesses are outputs of originalInputStatement. -/
structure Presentation (A : Data) (B : Target) where
  sourceColimit : HasColimit (chartDiagram ℂ A.fan)
  sourceGeometry : ToricAmbientVarieties.Geometry A.fan sourceColimit
  targetColimit : HasColimit (chartDiagram ℂ B.fan)
  targetGeometry : ToricAmbientVarieties.Geometry B.fan targetColimit
  baseColimit : HasColimit (chartDiagram ℂ B.baseFan)
  baseGeometry : ToricAmbientVarieties.Geometry B.baseFan baseColimit
  resolutionChoice : FanMorphisms.Choice A.fan B.fan (AddMonoidHom.id (Lattice 3))
  resolutionCompatible : FanMorphisms.ChartsCompatible A.fan B.fan
    (AddMonoidHom.id (Lattice 3)) resolutionChoice targetColimit
  blowdownChoice : FanMorphisms.Choice B.fan B.baseFan (AddMonoidHom.id (Lattice 3))
  blowdownCompatible : FanMorphisms.ChartsCompatible B.fan B.baseFan
    (AddMonoidHom.id (Lattice 3)) blowdownChoice baseColimit

variable (A : Data) (B : Target) (P : Presentation A B)

/-- [source] Mathlib401d; CLS2011 [locator] original affine product-fan charts used inExercise6.2.6(c).
[relation] each actual native original fan chart is affine because it is literally a spectrum.
[status] proved instance [scope] no affine-chart certificate input is introduced. -/
local instance baseChart_isAffine (C : ConeIndex B.baseFan) :
    IsAffine ((chartDiagram ℂ B.baseFan).obj C) := by
  change IsAffine (Spec _)
  infer_instance

/-- [source] CLS2011 [locator] ORIGINAL X_Sigma in6.1.17/6.2.9.
[relation] native chart colimit of the SAME original sixteen-cone fan.
[status] construction [scope] no replacement source variety. -/
abbrev source : Scheme := gluedFanScheme ℂ A.fan P.sourceColimit

/-- [source] CLS2011 [locator] ORIGINAL X_(P_D) of6.2.9.
[relation] native chart colimit of the EXACT original combined fan.
[status] construction [scope] equality with actual P_D normal fan is separately required. -/
abbrev target : Scheme := gluedFanScheme ℂ B.fan P.targetColimit

/-- [source] CLS2011 [locator] original product fan in6.1.17/6.2.9.
[relation] native chart colimit of the SAME original eight coordinate orthants.
[status] construction [scope] actual product identification is required below, not true by this name. -/
abbrev base : Scheme := gluedFanScheme ℂ B.baseFan P.baseColimit

/-- [source] CLS2011 [locator] phi:X_Sigma toX_(P_D) in6.2.9.
[relation] ACTUAL native scheme morphism induced by the ORIGINAL identity lattice map and its chart homomorphisms.
[status] construction [scope] no arbitrary proper or birational map is supplied. -/
def resolution : source A B P ⟶ target A B P :=
  FanMorphisms.morphism A.fan B.fan (AddMonoidHom.id (Lattice 3))
    P.resolutionChoice P.targetColimit P.resolutionCompatible P.sourceColimit

/-- [source] CLS2011 [locator] original point blowdown in6.2.9/Exercise6.2.6(c).
[relation] ACTUAL native identity-lattice map from the combined fan to the original product fan.
[status] construction [scope] full blowup identification of this fixed map is separately targeted. -/
def blowdown : target A B P ⟶ base A B P :=
  FanMorphisms.morphism B.fan B.baseFan (AddMonoidHom.id (Lattice 3))
    P.blowdownChoice P.baseColimit P.blowdownCompatible P.targetColimit

/-- [source] CLS2011; Stacks schemes [locator] ORIGINAL first-orthant fixed point of6.2.9.
[relation] full native vanishing ideal sheaf of the actual reduced orbit closure V(positive orthant).
[status] construction [scope] fixes the original actual scheme-theoretic center, not an arbitrary point or set predicate. -/
def centerIdeal : (base A B P).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (GlobalOrbitClosures.support B.baseFan P.baseColimit B.center)

/-- [source] Stacks divisors [locator] original center ideal pullback forExercise6.2.6(c).
[relation] ACTUAL full ideal pullback under the CONSTRUCTED original blowdown.
[status] construction [scope] not only the reduced exceptional support. -/
def exceptionalIdeal : (target A B P).IdealSheafData := (centerIdeal A B P).comap (blowdown A B P)

/-- [source] Stacks schemes; birational geometry [locator] dense-open comparison for the actual proper birational map in6.2.9.
[relation] an ACTUAL morphism is an isomorphism between dense open subschemes with the ORIGINAL morphism diagram fixed.
[status] definition [scope] explicit birational-morphism WITNESS used for these integral varieties; not merely an unrelated abstract birational equivalence of source and target spaces. -/
def HasBirationalOpenComparison {X Y : Scheme} (f : X ⟶ Y) : Prop :=
  ∃ (U : X.Opens) (V : Y.Opens) (e : U.toScheme ≅ V.toScheme),
    Dense (U : Set X) ∧ Dense (V : Set Y) ∧ e.hom ≫ V.ι = U.ι ≫ f

/-- [source] CLS2011 [locator] ACTUAL original phi proper birational toric map in6.2.9.
[relation] SAME native identity-lattice map is proper and satisfies the ACTUAL Stacks component-generic-point/native stalk-map birational definition, has a dense-open comparison, preserves C, ORIGINAL Laurent torus and EVERY original torus translation.
[status] statement; unproved [scope] no changed lattice, abstract birational variety comparison or free proper map replaces phi. -/
def resolutionStatement : Prop :=
  IsProper (resolution A B P) ∧ BirationalMorphisms.IsBirational (resolution A B P) ∧
  HasBirationalOpenComparison (resolution A B P) ∧
  resolution A B P ≫ gluedStructureMap ℂ B.fan P.targetColimit =
    gluedStructureMap ℂ A.fan P.sourceColimit ∧
  ToricBoundaryStatements.fanTorusInclusion ℂ A.fan P.sourceColimit ≫ resolution A B P =
    ToricBoundaryStatements.fanTorusInclusion ℂ B.fan P.targetColimit ∧
  ∀ t : Torus ℂ 3,
    FanTorusAction.translation A.fan P.sourceColimit t ≫ resolution A B P =
      resolution A B P ≫ FanTorusAction.translation B.fan P.targetColimit t

/-- [source] CLS2011 [locator] polynomial P1 in the ACTUAL product(P1)^3 of6.2.9.
[relation] native Proj of C[X0,X1] with standard grading.
[status] construction reuse [scope] no abstract projective-line object. -/
abbrev line : Scheme := ProjectiveGeometry.projectiveSpace ℂ 1

/-- [source] CLS2011 [locator] complex structure of the original P1 product.
[relation] actual polynomial Proj structure morphism to Spec C.
[status] construction reuse [scope] all fiber products below use THIS map. -/
abbrev lineToBase := ProjectiveGeometry.projectiveProjection ℂ 1

/-- [source] CLS2011; Stacks schemes [locator] actual product(P1)^3 in6.2.9.
[relation] first actual fiber product P1 times_(Spec C) P1.
[status] construction [scope] complex-base product, not an arbitrary categorical product over Spec Z. -/
abbrev pair : Scheme := pullback lineToBase lineToBase

/-- [source] CLS2011 [locator] complex structure of the original first two factors.
[relation] actual first projection followed by the SAME original complex structure map.
[status] construction [scope] fixes the base of the next fiber product. -/
def pairToBase : pair ⟶ Spec (CommRingCat.of ℂ) := pullback.fst _ _ ≫ lineToBase

/-- [source] CLS2011; Stacks schemes [locator] original(P1)^3 in6.2.9.
[relation] ACTUAL iterated fiber product of the three polynomial projective lines over Spec C.
[status] construction [scope] all three original factors and their complex structure maps retained. -/
abbrev product : Scheme := pullback pairToBase lineToBase

/-- [source] CLS2011 [locator] original complex product in6.2.9.
[relation] actual product-to-Spec C structure map.
[status] construction [scope] no arbitrary base morphism. -/
def productToBase : product ⟶ Spec (CommRingCat.of ℂ) := pullback.fst _ _ ≫ pairToBase

/-- [source] CLS2011 [locator] original positive-orthant fixed point of6.2.9.
[relation] canonical Gamma-Spec map of the ORIGINAL complex point.
[status] construction [scope] fixes every complex scalar. -/
def pointSections : ℂ →+* Γ(Spec (CommRingCat.of ℂ), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom

/-- [source] CLS2011 [locator] original fixed point in each polynomial P1 factor.
[relation] actual homogeneous coordinates [1:0].
[status] construction [scope] ORIGINAL positive-orthant limit of [1:chi], not an unspecified fixed point. -/
def pointCoordinates : MvPolynomial (Fin 2) ℂ →+* Γ(Spec (CommRingCat.of ℂ), ⊤) :=
  MvPolynomial.eval₂Hom pointSections (fun i => if i = 0 then 1 else 0)

/-- [source] CLS2011 [locator] original homogeneous fixed-point coordinates.
[relation] the coordinateONE actually covers Spec C.
[status] proved [scope] actual Proj coordinate-open condition. -/
theorem pointCoordinates_cover : ProjectiveCoordinateMap.Covers pointCoordinates := by
  change (⨆ i, ProjectiveCoordinateMap.coordinateOpen pointCoordinates i) = ⊤
  have h₀ : ProjectiveCoordinateMap.coordinateOpen pointCoordinates 0 = ⊤ := by
    simp [ProjectiveCoordinateMap.coordinateOpen,pointCoordinates]
  apply top_unique
  rw [← h₀]
  exact le_iSup (ProjectiveCoordinateMap.coordinateOpen pointCoordinates) 0

/-- [source] CLS2011 [locator] original first-orthant point in each P1 factor.
[relation] ACTUAL projective coordinate morphism [1:0] from Spec C.
[status] construction [scope] canonical original coordinate point, not a free rational point. -/
def point : Spec (CommRingCat.of ℂ) ⟶ line :=
  ProjectiveCoordinateMap.morphism pointCoordinates pointCoordinates_cover

/-- [source] CLS2011 [locator] original product center in6.2.9.
[relation] actual diagonal pair of the SAME original coordinate point.
[status] construction [scope] canonical fiber-product lift of(point,point). -/
def pairPoint : Spec (CommRingCat.of ℂ) ⟶ pair := pullback.lift point point rfl

/-- [source] CLS2011 [locator] original first-orthant fixed point of(P1)^3 in6.2.9.
[relation] ACTUAL triple([1:0],[1:0],[1:0]) through the fixed iterated fiber product.
[status] construction [scope] full scheme morphism, not merely a point-set coordinate tuple. -/
def productPoint : Spec (CommRingCat.of ℂ) ⟶ product :=
  pullback.lift pairPoint point (by simp [pairPoint,pairToBase])

/-- [source] CLS2011 [locator] ORIGINAL three coordinate torus maps of(P1)^3.
[relation] exact original lattice projection u maps to its jth coordinate, as actual additive homomorphism.
[status] construction [scope] no permuted or changed original torus coordinates. -/
def coordinateProjection (j : Fin 3) : Lattice 3 →+ Lattice 1 where
  toFun u := ![u j]
  map_zero' := by ext i; fin_cases i; rfl
  map_add' u v := by ext i; fin_cases i; rfl

/-- [source] CLS2011 [locator] original torus of each P1 factor in6.2.9.
[relation] ACTUAL original torus scheme map to [1:chi_j] in polynomial P1.
[status] construction [scope] preserves original Laurent characters; product comparison fixes all THREE such maps. -/
def coordinateTorusEmbedding (j : Fin 3) : ToricBoundaryStatements.torusScheme ℂ 3 ⟶ line :=
  ConeMorphismStatements.torusSchemeMorphism ℂ (coordinateProjection j) ≫
    NormalFanToricSchemes.standardTorusEmbedding

/-- [source] CLS2011 [locator] ORIGINAL base(P1)^3 and original first-orthant center of6.2.9/Exercise6.2.6(c).
[relation] native product fan is isomorphic OVER C to ACTUAL polynomial P1 fiber product, fixing EVERY original torus coordinate and the EXACT actual center subscheme at the original triple[1:0].
[status] statement; unproved [scope] no arbitrary product/center isomorphism can move original coordinates or center. -/
def productStatement : Prop :=
  point ≫ lineToBase = 𝟙 (Spec (CommRingCat.of ℂ)) ∧
  ∃ e : base A B P ≅ product,
    e.hom ≫ productToBase = gluedStructureMap ℂ B.baseFan P.baseColimit ∧
    ToricBoundaryStatements.fanTorusInclusion ℂ B.baseFan P.baseColimit ≫ e.hom ≫
      pullback.fst _ _ ≫ pullback.fst _ _ = coordinateTorusEmbedding 0 ∧
    ToricBoundaryStatements.fanTorusInclusion ℂ B.baseFan P.baseColimit ≫ e.hom ≫
      pullback.fst _ _ ≫ pullback.snd _ _ = coordinateTorusEmbedding 1 ∧
    ToricBoundaryStatements.fanTorusInclusion ℂ B.baseFan P.baseColimit ≫ e.hom ≫
      pullback.snd _ _ = coordinateTorusEmbedding 2 ∧
    ∃ q : (centerIdeal A B P).subscheme ≅ Spec (CommRingCat.of ℂ),
      q.hom ≫ productPoint = (centerIdeal A B P).subschemeι ≫ e.hom

/-- [source] Stacks divisors [locator] affine local center ideal forExercise6.2.6(c).
[relation] actual original center ideal restricted to each ORIGINAL affine product-fan chart, in its intrinsic actual section ring.
[status] construction [scope] no unrelated polynomial point ideal substituted. -/
def chartIdeal (C : ConeIndex B.baseFan) : Ideal Γ((chartDiagram ℂ B.baseFan).obj C, ⊤) :=
  ((centerIdeal A B P).comap (chartInclusion ℂ B.baseFan P.baseColimit C)).ideal
    ⟨⊤, isAffineOpen_top _⟩

/-- [source] Stacks divisors [locator] definition-blow-up,lemma-universal-property-blowing-up,lemma-blowing-up-affine; needed forExercise6.2.6(c).
[relation] CONSTRUCTED original blowdown has full actual center-ideal universal property, EVERY actual affine Rees-Proj base change, properness and original-center-complement isomorphism; it preserves C/original torus and target is projective.
[status] statement; unproved [scope] universal quantification over testing schemes/morphisms and all original affine charts fixes FULL scheme structures, not only fan or point-set comparisons. -/
def blowupStatement : Prop :=
  EffectiveCartierIdeals.IsEffectiveCartierIdeal (exceptionalIdeal A B P) ∧
  (∀ (Y : Scheme) (f : Y ⟶ base A B P),
    EffectiveCartierIdeals.IsEffectiveCartierIdeal ((centerIdeal A B P).comap f) →
      ∃! g : Y ⟶ target A B P, g ≫ blowdown A B P = f) ∧
  (∀ C : ConeIndex B.baseFan,
    ∃ e : pullback (blowdown A B P) (chartInclusion ℂ B.baseFan P.baseColimit C) ≅
        AffineBlowup.scheme (chartIdeal A B P C),
      e.hom ≫ AffineBlowup.projection (chartIdeal A B P C) ≫
        ((chartDiagram ℂ B.baseFan).obj C).isoSpec.inv =
          pullback.snd (blowdown A B P) (chartInclusion ℂ B.baseFan P.baseColimit C)) ∧
  IsProper (blowdown A B P) ∧
  IsIso (morphismRestrict (blowdown A B P) (centerIdeal A B P).support.compl) ∧
  blowdown A B P ≫ gluedStructureMap ℂ B.baseFan P.baseColimit =
    gluedStructureMap ℂ B.fan P.targetColimit ∧
  ToricBoundaryStatements.fanTorusInclusion ℂ B.fan P.targetColimit ≫ blowdown A B P =
    ToricBoundaryStatements.fanTorusInclusion ℂ B.baseFan P.baseColimit ∧
  ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ B.fan P.targetColimit)

/-- [source] CLS2011 [locator] ALL original6.1.17/6.2.9 andExercise6.1.7/6.2.6(a),(b),(c) clauses.
[relation] exact original nonprojective threefold, actual generated Cartier divisor, actual printed polytope/normal fan, original proper birational toric phi and ACTUAL original-center blowup of polynomial(P1)^3.
[status] statement; unproved [scope] CLOSED original-source proposition with ALL source/target/product native models, chart descents, geometry, ray Cartier lifts and overlaps OUTPUTS. Finite integer proofs are distinct from these main geometric assertions. -/
def originalInputStatement : Prop :=
  ∃ (A : Data) (M : Models A) (B : Target) (P : Presentation A B),
    sourceStatement A ∧ nonStrictStatement A ∧ polytopeStatement A ∧
    normalFanStatement A M ∧ targetStatement A B ∧
    NonprojectiveThreefoldGeometry.geometricStatement A M P.sourceColimit P.sourceGeometry ∧
    resolutionStatement A B P ∧ productStatement A B P ∧ blowupStatement A B P

end Toric.FullBook.ThreefoldCubeBlowup
