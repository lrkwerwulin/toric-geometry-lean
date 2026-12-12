module

public import Toric.FullBook.SumihiroInvariantOpens
public import Toric.FullBook.ToricAmbientVarieties
public import Toric.FullBook.FanTorusAction

/-! # Corollary 3.1.8: reconstruct a fan from an actual original torus embedding -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements

namespace Toric.FullBook.NormalTorusEmbeddings

variable {n : ℕ} {X : Scheme} (b : X ⟶ Spec (CommRingCat.of ℂ))
  (A : TorusSchemeActions.Data (n := n) b)

/-- [source] CLS2011 [locator] actual toric variety with torusT_N inCorollary3.1.8.
[relation] actual SAME-C dense open embedding of the ORIGINAL Laurent torus whose multiplication extends to the SAME joint regular action, tested on EVERY scheme.
[status] structure definition [scope] exactly source torus-embedding data; no fan, desired invariant affine neighborhood, character-chart presentation or reconstruction isomorphism is a field. -/
structure Embedding where
  inclusion : ToricBoundaryStatements.torusScheme ℂ n ⟶ X
  over : inclusion ≫ b = RegularTorusPoints.base n
  openImmersion : IsOpenImmersion inclusion
  dense : DenseRange inclusion
  multiplication : ∀ (S : Scheme) (c : S ⟶ Spec (CommRingCat.of ℂ))
      (t u : Torus Γ(S, ⊤) n),
    TorusSchemeActions.actSelf b A.toMap t (RegularTorusPoints.point c u ≫ inclusion) =
      RegularTorusPoints.point c (t*u) ≫ inclusion

/-- [source] CLS2011 [locator] Definition3.1.1, native complex-scheme formulation.
[relation] actual finite-type integral complex scheme, original dense open Laurent torus and actual joint action extending its multiplication.
[status] structure definition [scope] normality and separatedness are NOT imposed by this source definition; no fan/projectivity/smoothness or desired affine invariant cover is a field. Classical ringed-variety/scheme comparison is separate. -/
structure ToricVariety (n : ℕ) where
  scheme : Scheme
  base : scheme ⟶ Spec (CommRingCat.of ℂ)
  integral : IsIntegral scheme
  locallyFiniteType : LocallyOfFiniteType base
  quasiCompact : QuasiCompact base
  action : TorusSchemeActions.Data (n := n) base
  torus : Embedding base action

/-- [source] CLS2011 [locator] toric-variety isomorphism inCorollary3.1.8.
[relation] specified original complex scheme iso intertwines SAME joint regular actions on ALL test schemes and EVERY original regular torus parameter.
[status] definition [scope] complex base equality retained explicitly; stronger than an arbitrary scheme iso or GL change of torus. -/
def JointEquivariant (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram ℂ fan))
    (e : X ≅ gluedFanScheme ℂ fan h)
    (he : e.hom ≫ gluedStructureMap ℂ fan h = b)
    (B : TorusSchemeActions.Data (n := n) (gluedStructureMap ℂ fan h)) : Prop :=
  ∀ (S : Scheme) (c : S ⟶ Spec (CommRingCat.of ℂ))
    (t : Torus Γ(S, ⊤) n) (x : S ⟶ X) (hx : x ≫ b = c),
    A.toMap.act c t x hx ≫ e.hom =
      B.toMap.act c t (x ≫ e.hom) (by rw [Category.assoc,he]; exact hx)

/-- [source] CLS2011 [locator] FULLCorollary3.1.8, with original torus retained.
[relation] actual finite-type normal separated torus embedding has a native finite rational fan in the SAME N, actual original chart colimit/geometry and SAME-C/original-torus/joint-action-preserving isomorphism.
[status] statement; unproved [scope] source torus embedding and normal/finite-type/separated properties only are inputs. Fan/colimit/geometry/joint target action/isomorphism/invariant affine neighborhoods all OUTPUTS; no chosen successful source model or abstractly changed torus. -/
def originalInputStatement (j : Embedding b A) : Prop :=
  LocallyOfFiniteType b → QuasiCompact b → IsSeparated b →
    CoherentSheaves.IsNormalScheme X →
    SumihiroInvariantOpens.originalInputStatement b A ∧
    ∃ (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram ℂ fan)),
      ToricAmbientVarieties.Geometry fan h ∧
      ∃ e : X ≅ gluedFanScheme ℂ fan h,
        ∃ he : e.hom ≫ gluedStructureMap ℂ fan h = b,
          j.inclusion ≫ e.hom = ToricBoundaryStatements.fanTorusInclusion ℂ fan h ∧
          ∃ B : TorusSchemeActions.Data (n := n) (gluedStructureMap ℂ fan h),
            (∀ t : Torus ℂ n,
              TorusSchemeActions.translation (gluedStructureMap ℂ fan h) B t =
                FanTorusAction.translation fan h t) ∧
            JointEquivariant b A fan h e he B

end Toric.FullBook.NormalTorusEmbeddings
