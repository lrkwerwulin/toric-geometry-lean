module

public import Toric.FullBook.VectorBundlePullback
public import Toric.FullBook.LineBundlePicard

/-!
# Module-sheaf and geometric pullback comparison

The map on sections is the unit of the actual pullback/pushforward
adjunction. The comparison statement fixes its action on every open and
on global sections after the canonical top-open isomorphism.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace Toric.FullBook.PullbackSectionSheaves

open AlgebraicVectorBundles

variable {X Z : Scheme} (f : Z ⟶ X) (F : X.Modules)

/-- [source] CLS2011; StacksProject [locator] Definition 6.0.26 and the general sheaf-pullback discussion; sheaves.tex, pullback of modules.
[relation] the actual adjunction unit maps a section on U to a section of f-star F on f inverse U.
[status] construction [scope] the target is the existing Mathlib module-sheaf pullback, not a chosen sheaf with a similar name. -/
def pullbackMap (U : X.Opens) :
    Γ(F, U) →+ Γ((Scheme.Modules.pullback f).obj F, f ⁻¹ᵁ U) :=
  (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app U).hom

/-- [source] CLS2011 [locator] natural map on sections following Definition 6.0.26.
[relation] the actual pullback map is semilinear for the actual regular-function pullback.
[status] proved [scope] scalars on U are mapped by f.app U to scalars on f inverse U. -/
theorem pullbackMap_smul (U : X.Opens) (a : Γ(X, U)) (s : Γ(F, U)) :
    pullbackMap f F U (a • s) = (f.app U a) • pullbackMap f F U s :=
  Scheme.Modules.Hom.app_smul ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F) a s

/-- [source] CLS2011 [locator] sheaf-pullback discussion after Example 6.0.27.
[relation] restricting a pulled section agrees with pulling its restriction.
[status] proved [scope] all maps are the actual presheaf restrictions; both base opens are arbitrary. -/
theorem pullbackMap_naturality {U V : X.Opens} (h : V ≤ U) (s : Γ(F, U)) :
    ((Scheme.Modules.pullback f).obj F).presheaf.map
      ((Opens.map f.base).map (homOfLE h)).op (pullbackMap f F U s) =
        pullbackMap f F V (F.presheaf.map (homOfLE h).op s) := by
  let η := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F
  exact (congrArg (fun q : Γ(F, U) ⟶
      Γ((Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj F), V) => q s)
    (η.mapPresheaf.naturality (homOfLE h).op)).symm

/-- [source] CLS2011 [locator] global f-star map following Definition 6.0.26.
[relation] actual additive pullback map on global module-sheaf sections.
[status] construction [scope] restriction from f inverse top to top is canonical. -/
def globalPullbackMap : Γ(F, ⊤) →+ Γ((Scheme.Modules.pullback f).obj F, ⊤) :=
  (((Scheme.Modules.pullback f).obj F).presheaf.map
    (homOfLE (show (⊤ : Z.Opens) ≤ f ⁻¹ᵁ ⊤ from by simp)).op).hom.comp
      (pullbackMap f F ⊤)

/-- [source] CLS2011; StacksProject [locator] Definition 6.0.26; modules.tex, lemma-pullback-locally-free.
[relation] actual module-sheaf pullback preserves the specified finite local rank.
[status] statement; unproved [scope] the rank is fixed, not merely the existence of some local free presentation. -/
def rankPreservationStatement (r : ℕ) : Prop :=
  SheafFoundations.LocallyFreeRank X F r →
    SheafFoundations.LocallyFreeRank Z ((Scheme.Modules.pullback f).obj F) r

/-- [source] StacksProject [locator] sheaves.tex, lemma-push-pull-composition-modules.
[relation] the composite of two actual pullback functors is naturally isomorphic to pullback along the composite morphism.
[status] construction [scope] reuses the canonical Mathlib coherence isomorphism. -/
def compositionIso {W : Scheme} (g : X ⟶ W) :
    Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f ≅ Scheme.Modules.pullback (f ≫ g) :=
  Scheme.Modules.pullbackComp f g

variable {I : Type} {r : ℕ} {D : TransitionMatrices.Data X I r} {B : Bundle X D}

/-- [source] CLS2011 [locator] the sheaf-of-sections interpretation in Definition 6.0.26.
[relation] transport a module-sheaf section to the actual geometric section on the same open.
[status] construction [scope] the map is the specified frame-compatible section-sheaf identification. -/
def geometricSection (S : SectionSheaf X D B) (U : X.Opens) (s : Γ(S.moduleSheaf, U)) :
    Over.mk U.ι ⟶ Over.mk B.projection := S.toSections.hom.app (op U) s

/-- [source] CLS2011 [locator] global sections as morphisms from X after Definition 6.0.26.
[relation] the top-open presentation of a section gives a section whose domain is X itself.
[status] construction [scope] transport uses the actual canonical top-open isomorphism. -/
def globalGeometricSection (S : SectionSheaf X D B) (s : Γ(S.moduleSheaf, ⊤)) :
    VectorBundlePullback.GlobalSection B.projection :=
  Over.homMk ((Scheme.topIso X).inv ≫ (geometricSection S ⊤ s).left) (by
    have hs : (geometricSection S ⊤ s).left ≫ B.projection = (⊤ : X.Opens).ι := Over.w _
    change (Scheme.topIso X).inv ≫ (geometricSection S ⊤ s).left ≫ B.projection = 𝟙 X
    rw [hs]
    exact (Scheme.topIso X).inv_hom_id)

/-- [source] CLS2011; StacksProject [locator] Definition 6.0.26; sheaves.tex, module pullback adjunction.
[relation] the actual module-sheaf pullback identifies with the frame-induced section sheaf of the actual geometric pullback.
[status] statement; unproved [scope] fixes the comparison on every open and on global sections, so an arbitrary sheaf isomorphism cannot replace the prescribed pullback map. -/
def comparisonStatement (S : SectionSheaf X D B) (P : VectorBundlePullback.Realization B f)
    (T : SectionSheaf Z P.data P.bundle) : Prop :=
  ∃ e : (Scheme.Modules.pullback f).obj S.moduleSheaf ≅ T.moduleSheaf,
    (∀ (U : X.Opens) (s : Γ(S.moduleSheaf, U)),
      (geometricSection T (f ⁻¹ᵁ U)
        (e.hom.app (f ⁻¹ᵁ U) (pullbackMap f S.moduleSheaf U s))).left ≫ P.totalIso.hom =
          (VectorBundlePullback.pullOpen B.projection f U (geometricSection S U s)).left) ∧
    (∀ s : Γ(S.moduleSheaf, ⊤),
      (globalGeometricSection T (e.hom.app ⊤ (globalPullbackMap f S.moduleSheaf s))).left ≫
        P.totalIso.hom =
          (VectorBundlePullback.pullGlobal B.projection f (globalGeometricSection S s)).left)

end Toric.FullBook.PullbackSectionSheaves
