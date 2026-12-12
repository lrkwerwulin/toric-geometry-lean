module

public import Toric.FullBook.CoxFaceRestrictions
public import Toric.FullBook.PullbackSectionSheaves

/-! # Face localization and the specified affine-sheaf pullback comparison

The comparison is constrained on every global numerator section by the
actual pullback adjunction unit and the actual homogeneous restriction map.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ConeMorphismStatements

namespace Toric.FullBook.CoxFaceSheaves

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)

/-- [source] CLS2011 [locator] affine module in Proposition 5.3.3.
[relation] the actual degree-zero localized module, bundled over its own chart ring.
[status] construction [scope] its underlying type is the previously constructed homogeneous fraction submodule. -/
abbrev localModule (σ : Cone n) (M : CoxGradedModules.Data R) : ModuleCat (CoxAffineSheaves.ChartRing R σ) :=
  ModuleCat.of (CoxAffineSheaves.ChartRing R σ) (CoxAffineSheaves.ChartModule R σ M)

/-- [source] CLS2011 [locator] module face map in Proposition 5.3.3.
[relation] the actual homogeneous restriction as a linear morphism after scalar restriction by the actual face ring map.
[status] construction [scope] the ring homomorphism defining scalar restriction is explicit. -/
def moduleMorphism {τ σ : Cone n} (h : τ ≤ σ) (M : CoxGradedModules.Data R) :
    localModule R σ M ⟶ (ModuleCat.restrictScalars (CoxFaceRestrictions.ringMap R h)).obj (localModule R τ M) := by
  letI : Module (CoxAffineSheaves.ChartRing R σ) (CoxAffineSheaves.ChartModule R τ M) :=
    Module.compHom _ (CoxFaceRestrictions.ringMap R h)
  exact ModuleCat.ofHom {
    toFun := CoxFaceRestrictions.moduleMap R h M
    map_add' := (CoxFaceRestrictions.moduleMap R h M).map_add
    map_smul' := map_smulₛₗ (CoxFaceRestrictions.moduleMap R h M) }

/-- [source] CLS2011 [locator] affine scheme face map in Lemma 5.3.2.
[relation] the actual contravariant spectrum map induced by the constructed degree-zero ring restriction.
[status] construction [scope] its identification with the fan's semigroup-chart map is separately stated. -/
def affineMap {τ σ : Cone n} (h : τ ≤ σ) :
    Spec (CommRingCat.of (CoxAffineSheaves.ChartRing R τ)) ⟶
      Spec (CommRingCat.of (CoxAffineSheaves.ChartRing R σ)) :=
  Spec.map (CommRingCat.ofHom (CoxFaceRestrictions.ringMap R h))

/-- [source] CLS2011 [locator] module localization in the proof of Proposition 5.3.3.
[relation] the specified face module is the localization at the specified supporting character, along the constructed module map.
[status] statement; unproved [scope] the target module uses scalar restriction by the actual face ring homomorphism. -/
def moduleLocalizationStatement {C D : ConeIndex fan} (h : C.val ≤ D.val)
    (eD : CoxChartComparison.Comparison R D) (u : dualSemigroup D.val)
    (M : CoxGradedModules.Data R) : Prop :=
  C.val = supportingFace D.val u →
    IsLocalizedModule (Submonoid.powers (eD.ringEquiv (chi (k := ℂ) u)))
      (moduleMorphism R h M).hom

/-- [source] CLS2011 [locator] affine sheaf construction in Proposition 5.3.3.
[relation] a homogeneous fraction determines its actual global section of the affine associated sheaf.
[status] construction [scope] this is the canonical tilde numerator map, not an arbitrarily chosen sections isomorphism. -/
def numeratorSection (σ : Cone n) (M : CoxGradedModules.Data R) (m : localModule R σ M) :
    Γ(CoxAffineSheaves.associated R σ M, ⊤) := by
  change Γ(tilde (R := CommRingCat.of (CoxAffineSheaves.ChartRing R σ)) (localModule R σ M), ⊤)
  exact tilde.toOpen (R := CommRingCat.of (CoxAffineSheaves.ChartRing R σ)) (localModule R σ M) ⊤ m

/-- [source] CLS2011 [locator] patching the local sheaves in Proposition 5.3.3.
[relation] the affine pullback comparison is required to commute with every canonical numerator section and the actual module face map.
[status] definition [scope] existence is not assumed; this constraint excludes unrelated sheaf isomorphisms. -/
structure PullbackComparison {τ σ : Cone n} (h : τ ≤ σ) (M : CoxGradedModules.Data R) where
  iso : (Scheme.Modules.pullback (affineMap R h)).obj (CoxAffineSheaves.associated R σ M) ≅
    CoxAffineSheaves.associated R τ M
  section_formula : ∀ m : localModule R σ M,
    iso.hom.app ⊤
      (PullbackSectionSheaves.globalPullbackMap (affineMap R h) (CoxAffineSheaves.associated R σ M)
        (numeratorSection R σ M m)) =
      numeratorSection R τ M (CoxFaceRestrictions.moduleMap R h M m)

/-- [source] CLS2011 [locator] local patching assertion in Proposition 5.3.3.
[relation] the specified affine pullback comparison exists for every face inclusion in the fan.
[status] statement; unproved [scope] retains the no-torus-factor context; compatibility for chains of faces and global descent remain further obligations. -/
def pullbackComparisonStatement {C D : ConeIndex fan} (h : C.val ≤ D.val)
    (M : CoxGradedModules.Data R) : Prop :=
  CoxRing.NoTorusFactor R → Nonempty (PullbackComparison R h M)

end Toric.FullBook.CoxFaceSheaves
