module

public import Toric.FullBook.CoxFaceSheaves

/-! # Coherence conditions for the actual Cox face restrictions

The maps appearing in these conditions are fixed by their fraction
construction. Existence of the coherence proofs is separately stated.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements

namespace Toric.FullBook.CoxFaceCoherence

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)

/-- [source] CLS2011 [locator] Lemma 5.3.2 and the patching in Proposition 5.3.3.
[relation] identity and composition laws for the constructed degree-zero ring restriction maps.
[status] definition [scope] no maps are supplied as fields; the actual fraction maps are fixed. -/
structure RingCoherence : Prop where
  identity : ∀ C : ConeIndex fan, CoxFaceRestrictions.ringMap R (le_refl C.val) = RingHom.id _
  composition : ∀ (A B C : ConeIndex fan) (hAB : A.val ≤ B.val) (hBC : B.val ≤ C.val),
    (CoxFaceRestrictions.ringMap R hAB).comp (CoxFaceRestrictions.ringMap R hBC) =
      CoxFaceRestrictions.ringMap R (hAB.trans hBC)

/-- [source] CLS2011 [locator] restriction maps in the proof of Proposition 5.3.3.
[relation] the actual degree-zero ring maps obey their presheaf laws.
[status] statement; unproved [scope] for the fixed ray enumeration and all inclusions of fan cones. -/
def ringCoherenceStatement : Prop := RingCoherence R

/-- [source] CLS2011 [locator] Proposition 5.3.3, induced maps of local modules.
[relation] the previously constructed degree-preserving morphism on a fixed localized degree-zero component.
[status] construction [scope] uses the same chart module and the same numerator map as the associated-sheaf construction. -/
def chartModuleMap (C : ConeIndex fan) {M N : CoxGradedModules.Data R} (g : M ⟶ N) :
    CoxAffineSheaves.ChartModule R C.val M →ₗ[CoxAffineSheaves.ChartRing R C.val]
      CoxAffineSheaves.ChartModule R C.val N :=
  CoxLocalization.componentMap R (CoxRing.complementMonomial R C.val)
    (CoxGrading.complementDegree R C.val) (CoxGrading.complement_homogeneous R C.val) g 0

/-- [source] CLS2011 [locator] Proposition 5.3.3 and Example 6.0.10.
[relation] identity, composition and naturality of the actual local module restrictions.
[status] definition [scope] every occurrence uses the fixed fraction map, not an independently chosen compatible function. -/
structure ModuleCoherence : Prop where
  identity : ∀ (C : ConeIndex fan) (M : CoxGradedModules.Data R)
    (z : CoxAffineSheaves.ChartModule R C.val M),
      CoxFaceRestrictions.moduleMap R (le_refl C.val) M z = z
  composition : ∀ (A B C : ConeIndex fan) (hAB : A.val ≤ B.val) (hBC : B.val ≤ C.val)
    (M : CoxGradedModules.Data R) (z : CoxAffineSheaves.ChartModule R C.val M),
      CoxFaceRestrictions.moduleMap R hAB M (CoxFaceRestrictions.moduleMap R hBC M z) =
        CoxFaceRestrictions.moduleMap R (hAB.trans hBC) M z
  naturality : ∀ (C D : ConeIndex fan) (hCD : C.val ≤ D.val)
    (M N : CoxGradedModules.Data R) (g : M ⟶ N) (z : CoxAffineSheaves.ChartModule R D.val M),
      CoxFaceRestrictions.moduleMap R hCD N (chartModuleMap R D g z) =
        chartModuleMap R C g (CoxFaceRestrictions.moduleMap R hCD M z)

/-- [source] CLS2011 [locator] Proposition 5.3.3 and Example 6.0.10.
[relation] the fixed local module maps obey their presheaf and graded-morphism naturality laws.
[status] statement; unproved [scope] arbitrary graded modules, without finite-generation assumptions. -/
def moduleCoherenceStatement : Prop := ModuleCoherence R

/-- [source] CLS2011 [locator] affine face-map identities used in Proposition 5.3.3.
[relation] identity for the actual Spec face map follows from the ring-map identity.
[status] proved [scope] the ring coherence proof is an explicit parameter, with a separate existence target. -/
theorem affineMap_identity (hR : RingCoherence R) (C : ConeIndex fan) :
    CoxFaceSheaves.affineMap R (le_refl C.val) = 𝟙 _ := by
  unfold CoxFaceSheaves.affineMap
  rw [hR.identity C]
  change Spec.map (𝟙 _) = _
  simp

/-- [source] CLS2011 [locator] affine face-map composition used in Proposition 5.3.3.
[relation] composition of the actual Spec maps follows contravariantly from ring-map composition.
[status] proved [scope] no new affine maps are chosen. -/
theorem affineMap_composition (hR : RingCoherence R) (A B C : ConeIndex fan)
    (hAB : A.val ≤ B.val) (hBC : B.val ≤ C.val) :
    CoxFaceSheaves.affineMap R hAB ≫ CoxFaceSheaves.affineMap R hBC =
      CoxFaceSheaves.affineMap R (hAB.trans hBC) := by
  unfold CoxFaceSheaves.affineMap
  rw [← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
    ((CoxFaceRestrictions.ringMap R hAB).comp (CoxFaceRestrictions.ringMap R hBC))) = _
  rw [hR.composition A B C hAB hBC]

/-- [source] CLS2011 [locator] the affine chart diagram behind Proposition 5.3.3.
[relation] the actual degree-zero spectra form a functor once their stated ring coherence laws are supplied.
[status] construction [scope] the object and arrow maps are the already constructed spectra and Spec maps. -/
def affineDiagram (hR : RingCoherence R) : ConeIndex fan ⥤ Scheme where
  obj C := Spec (CommRingCat.of (CoxAffineSheaves.ChartRing R C.val))
  map h := CoxFaceSheaves.affineMap R (leOfHom h)
  map_id C := affineMap_identity R hR C
  map_comp {A B C} f g := (affineMap_composition R hR A B C (leOfHom f) (leOfHom g)).symm

/-- [source] CLS2011 [locator] patching the affine associated sheaves in Proposition 5.3.3.
[relation] specified pullback comparison isomorphisms obey the identity and triple-overlap cocycle laws.
[status] definition [scope] each isomorphism is already constrained on every numerator section; the standard pullback coherence isomorphisms appear explicitly. -/
structure LocalSheafData (hR : RingCoherence R) (M : CoxGradedModules.Data R) where
  comparison : ∀ (C D : ConeIndex fan) (hCD : C.val ≤ D.val),
    CoxFaceSheaves.PullbackComparison R hCD M
  identity : ∀ C : ConeIndex fan,
    (comparison C C (le_refl C.val)).iso.hom =
      (Scheme.Modules.pullbackCongr (affineMap_identity R hR C)).hom.app
          (CoxAffineSheaves.associated R C.val M) ≫
        (Scheme.Modules.pullbackId _).hom.app (CoxAffineSheaves.associated R C.val M)
  composition : ∀ (A B C : ConeIndex fan) (hAB : A.val ≤ B.val) (hBC : B.val ≤ C.val),
    (Scheme.Modules.pullback (CoxFaceSheaves.affineMap R hAB)).map
        (comparison B C hBC).iso.hom ≫ (comparison A B hAB).iso.hom =
      (Scheme.Modules.pullbackComp (CoxFaceSheaves.affineMap R hAB)
        (CoxFaceSheaves.affineMap R hBC)).hom.app (CoxAffineSheaves.associated R C.val M) ≫
      (Scheme.Modules.pullbackCongr (affineMap_composition R hR A B C hAB hBC)).hom.app
        (CoxAffineSheaves.associated R C.val M) ≫ (comparison A C (hAB.trans hBC)).iso.hom

/-- [source] CLS2011 [locator] the local patching step in Proposition 5.3.3.
[relation] the section-compatible affine pullback isomorphisms can be chosen with all coherence laws.
[status] statement; unproved [scope] the existence of coherent ring restrictions is separately recorded. -/
def localSheafDataStatement (hR : RingCoherence R) (M : CoxGradedModules.Data R) : Prop :=
  CoxRing.NoTorusFactor R → Nonempty (LocalSheafData R hR M)

end Toric.FullBook.CoxFaceCoherence
