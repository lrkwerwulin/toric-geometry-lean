module

public import Toric.FullBook.CoxFaceCoherence

/-! # Global Cox module sheaves with specified chart compatibility

This records the global object, not merely a list of local isomorphism
classes. The compatibility square for every face inclusion is part of the
realization, and all input existence claims remain explicit targets.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements

namespace Toric.FullBook.CoxGlobalSheaf

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)

/-- [source] CLS2011 [locator] equation (5.3.1), affine chart comparison.
[relation] the actual Spec isomorphism contravariantly induced by the specified ring comparison.
[status] construction [scope] its source is the degree-zero spectrum and its target is the existing semigroup fan chart. -/
def chartIso (C : ConeIndex fan) (e : CoxChartComparison.Comparison R C) :
    Spec (CommRingCat.of (CoxAffineSheaves.ChartRing R C.val)) ≅ (chartDiagram ℂ fan).obj C :=
  Scheme.Spec.mapIso e.ringEquiv.toCommRingCatIso.op

variable (hc : HasColimit (chartDiagram ℂ fan))

/-- [source] CLS2011 [locator] affine charts in Proposition 5.3.3.
[relation] the actual map of the degree-zero chart into the fixed fan colimit scheme.
[status] construction [scope] composes the specified Spec isomorphism with the canonical colimit leg. -/
def inclusion (e : ∀ C : ConeIndex fan, CoxChartComparison.Comparison R C) (C : ConeIndex fan) :
    Spec (CommRingCat.of (CoxAffineSheaves.ChartRing R C.val)) ⟶ gluedFanScheme ℂ fan hc :=
  (chartIso R C (e C)).hom ≫ chartInclusion ℂ fan hc C

/-- [source] CLS2011 [locator] Lemma 5.3.2 and Proposition 5.3.3.
[relation] a family of the specified chart comparisons compatible with every actual face map into the fan scheme.
[status] definition [scope] this contains no sheaf or sheaf-existence assumption. -/
structure Geometry where
  comparison : ∀ C : ConeIndex fan, CoxChartComparison.Comparison R C
  commutes : ∀ (C D : ConeIndex fan) (hCD : C.val ≤ D.val),
    CoxFaceSheaves.affineMap R hCD ≫ inclusion R hc comparison D = inclusion R hc comparison C

/-- [source] CLS2011 [locator] equation (5.3.1) and Lemma 5.3.2.
[relation] the canonical chart comparison family can be chosen compatibly with the fan colimit maps.
[status] statement; unproved [scope] the no-torus-factor assumption is retained. -/
def geometryStatement : Prop := CoxRing.NoTorusFactor R → Nonempty (Geometry R hc)

/-- [source] CLS2011 [locator] open affine cover used in Proposition 5.3.3.
[relation] the specified chart maps are open immersions once the original fan chart openness is supplied.
[status] proved [scope] the original chart-open-immersion theorem remains an explicit independent premise. -/
theorem inclusion_isOpenImmersion (G : Geometry R hc)
    (ho : chartOpenImmersionStatement ℂ fan hc) (C : ConeIndex fan) :
    IsOpenImmersion (inclusion R hc G.comparison C) := by
  letI := ho C
  unfold inclusion
  infer_instance

/-- [source] CLS2011 [locator] the sheaf of a graded module, Proposition 5.3.3.
[relation] an actual quasicoherent sheaf with its prescribed chart isomorphisms and every face-compatibility square.
[status] definition [scope] arbitrary unrelated local trivializations are excluded by the compatibility equations. -/
structure Realization (G : Geometry R hc) (hR : CoxFaceCoherence.RingCoherence R)
    (M : CoxGradedModules.Data R) (D : CoxFaceCoherence.LocalSheafData R hR M) where
  sheaf : (gluedFanScheme ℂ fan hc).Modules
  quasicoherent : sheaf.IsQuasicoherent
  localIso : ∀ C : ConeIndex fan,
    (Scheme.Modules.pullback (inclusion R hc G.comparison C)).obj sheaf ≅ CoxAffineSheaves.associated R C.val M
  compatibility : ∀ (C E : ConeIndex fan) (hCE : C.val ≤ E.val),
    (Scheme.Modules.pullback (CoxFaceSheaves.affineMap R hCE)).map (localIso E).hom ≫
        (D.comparison C E hCE).iso.hom =
      (Scheme.Modules.pullbackComp (CoxFaceSheaves.affineMap R hCE)
        (inclusion R hc G.comparison E)).hom.app sheaf ≫
      (Scheme.Modules.pullbackCongr (G.commutes C E hCE)).hom.app sheaf ≫ (localIso C).hom

/-- [source] CLS2011 [locator] Proposition 5.3.3, global gluing assertion.
[relation] any coherent system of the specified local Cox sheaves descends to an actual quasicoherent sheaf on the fixed fan scheme.
[status] statement; unproved [scope] chart openness and coverage are explicit geometric premises; the transition maps are fixed in the Realization type. -/
def realizationStatement (G : Geometry R hc) (hR : CoxFaceCoherence.RingCoherence R)
    (M : CoxGradedModules.Data R) (D : CoxFaceCoherence.LocalSheafData R hR M) : Prop :=
  chartOpenImmersionStatement ℂ fan hc → chartCoverStatement ℂ fan hc → Nonempty (Realization R hc G hR M D)

/-- [source] CLS2011 [locator] uniqueness of sheaf gluing used in Proposition 5.3.3.
[relation] two realizations have a unique module-sheaf isomorphism commuting with all prescribed chart identifications.
[status] statement; unproved [scope] uniqueness refers to the same transition data, not just to local isomorphism classes. -/
def uniquenessStatement (G : Geometry R hc) (hR : CoxFaceCoherence.RingCoherence R)
    (M : CoxGradedModules.Data R) (D : CoxFaceCoherence.LocalSheafData R hR M)
    (A B : Realization R hc G hR M D) : Prop :=
  chartOpenImmersionStatement ℂ fan hc → chartCoverStatement ℂ fan hc →
    ∃! e : A.sheaf ≅ B.sheaf, ∀ C : ConeIndex fan,
      (Scheme.Modules.pullback (inclusion R hc G.comparison C)).map e.hom ≫ (B.localIso C).hom =
        (A.localIso C).hom

/-- [source] CLS2011 [locator] Proposition 5.3.3.
[relation] the complete global construction target including canonical chart geometry, coherent local comparisons and the descended sheaf.
[status] statement; unproved [scope] does not assume the desired global sheaf in its premises; the separate fan-colimit, openness and coverage obligations remain visible. -/
def globalConstructionStatement : Prop :=
  CoxRing.NoTorusFactor R → chartOpenImmersionStatement ℂ fan hc → chartCoverStatement ℂ fan hc →
    ∃ (G : Geometry R hc) (hR : CoxFaceCoherence.RingCoherence R),
      ∀ M : CoxGradedModules.Data R, ∃ D : CoxFaceCoherence.LocalSheafData R hR M,
        Nonempty (Realization R hc G hR M D)

/-- [source] CLS2011 [locator] Proposition 5.3.6.
[relation] the globally realized sheaf of a finite graded Cox module is coherent.
[status] statement; unproved [scope] uses the actual global sheaf and module-finiteness predicate, with the cover premises retained. -/
def coherenceStatement (G : Geometry R hc) (hR : CoxFaceCoherence.RingCoherence R)
    (M : CoxGradedModules.Data R) (D : CoxFaceCoherence.LocalSheafData R hR M)
    (A : Realization R hc G hR M D) : Prop :=
  chartOpenImmersionStatement ℂ fan hc → chartCoverStatement ℂ fan hc →
    Module.Finite (CoxRing.Ring R) M.carrier →
      CoherentSheaves.IsCoherent (gluedFanScheme ℂ fan hc) A.sheaf

end Toric.FullBook.CoxGlobalSheaf
