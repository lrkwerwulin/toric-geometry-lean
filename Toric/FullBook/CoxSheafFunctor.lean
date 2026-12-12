module

public import Toric.FullBook.CoxGlobalSheaf

/-! # The global associated-sheaf functor and its statement targets

The functor is required to identify naturally with the fixed affine tilde
functors, with the prescribed face compatibility. Its existence is a target.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements

namespace Toric.FullBook.CoxSheafFunctor

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)
variable (hc : HasColimit (chartDiagram ℂ fan))

/-- [source] CLS2011 [locator] Proposition 5.3.3 and Example 6.0.10.
[relation] a genuine global functor identified naturally with every prescribed local Cox sheaf functor.
[status] definition [scope] all face squares use the section-constrained local comparison maps, excluding arbitrary local isomorphism classes. -/
structure AssociatedFunctor (G : CoxGlobalSheaf.Geometry R hc) (hR : CoxFaceCoherence.RingCoherence R) where
  functor : CoxGradedModules.Data R ⥤ (gluedFanScheme ℂ fan hc).Modules
  preservesZero : functor.PreservesZeroMorphisms
  quasicoherent : ∀ M, (functor.obj M).IsQuasicoherent
  localIso : ∀ C : ConeIndex fan,
    functor ⋙ Scheme.Modules.pullback (CoxGlobalSheaf.inclusion R hc G.comparison C) ≅
      CoxAffineSheaves.affineFunctor R C.val
  localData : ∀ M, CoxFaceCoherence.LocalSheafData R hR M
  compatibility : ∀ (M : CoxGradedModules.Data R) (C E : ConeIndex fan) (hCE : C.val ≤ E.val),
    (Scheme.Modules.pullback (CoxFaceSheaves.affineMap R hCE)).map ((localIso E).hom.app M) ≫
        ((localData M).comparison C E hCE).iso.hom =
      (Scheme.Modules.pullbackComp (CoxFaceSheaves.affineMap R hCE)
        (CoxGlobalSheaf.inclusion R hc G.comparison E)).hom.app (functor.obj M) ≫
      (Scheme.Modules.pullbackCongr (G.commutes C E hCE)).hom.app (functor.obj M) ≫
        (localIso C).hom.app M

variable {G : CoxGlobalSheaf.Geometry R hc} {hR : CoxFaceCoherence.RingCoherence R}

/-- [source] CLS2011 [locator] Proposition 5.3.3.
[relation] every object of the associated-sheaf functor gives a realization with the exact local descent data.
[status] construction [scope] uses the functor's natural chart isomorphisms, not freshly chosen local identifications. -/
def realization (F : AssociatedFunctor R hc G hR) (M : CoxGradedModules.Data R) :
    CoxGlobalSheaf.Realization R hc G hR M (F.localData M) where
  sheaf := F.functor.obj M
  quasicoherent := F.quasicoherent M
  localIso C := (F.localIso C).app M
  compatibility := F.compatibility M

/-- [source] CLS2011 [locator] Proposition 5.3.3 and Example 6.0.10.
[relation] existence of the actual global associated-sheaf functor with its fixed affine comparisons.
[status] statement; unproved [scope] the fan colimit, chart openness and cover remain explicit geometric inputs. -/
def existenceStatement : Prop :=
  CoxRing.NoTorusFactor R → chartOpenImmersionStatement ℂ fan hc → chartCoverStatement ℂ fan hc →
    ∃ (G : CoxGlobalSheaf.Geometry R hc) (hR : CoxFaceCoherence.RingCoherence R),
      Nonempty (AssociatedFunctor R hc G hR)

/-- [source] CLS2011 [locator] Proposition 5.3.6.
[relation] the functor sends finite graded modules to actual coherent global sheaves.
[status] statement; unproved [scope] coherence is the existing locally-Noetherian, finite-type, quasicoherent predicate. -/
def coherenceStatement (F : AssociatedFunctor R hc G hR) (M : CoxGradedModules.Data R) : Prop :=
  chartOpenImmersionStatement ℂ fan hc → chartCoverStatement ℂ fan hc →
    Module.Finite (CoxRing.Ring R) M.carrier →
      CoherentSheaves.IsCoherent (gluedFanScheme ℂ fan hc) (F.functor.obj M)

/-- [source] CLS2011 [locator] Proposition 5.3.9(a).
[relation] every actual quasicoherent sheaf is isomorphic to the image of a graded Cox module under the same global functor.
[status] statement; unproved [scope] this is essential surjectivity of the fixed associated-sheaf functor, not an existential change of functor. -/
def quasicoherentSurjectivityStatement (F : AssociatedFunctor R hc G hR)
    (E : (gluedFanScheme ℂ fan hc).Modules) : Prop :=
  chartOpenImmersionStatement ℂ fan hc → chartCoverStatement ℂ fan hc →
    E.IsQuasicoherent → ∃ M : CoxGradedModules.Data R, Nonempty (F.functor.obj M ≅ E)

/-- [source] CLS2011 [locator] Proposition 5.3.9(b).
[relation] every coherent sheaf has a finite graded-module representative for the fixed functor.
[status] statement; unproved [scope] finiteness applies to the actual underlying module over the original Cox polynomial ring. -/
def coherentSurjectivityStatement (F : AssociatedFunctor R hc G hR)
    (E : (gluedFanScheme ℂ fan hc).Modules) : Prop :=
  chartOpenImmersionStatement ℂ fan hc → chartCoverStatement ℂ fan hc →
    CoherentSheaves.IsCoherent (gluedFanScheme ℂ fan hc) E →
      ∃ M : CoxGradedModules.Data R, Module.Finite (CoxRing.Ring R) M.carrier ∧ Nonempty (F.functor.obj M ≅ E)

/-- [source] CLS2011 [locator] Example 6.0.10.
[relation] the actual global associated-sheaf functor preserves short exact complexes of graded modules.
[status] statement; unproved [scope] the source exactness is exactness of the actual underlying S-module complex. -/
def shortExactStatement (F : AssociatedFunctor R hc G hR)
    (S : ShortComplex (CoxGradedModules.Data R)) : Prop :=
  letI := F.preservesZero
  chartOpenImmersionStatement ℂ fan hc → chartCoverStatement ℂ fan hc →
    CoxGradedModules.IsShortExact S → (S.map F.functor).ShortExact

/-- [source] CLS2011 [locator] Proposition 5.3.10.
[relation] the entire kth power of the actual irrelevant ideal annihilates the module.
[status] definition [scope] quantifies over all ideal elements and all module elements, not one selected monomial. -/
def killedByIrrelevantPower (M : CoxGradedModules.Data R) (k : ℕ) : Prop :=
  ∀ b ∈ CoxRing.irrelevantIdeal R ^ k, ∀ m : M.carrier, b • m = 0

/-- [source] CLS2011 [locator] Proposition 5.3.10, sufficiently large powers.
[relation] all powers beyond one common bound annihilate the entire module.
[status] definition [scope] the bound is uniform in both the ideal element and the module element. -/
def eventuallyKilled (M : CoxGradedModules.Data R) : Prop :=
  ∃ N : ℕ, ∀ k : ℕ, N ≤ k → killedByIrrelevantPower R M k

/-- [source] CLS2011 [locator] Proposition 5.3.10.
[relation] on a smooth fan, vanishing of the associated global sheaf is equivalent to eventual annihilation by the irrelevant ideal.
[status] statement; unproved [scope] retains smoothness, finite generation, and the actual global associated functor. -/
def smoothVanishingCriterionStatement (F : AssociatedFunctor R hc G hR)
    (M : CoxGradedModules.Data R) : Prop :=
  CoxRing.NoTorusFactor R → chartOpenImmersionStatement ℂ fan hc → chartCoverStatement ℂ fan hc →
    IsSmooth fan → Module.Finite (CoxRing.Ring R) M.carrier →
      (IsZero (F.functor.obj M) ↔ eventuallyKilled R M)

end Toric.FullBook.CoxSheafFunctor
