module
public import Toric.SmoothChartDifferentialStatements
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000

/-!
# Actual global relative differentials and exterior-form sheaves

For an arbitrary scheme morphism f : X -> Y, this file constructs the actual
inverse-image presheaf f_p O_Y by left Kan extension, transposes the existing
scheme structure map, forms objectwise relative Kahler differentials, and
sheafifies over O_X. This is the Stacks 008K / 08TP construction of Omega_{X/Y};
the presheaf f_p O_Y is not falsely identified with the inverse-image sheaf.

The universal derivation, its descent map, and the affine comparison morphism
are actual maps. Exterior powers are constructed objectwise with actual
semilinear restriction maps, proved identity/composition/naturality laws,
and actual sheafification. The affine comparison for exterior forms is also
an actual specified morphism, not an unspecified isomorphism input.

Nine substantive targets remain unproved: the specified universal property,
three affine comparison isomorphisms, differential/exterior quasi-coherence,
smooth local freeness and fixed-rank frames, and the rank-one top-form property.
All smooth hypotheses are explicit. Only a smooth morphism of fixed relative
dimension is assigned a relative canonical sheaf; ordinary top Kahler forms
on singular schemes are not identified with reflexive canonical forms.

The final cone comparison maps connect the earlier actual affine toric modules
to these global constructions. No global toric boundary/canonical identification,
anticanonical divisor theorem, Fano assertion, or SYZ duality is inferred here.
-/

@[expose] public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry

namespace Toric.GlobalDifferentialStatements

universe u
variable {X Y : Scheme.{u}}

/-- The actual inverse-image presheaf of the target structure sheaf.

[source] Stacks008C
[locator] Section 6.21, Lemma 6.21.3 and the inverse-image definition following Lemma 6.21.4.
[relation] presheaf_inverse_image_implementation
[source] Mathlib401d
[locator] Mathlib/Topology/Sheaves/Presheaf.lean, TopCat.Presheaf.pullback and pullbackPushforwardAdjunction.
[relation] existing_definition_reuse
[status] definition
[scope] This is the left Kan extension f_p O_Y. It is a presheaf, and is not asserted to already be the sheaf inverse image f^{-1} O_Y. No constant coefficient-ring replacement is made.
-/
def inverseImageStructurePresheaf (f : X ⟶ Y) : X.Opensᵒᵖ ⥤ CommRingCat.{u} :=
  (TopCat.Presheaf.pullback CommRingCat f.base).obj Y.presheaf

/-- The actual transposed ring-presheaf map f_p O_Y to O_X.

[source] Stacks008K
[locator] Lemma 6.21.8, equivalence of the direct-image, presheaf inverse-image and sheaf inverse-image morphisms.
[relation] definition_implementation
[source] Mathlib401d
[locator] Mathlib/Topology/Sheaves/Presheaf.lean, TopCat.Presheaf.pullbackPushforwardAdjunction; Mathlib/CategoryTheory/Adjunction/Basic.lean, Adjunction.homEquiv.
[relation] existing_definition_reuse
[status] definition
[scope] Constructed by the existing pullback-pushforward adjunction from the scheme morphism f.c. Its input is only the actual scheme morphism.
-/
def inverseImageStructureMap (f : X ⟶ Y) : inverseImageStructurePresheaf f ⟶ X.presheaf :=
  ((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat f.base).homEquiv
    Y.presheaf X.presheaf).symm f.c

/-- The actual objectwise relative Kahler differential presheaf.

[source] Stacks08TP
[locator] Lemma 18.33.4, sheafification of the objectwise relative differential modules of two presheaves of rings.
[relation] definition_implementation
[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Differentials/Presheaf.lean, DifferentialsConstruction.relativeDifferentials', derivation', and isUniversal'.
[relation] existing_definition_reuse
[status] definition
[scope] Applies the already proved same-site Mathlib construction to inverseImageStructureMap. The unimplemented arbitrary-site HasDifferentials existence instance is not used.
-/
def relativeDifferentialPresheaf (f : X ⟶ Y) : X.PresheafOfModules :=
  PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
    (inverseImageStructureMap f)

/-- The actual relative differential sheaf of an arbitrary scheme morphism.

[source] Stacks08RT
[locator] Definition 17.28.10(2), relative differentials of a morphism of ringed spaces.
[relation] definition_implementation
[source] Stacks08TP
[locator] Lemma 18.33.4, sheafification of objectwise relative differentials.
[relation] derived_presheaf_inverse_image_comparison
[source] Stacks01UQ
[locator] Definition 29.33.1, relative differentials of a scheme morphism.
[relation] scheme_specialization
[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Presheaf/Sheafification.lean, PresheafOfModules.sheafification and sheafificationAdjunction.
[relation] existing_definition_reuse
[source] Stacks008K
[locator] Lemma 6.21.8, inverse-image ring-map comparison.
[relation] inverse_image_presheaf_bridge
[status] definition
[scope] Sheafifies relativeDifferentialPresheaf as modules over the existing structure sheaf of X. Stacks 08TP and 008K identify this construction with the usual ringed-space Omega_{X/Y}; no smoothness, finite-type or Noetherian hypothesis is imposed.
-/
def relativeDifferentialSheaf (f : X ⟶ Y) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (relativeDifferentialPresheaf f)

/-- The actual unit from the differential presheaf to the differential sheaf.

[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Presheaf/Sheafification.lean, PresheafOfModules.sheafification and sheafificationAdjunction.
[relation] existing_definition_reuse
[source] Stacks08TP
[locator] Lemma 18.33.4, sheafification of the objectwise relative differential modules of two presheaves of rings.
[relation] definition_implementation
[status] definition
[scope] Uses the unit of the existing sheafification adjunction. This construction does not assume the presheaf is already a sheaf.
-/
def differentialSheafificationMap (f : X ⟶ Y) :
    relativeDifferentialPresheaf f ⟶
      (Scheme.Modules.toPresheafOfModules X).obj (relativeDifferentialSheaf f) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app _

/-- The actual universal objectwise differential derivation.

[source] Stacks08TP
[locator] Lemma 18.33.4, sheafification of the objectwise relative differential modules of two presheaves of rings.
[relation] definition_implementation
[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Differentials/Presheaf.lean, DifferentialsConstruction.relativeDifferentials', derivation', and isUniversal'.
[relation] existing_definition_reuse
[status] definition
[scope] Reuses Mathlib derivation' for the prescribed ring-presheaf map, with its additivity, Leibniz, restriction and base-annihilation proofs.
-/
def relativePresheafDerivation (f : X ⟶ Y) :
    PresheafOfModulesOfCommRing.Derivation' (relativeDifferentialPresheaf f) (inverseImageStructureMap f) :=
  PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' (inverseImageStructureMap f)

/-- The actual differential derivation with values in the constructed sheaf.

[source] Stacks08RM
[locator] Lemma 17.28.2, representability of relative derivations and the proof construction of alpha_D.
[relation] definition_implementation
[source] Stacks08RP
[locator] Definition 17.28.3, the representing differential module and universal derivation.
[relation] definition_implementation
[source] Stacks08TP
[locator] Lemma 18.33.4, the presheaf-to-sheaf differential comparison.
[relation] inverse_image_presheaf_bridge
[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Differentials/Presheaf.lean, PresheafOfModulesOfCommRing.Derivation.postcomp.
[relation] existing_definition_reuse
[status] definition
[scope] Postcomposes the presheaf derivation with the actual sheafification unit. The same-site base is f_p O_Y.
-/
def relativeSheafDerivation (f : X ⟶ Y) :
    PresheafOfModulesOfCommRing.Derivation' ((Scheme.Modules.toPresheafOfModules X).obj (relativeDifferentialSheaf f))
      (inverseImageStructureMap f) :=
  (relativePresheafDerivation f).postcomp (differentialSheafificationMap f)

/-- The actual descent map for a relative derivation into a sheaf.

[source] Stacks08RM
[locator] Lemma 17.28.2, representability of relative derivations and the proof construction of alpha_D.
[relation] definition_implementation
[source] Stacks08RP
[locator] Definition 17.28.3, the representing differential module and universal derivation.
[relation] definition_implementation
[source] Stacks08TP
[locator] Lemma 18.33.4, the presheaf-to-sheaf differential comparison.
[relation] inverse_image_presheaf_bridge
[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Differentials/Presheaf.lean, DifferentialsConstruction.isUniversal'; Mathlib/Algebra/Category/ModuleCat/Presheaf/Sheafification.lean, sheafificationHomEquiv.
[relation] existing_definition_reuse
[status] definition
[scope] First applies the proved presheaf universal map, then the actual sheafification Hom equivalence. The universal factorization and uniqueness for this specified map are a separate target, not constructor inputs.
-/
def differentialDesc (f : X ⟶ Y) (M : X.Modules)
    (d : PresheafOfModulesOfCommRing.Derivation' ((Scheme.Modules.toPresheafOfModules X).obj M)
      (inverseImageStructureMap f)) : relativeDifferentialSheaf f ⟶ M :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm
    ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal'
      (inverseImageStructureMap f)).desc d)

/-- The specified sheaf derivation and descent map satisfy factorization and uniqueness.

[source] Stacks08RM
[locator] Lemma 17.28.2, representability of relative derivations and the proof construction of alpha_D.
[relation] definition_implementation
[source] Stacks08RP
[locator] Definition 17.28.3, the representing differential module and universal derivation.
[relation] definition_implementation
[source] Stacks08TP
[locator] Lemma 18.33.4, the presheaf-to-sheaf differential comparison.
[relation] inverse_image_presheaf_bridge
[status] statement
[scope] Quantifies over actual O_X-module sheaves and actual derivations. It asserts both the prescribed factorization and uniqueness of every sheaf morphism with that factorization; no universal certificate is an input.
-/
def sheafDerivationUniversalStatement (f : X ⟶ Y) : Prop :=
  ∀ (M : X.Modules)
    (d : PresheafOfModulesOfCommRing.Derivation' ((Scheme.Modules.toPresheafOfModules X).obj M) (inverseImageStructureMap f)),
    (relativeSheafDerivation f).postcomp
      ((Scheme.Modules.toPresheafOfModules X).map (differentialDesc f M d)) = d ∧
    ∀ g : relativeDifferentialSheaf f ⟶ M,
      (relativeSheafDerivation f).postcomp ((Scheme.Modules.toPresheafOfModules X).map g) = d →
      g = differentialDesc f M d


/-- The inverse-image transpose recovers the original scheme structure map.

[source] Stacks008K
[locator] Lemma 6.21.8, equivalence of the direct-image, presheaf inverse-image and sheaf inverse-image morphisms.
[relation] definition_implementation
[source] Mathlib401d
[locator] Mathlib/Topology/Sheaves/Presheaf.lean, TopCat.Presheaf.pullbackPushforwardAdjunction; Mathlib/CategoryTheory/Adjunction/Basic.lean, Adjunction.homEquiv.
[relation] existing_definition_reuse
[source] Mathlib401d
[locator] Mathlib/CategoryTheory/Adjunction/Basic.lean, Adjunction.homEquiv_unit; Equiv.apply_symm_apply.
[relation] existing_theorem_specialization
[status] proved
[scope] A supporting adjunction identity used to check that the actual sheaf derivation annihilates sections pulled back from Y.
-/
theorem inverseImageStructureMap_unit (f : X ⟶ Y) :
    (TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat f.base).unit.app Y.presheaf ≫
      (TopCat.Presheaf.pushforward CommRingCat f.base).map (inverseImageStructureMap f) = f.c := by
  exact (Adjunction.homEquiv_unit
    (TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat f.base)
    Y.presheaf X.presheaf (inverseImageStructureMap f)).symm.trans
      (((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat f.base).homEquiv
        Y.presheaf X.presheaf).apply_symm_apply f.c)

/-- The actual derivation relative to the original scheme structure map f.c.

[source] Stacks008K
[locator] Lemma 6.21.8, equivalence of the inverse-image and direct-image structure maps.
[relation] derived_derivation_transport
[source] Stacks08RM
[locator] Lemma 17.28.2, representability of relative derivations and the proof construction of alpha_D.
[relation] definition_implementation
[source] Stacks08RP
[locator] Definition 17.28.3, the representing differential module and universal derivation.
[relation] definition_implementation
[status] definition
[scope] Its values are unchanged; base-annihilation is proved using the adjunction unit identity. This connects the same-site presheaf construction to sections on the target scheme.
-/
def relativeSheafDerivationOverBase (f : X ⟶ Y) :
    PresheafOfModulesOfCommRing.Derivation
      ((Scheme.Modules.toPresheafOfModules X).obj (relativeDifferentialSheaf f)) f.c where
  d := (relativeSheafDerivation f).d
  d_mul := (relativeSheafDerivation f).d_mul
  d_map := (relativeSheafDerivation f).d_map
  d_app {U} a := by
    have h := congrArg (fun η => η.app U) (inverseImageStructureMap_unit f)
    have ha := congrArg (fun g => g a) h
    exact (congrArg (relativeSheafDerivation f).d ha.symm).trans
      ((relativeSheafDerivation f).d_app _)

variable {A B : CommRingCat.{u}}

/-- Global-section scalar multiplication agrees with the prescribed affine ring map.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Modules/Tilde.lean, AlgebraicGeometry.moduleSpecΓFunctor and modulesSpecToSheaf; Mathlib/Algebra/Category/ModuleCat/Presheaf.lean, forgetToPresheafModuleCatObjObj.
[relation] auxiliary_scalar_restriction_verification
[status] proved
[scope] This is a supporting identity for Mathlib moduleSpecGammaFunctor. The restriction along the identity open inclusion is simplified; no geometric comparison theorem is assumed.
-/
theorem moduleSpecGamma_smul (M : (Spec B).Modules) (b : B)
    (x : moduleSpecΓFunctor.obj M) :
    b • x = @SMul.smul Γ(Spec B, ⊤) (M.val.obj (op ⊤))
      inferInstance ((Scheme.ΓSpecIso B).inv b) x := by
  change @SMul.smul Γ(Spec B, ⊤) (M.val.obj (op ⊤)) inferInstance
    ((Spec B).presheaf.map (𝟙 (op ⊤)) ((Scheme.ΓSpecIso B).inv b)) x = _
  rw [(Spec B).presheaf.map_id]
  rfl

/-- The actual ring derivation from B to the global sections of Omega_{Spec B/Spec A}.

[source] Stacks01UT
[locator] Lemma 29.33.5, affine identification of the differential sheaf with the tilde module.
[relation] definition_implementation
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Modules/Tilde.lean, AlgebraicGeometry.tilde.adjunction; Mathlib/Algebra/Category/ModuleCat/Differentials/Basic.lean, ModuleCat.Derivation.desc.
[relation] existing_definition_reuse
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Scheme.lean, Scheme.ΓSpecIso_inv_naturality; Mathlib/Algebra/Category/ModuleCat/Differentials/Basic.lean, ModuleCat.Derivation.mk.
[relation] existing_definition_reuse
[status] definition
[scope] Uses the actual Gamma-Spec isomorphism and the sheaf derivation relative to f.c. The coefficient-annihilation proof uses GammaSpecIso_inv_naturality.
-/
def affineGlobalDerivation (φ : A ⟶ B) :
    (moduleSpecΓFunctor.obj (relativeDifferentialSheaf (Spec.map φ))).Derivation φ := by
  let D := relativeSheafDerivationOverBase (Spec.map φ)
  refine ModuleCat.Derivation.mk
    (fun b => D.d (X := op (⊤ : (Spec B).Opens)) ((Scheme.ΓSpecIso B).inv b)) ?_ ?_ ?_
  · intro b b'
    simp only [map_add]
  · intro b b'
    rw [map_mul]
    refine (D.d_mul (X := op (⊤ : (Spec B).Opens)) _ _).trans ?_
    exact congrArg₂ (fun x y => x + y)
      (moduleSpecGamma_smul (relativeDifferentialSheaf (Spec.map φ)) b
        (D.d (X := op (⊤ : (Spec B).Opens)) ((Scheme.ΓSpecIso B).inv b'))).symm
      (moduleSpecGamma_smul (relativeDifferentialSheaf (Spec.map φ)) b'
        (D.d (X := op (⊤ : (Spec B).Opens)) ((Scheme.ΓSpecIso B).inv b))).symm
  · intro a
    have h := congrArg (fun g => g a) (Scheme.ΓSpecIso_inv_naturality φ)
    change D.d (X := op (⊤ : (Spec B).Opens)) ((Scheme.ΓSpecIso B).inv (φ a)) = 0
    exact (congrArg (D.d (X := op (⊤ : (Spec B).Opens))) h).trans (D.d_app (X := op (⊤ : (Spec A).Opens)) _)

/-- The actual affine comparison morphism from tilde Omega_{B/A} to Omega_{Spec B/Spec A}.

[source] Stacks01UT
[locator] Lemma 29.33.5, affine identification of the differential sheaf with the tilde module.
[relation] definition_implementation
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Modules/Tilde.lean, AlgebraicGeometry.tilde.adjunction; Mathlib/Algebra/Category/ModuleCat/Differentials/Basic.lean, ModuleCat.Derivation.desc.
[relation] existing_definition_reuse
[status] definition
[scope] Obtained from the constructed global derivation by the Kahler universal map and tilde-Gamma adjunction. Its invertibility is not supplied as an assumption.
-/
def affineDifferentialComparison (φ : A ⟶ B) :
    tilde (CommRingCat.KaehlerDifferential φ) ⟶ relativeDifferentialSheaf (Spec.map φ) :=
  ((tilde.adjunction (R := B)).homEquiv _ _).symm (affineGlobalDerivation φ).desc

/-- The specified affine differential comparison morphism is an isomorphism.

[source] Stacks01UT
[locator] Lemma 29.33.5, affine identification of the differential sheaf with the tilde module.
[relation] definition_implementation
[status] statement
[scope] Applies to an arbitrary morphism of commutative rings. It states invertibility of the actual affineDifferentialComparison, rather than existence of an unrelated isomorphism.
-/
def affineDifferentialComparisonStatement (φ : A ⟶ B) : Prop :=
  IsIso (affineDifferentialComparison φ)

section Exterior
attribute [local instance] IsScalarTower.of_compHom SMulCommClass.of_commMonoid

variable {A B : Type u} [CommRing A] [CommRing B]
  {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N]

/-- The actual exterior-power map of a semilinear map with changing scalar rings.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/ExteriorPower/Basic.lean, exteriorPower.alternatingMapLinearEquiv and ιMulti; Mathlib/LinearAlgebra/Multilinear/Basic.lean, MultilinearMap.restrictScalars.
[relation] derived_semilinear_construction
[source] CLS2011
[locator] Proposition 8.2.1, p.366.
[relation] functorial_exterior_algebra_background
[status] definition
[scope] Restricts the target alternating map to the source scalars and applies the exterior universal property. It is defined for arbitrary commutative rings and modules.
-/
def exteriorSemilinearMap (φ : A →+* B) (g : M →ₛₗ[φ] N) (q : ℕ) :
    (⋀[A]^q M) →ₛₗ[φ] (⋀[B]^q N) := by
  letI : Algebra A B := φ.toAlgebra
  letI : Module A N := Module.compHom N φ
  letI : Module A (⋀[B]^q N) := Module.compHom (⋀[B]^q N) φ
  let gA : M →ₗ[A] N :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun a m => g.map_smulₛₗ a m }
  let altB := exteriorPower.ιMulti B q (M := N)
  let altA : N [⋀^Fin q]→ₗ[A] (⋀[B]^q N) :=
    { toMultilinearMap := altB.toMultilinearMap.restrictScalars A
      map_eq_zero_of_eq' := fun v i j h hij => altB.map_eq_zero_of_eq v h hij }
  let h := exteriorPower.alternatingMapLinearEquiv (altA.compLinearMap gA)
  exact
    { toFun := h
      map_add' := h.map_add
      map_smul' := fun a m => h.map_smul a m }

/-- The actual semilinear exterior map sends a wedge to the wedge of its images.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/ExteriorPower/Basic.lean, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti.
[relation] existing_theorem_specialization
[status] proved
[scope] A supporting computation used to prove restriction identity, composition and naturality in the constructed exterior presheaf.
-/
theorem exteriorSemilinearMap_wedge (φ : A →+* B) (g : M →ₛₗ[φ] N)
    (q : ℕ) (v : Fin q → M) :
    exteriorSemilinearMap φ g q (exteriorPower.ιMulti A q v) =
      exteriorPower.ιMulti B q (fun i => g (v i)) := by
  let : Algebra A B := φ.toAlgebra
  let : Module A N := Module.compHom N φ
  let : Module A (⋀[B]^q N) := Module.compHom (⋀[B]^q N) φ
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual exterior restriction map between two opens with their different section rings.

[source] Stacks01CG
[locator] Lemma 17.21.1, exterior powers of sheaves by sheafification of objectwise exterior powers.
[relation] definition_implementation
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/ExteriorPower/Basic.lean, exteriorPower.alternatingMapLinearEquiv, ιMulti, and map.
[relation] existing_definition_reuse
[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Presheaf.lean, PresheafOfModules.restrictₛₗ.
[relation] existing_definition_reuse
[status] definition
[scope] Uses the existing presheaf semilinear restriction and exteriorSemilinearMap. The codomain explicitly restricts scalars along the actual structure-ring restriction.
-/
def exteriorRestriction {X : Scheme.{u}} (M : PresheafOfModulesOfCommRing X.presheaf)
    {U V : X.Opensᵒᵖ} (i : U ⟶ V) (q : ℕ) :
    ModuleCat.of (X.presheaf.obj U) (⋀[X.presheaf.obj U]^q (M.obj U)) ⟶
      (ModuleCat.restrictScalars (X.presheaf.map i).hom).obj
        (ModuleCat.of (X.presheaf.obj V) (⋀[X.presheaf.obj V]^q (M.obj V))) :=
  ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (X.presheaf.map i).hom).obj
      (ModuleCat.of (X.presheaf.obj V) (⋀[X.presheaf.obj V]^q (M.obj V))))
    { toFun := exteriorSemilinearMap (X.presheaf.map i).hom (M.restrictₛₗ i) q
      map_add' := map_add _
      map_smul' := fun a m => (exteriorSemilinearMap
        (X.presheaf.map i).hom (M.restrictₛₗ i) q).map_smulₛₗ a m }

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual objectwise exterior-power presheaf of structure modules.

[source] Stacks01CG
[locator] Lemma 17.21.1, exterior powers of sheaves by sheafification of objectwise exterior powers.
[relation] definition_implementation
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/ExteriorPower/Basic.lean, exteriorPower.alternatingMapLinearEquiv, ιMulti, and map.
[relation] existing_definition_reuse
[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Presheaf/OfCommRing.lean, PresheafOfModulesOfCommRing.mk.
[relation] existing_definition_reuse
[status] definition
[scope] The identity and composition laws are proved on wedge generators. The objectwise exterior powers are not assumed to satisfy the sheaf condition.
-/
def exteriorPresheaf {X : Scheme.{u}} (M : PresheafOfModulesOfCommRing X.presheaf) (q : ℕ) :
    X.PresheafOfModules :=
  PresheafOfModulesOfCommRing.mk (R := X.presheaf)
    (fun U => ModuleCat.of (X.presheaf.obj U) (⋀[X.presheaf.obj U]^q (M.obj U)))
    (fun i => exteriorRestriction M i q)
    (fun U => by
      apply ModuleCat.hom_ext
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      change exteriorSemilinearMap (X.presheaf.map (𝟙 U)).hom (M.restrictₛₗ (𝟙 U)) q
        (exteriorPower.ιMulti (X.presheaf.obj U) q v) = exteriorPower.ιMulti (X.presheaf.obj U) q v
      rw [exteriorSemilinearMap_wedge]
      congr 1
      funext i
      change M.map (𝟙 U) (v i) = v i
      exact congrArg (fun h => h (v i)) (M.map_id U))
    (fun {U V W} i j => by
      apply ModuleCat.hom_ext
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      change exteriorSemilinearMap (X.presheaf.map (i ≫ j)).hom (M.restrictₛₗ (i ≫ j)) q
        (exteriorPower.ιMulti (X.presheaf.obj U) q v) =
        exteriorSemilinearMap (X.presheaf.map j).hom (M.restrictₛₗ j) q
          (exteriorSemilinearMap (X.presheaf.map i).hom (M.restrictₛₗ i) q
            (exteriorPower.ιMulti (X.presheaf.obj U) q v))
      rw [exteriorSemilinearMap_wedge, exteriorSemilinearMap_wedge, exteriorSemilinearMap_wedge]
      congr 1
      funext a
      exact M.map_comp_apply i j (v a))

/-- The actual exterior-power sheaf of a structure-module sheaf.

[source] Stacks01CG
[locator] Lemma 17.21.1, exterior powers of sheaves by sheafification of objectwise exterior powers.
[relation] definition_implementation
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/ExteriorPower/Basic.lean, exteriorPower.alternatingMapLinearEquiv, ιMulti, and map.
[relation] existing_definition_reuse
[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Presheaf/Sheafification.lean, PresheafOfModules.sheafification and sheafificationAdjunction.
[relation] existing_definition_reuse
[status] definition
[scope] Sheafifies exteriorPresheaf over the existing structure ring. This definition applies to every O_X-module sheaf without local-freeness or quasi-coherence assumptions.
-/
def exteriorSheaf {X : Scheme.{u}} (M : X.Modules) (q : ℕ) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (exteriorPresheaf ((Scheme.Modules.toPresheafOfModules X).obj M) q)


set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual morphism on exterior presheaves induced by a module-presheaf morphism.

[source] Stacks01CG
[locator] Lemma 17.21.1, exterior powers of sheaves by sheafification of objectwise exterior powers.
[relation] definition_implementation
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/ExteriorPower/Basic.lean, exteriorPower.alternatingMapLinearEquiv, ιMulti, and map.
[relation] existing_definition_reuse
[status] definition
[scope] Naturality is proved on wedge generators using the original presheaf morphism naturality. No compatibility certificate is stored as input.
-/
def exteriorPresheafMap {X : Scheme.{u}} {M N : PresheafOfModulesOfCommRing X.presheaf}
    (α : M ⟶ N) (q : ℕ) : exteriorPresheaf M q ⟶ exteriorPresheaf N q where
  app U := ModuleCat.ofHom (exteriorPower.map (R := X.presheaf.obj U) q (α.app U).hom)
  naturality {U V} i := by
    apply ModuleCat.hom_ext
    apply exteriorPower.linearMap_ext (R := X.presheaf.obj U)
    apply AlternatingMap.ext
    intro v
    change exteriorPower.map (R := X.presheaf.obj V) q (α.app V).hom
      (exteriorSemilinearMap (X.presheaf.map i).hom (M.restrictₛₗ i) q
        (exteriorPower.ιMulti (X.presheaf.obj U) q v)) =
      exteriorSemilinearMap (X.presheaf.map i).hom (N.restrictₛₗ i) q
        (exteriorPower.map (R := X.presheaf.obj U) q (α.app U).hom (exteriorPower.ιMulti (X.presheaf.obj U) q v))
    rw [exteriorSemilinearMap_wedge, exteriorPower.map_apply_ιMulti,
      exteriorPower.map_apply_ιMulti, exteriorSemilinearMap_wedge]
    congr 1
    funext j
    exact PresheafOfModules.naturality_apply α i (v j)

/-- The actual morphism on exterior sheaves induced by a sheaf morphism.

[source] Stacks01CG
[locator] Lemma 17.21.1, exterior powers of sheaves by sheafification of objectwise exterior powers.
[relation] definition_implementation
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/ExteriorPower/Basic.lean, exteriorPower.alternatingMapLinearEquiv, ιMulti, and map.
[relation] existing_definition_reuse
[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Presheaf/Sheafification.lean, PresheafOfModules.sheafification and sheafificationAdjunction.
[relation] existing_definition_reuse
[status] definition
[scope] Applies the existing sheafification functor to exteriorPresheafMap. It is a constructed map between the specific exteriorSheaf objects.
-/
def exteriorSheafMap {X : Scheme.{u}} {M N : X.Modules} (α : M ⟶ N) (q : ℕ) :
    exteriorSheaf M q ⟶ exteriorSheaf N q :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    (exteriorPresheafMap ((Scheme.Modules.toPresheafOfModules X).map α) q)

end Exterior


/-- The actual unit from objectwise exterior sections to their associated sheaf.

[source] Stacks01CG
[locator] Lemma 17.21.1, exterior powers of sheaves by sheafification of objectwise exterior powers.
[relation] definition_implementation
[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Presheaf/Sheafification.lean, PresheafOfModules.sheafification and sheafificationAdjunction.
[relation] existing_definition_reuse
[status] definition
[scope] This unit is used to construct the affine exterior comparison from actual global sections. It does not assume objectwise exterior powers are already a sheaf.
-/
def exteriorSheafificationMap (M : X.Modules) (q : ℕ) :
    exteriorPresheaf ((Scheme.Modules.toPresheafOfModules X).obj M) q ⟶
      (Scheme.Modules.toPresheafOfModules X).obj (exteriorSheaf M q) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app _

/-- The actual scalar-changing identity on the underlying affine global-section module.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Modules/Tilde.lean, AlgebraicGeometry.moduleSpecΓFunctor; Mathlib/AlgebraicGeometry/Scheme.lean, Scheme.ΓSpecIso.
[relation] auxiliary_scalar_transport
[status] definition
[scope] Separates the B-module global-section convention from the Gamma(Spec B)-module action, using the checked moduleSpecGamma_smul identity.
-/
def affineGlobalSectionSemilinear (M : (Spec B).Modules) :
    (moduleSpecΓFunctor.obj M) →ₛₗ[(Scheme.ΓSpecIso B).inv.hom] (M.val.obj (op ⊤)) where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' b x := moduleSpecGamma_smul M b x

/-- The actual map from exterior powers of affine global sections to sections of the exterior sheaf.

[source] Stacks01CG
[locator] Lemma 17.21.1, exterior powers of sheaves by sheafification of objectwise exterior powers.
[relation] definition_implementation
[source] Stacks0C6F
[locator] Lemma 10.13.6, localization commutes with exterior algebras.
[relation] derived_affine_exterior_comparison
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Modules/Tilde.lean, moduleSpecΓFunctor; Mathlib/LinearAlgebra/ExteriorPower/Basic.lean, exteriorPower.alternatingMapLinearEquiv.
[relation] existing_definition_reuse
[status] definition
[scope] Composes the semilinear exterior map with the actual sheafification unit and checks B-linearity. It is not assumed to be bijective.
-/
def affineExteriorGlobalMap (M : (Spec B).Modules) (q : ℕ) :
    (⋀[B]^q (moduleSpecΓFunctor.obj M)) →ₗ[B]
      moduleSpecΓFunctor.obj (exteriorSheaf M q) := by
  let e := exteriorSemilinearMap (Scheme.ΓSpecIso B).inv.hom
    (affineGlobalSectionSemilinear M) q
  let h := (exteriorSheafificationMap M q).app (op ⊤)
  refine
    { toFun := fun w => h (e w)
      map_add' := fun a b => by simp
      map_smul' := ?_ }
  intro b w
  exact (congrArg h (e.map_smulₛₗ b w)).trans
    ((h.hom.map_smul ((Scheme.ΓSpecIso B).inv b) (e w)).trans
      (moduleSpecGamma_smul (exteriorSheaf M q) b (h (e w))).symm)

/-- The actual affine comparison morphism from tilde of an exterior module to exterior of its tilde sheaf.

[source] Stacks01CG
[locator] Lemma 17.21.1, exterior powers of sheaves by sheafification of objectwise exterior powers.
[relation] definition_implementation
[source] Stacks0C6F
[locator] Lemma 10.13.6, localization commutes with exterior algebras.
[relation] derived_affine_exterior_comparison
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Modules/Tilde.lean, AlgebraicGeometry.tilde.isoTop and tilde.adjunction.
[relation] existing_definition_reuse
[status] definition
[scope] Constructed from tilde.isoTop, the actual global exterior map, and tilde.adjunction. Defined for an arbitrary B-module without finite generation or projectivity.
-/
def affineExteriorComparison (M : ModuleCat.{u} B) (q : ℕ) :
    tilde (ModuleCat.of B (⋀[B]^q M)) ⟶ exteriorSheaf (tilde M) q :=
  ((tilde.adjunction (R := B)).homEquiv _ _).symm
    (ModuleCat.ofHom (X := ModuleCat.of B (⋀[B]^q M))
      (Y := moduleSpecΓFunctor.obj (exteriorSheaf (tilde M) q))
      ((affineExteriorGlobalMap (tilde M) q).comp
      (exteriorPower.map q (tilde.isoTop M).hom.hom)))

/-- The actual sheaf of relative q-forms as the exterior power of the differential sheaf.

[source] Stacks08RT
[locator] Definition 17.28.10(2), relative differentials of a morphism of ringed spaces.
[relation] definition_implementation
[source] Stacks01CG
[locator] Lemma 17.21.1, exterior powers of sheaves by sheafification of objectwise exterior powers.
[relation] definition_implementation
[source] CLS2011
[locator] Proposition 8.2.1 and the canonical-sheaf discussion, p.366.
[relation] exterior_form_specialization
[status] definition
[scope] Uses ordinary relative Kahler forms for every scheme morphism. On a singular scheme the top degree is not silently designated a reflexive canonical sheaf.
-/
def relativeFormsSheaf (f : X ⟶ Y) (q : ℕ) : X.Modules :=
  exteriorSheaf (relativeDifferentialSheaf f) q

/-- The actual affine comparison morphism for relative exterior differential forms.

[source] Stacks01UT
[locator] Lemma 29.33.5, affine identification of the differential sheaf with the tilde module.
[relation] definition_implementation
[source] Stacks01CG
[locator] Lemma 17.21.1, exterior powers of sheaves by sheafification of objectwise exterior powers.
[relation] definition_implementation
[source] Stacks0C6F
[locator] Lemma 10.13.6, localization commutes with exterior algebras.
[relation] derived_affine_exterior_comparison
[status] definition
[scope] Composes affineExteriorComparison with exteriorSheafMap of affineDifferentialComparison. Neither comparison is assumed invertible in the constructor.
-/
def affineRelativeFormsComparison (φ : A ⟶ B) (q : ℕ) :
    tilde (ModuleCat.of B (⋀[B]^q (CommRingCat.KaehlerDifferential φ))) ⟶
      relativeFormsSheaf (Spec.map φ) q :=
  affineExteriorComparison (CommRingCat.KaehlerDifferential φ) q ≫
    exteriorSheafMap (affineDifferentialComparison φ) q

/-- The specified affine exterior comparison is an isomorphism for every module.

[source] Stacks01CG
[locator] Lemma 17.21.1, exterior powers of sheaves by sheafification of objectwise exterior powers.
[relation] definition_implementation
[source] Stacks0C6F
[locator] Lemma 10.13.6, localization commutes with exterior algebras.
[relation] derived_affine_exterior_comparison
[status] statement
[scope] No finite-generation, flatness or smoothness assumption is needed: localization commutes with exterior algebras, so the tilde comparison is local on affine basic opens.
-/
def affineExteriorComparisonStatement (M : ModuleCat.{u} B) (q : ℕ) : Prop :=
  IsIso (affineExteriorComparison M q)

/-- The specified relative-form comparison is an isomorphism in every exterior degree.

[source] Stacks01UT
[locator] Lemma 29.33.5, affine identification of the differential sheaf with the tilde module.
[relation] definition_implementation
[source] Stacks01CG
[locator] Lemma 17.21.1, exterior powers of sheaves by sheafification of objectwise exterior powers.
[relation] definition_implementation
[source] Stacks0C6F
[locator] Lemma 10.13.6, localization commutes with exterior algebras.
[relation] derived_affine_exterior_comparison
[status] statement
[scope] For arbitrary commutative-ring morphisms and every natural q. The target concerns the concrete composite comparison map and ordinary Kahler forms.
-/
def affineRelativeFormsComparisonStatement (φ : A ⟶ B) (q : ℕ) : Prop :=
  IsIso (affineRelativeFormsComparison φ q)


/-- The constructed relative differential sheaf is quasi-coherent for every scheme morphism.

[source] Stacks01UT
[locator] Lemma 29.33.5, affine tilde identification and quasi-coherence of relative differentials.
[relation] affine_local_quasicoherence
[status] statement
[scope] There is no smoothness, finite-type, or Noetherian hypothesis. This follows locally from the affine differential comparison.
-/
def differentialQuasicoherentStatement (f : X ⟶ Y) : Prop :=
  (relativeDifferentialSheaf f).IsQuasicoherent

/-- The constructed exterior-power sheaf preserves quasi-coherence.

[source] Stacks01CK
[locator] Lemma 17.21.5(5), exterior powers of quasi-coherent modules.
[relation] restatement
[status] statement
[scope] The only sheaf hypothesis is quasi-coherence of the actual input sheaf. The degree is arbitrary.
-/
def exteriorQuasicoherentStatement (M : X.Modules) [M.IsQuasicoherent] (q : ℕ) : Prop :=
  (exteriorSheaf M q).IsQuasicoherent

/-- The relative differential sheaf of a smooth morphism is locally free.

[source] Stacks02G1
[locator] Lemma 29.35.12, finite local freeness and fiber-dimension rank for a smooth morphism.
[relation] weakened_local_freeness_consequence
[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Sheaf/LocallyFree.lean, SheafOfModules.IsLocallyFree.
[relation] existing_definition_reuse
[status] statement
[scope] Smoothness is explicit. This target asserts the existing Mathlib IsLocallyFree property; it does not claim a fixed rank without a relative-dimension hypothesis.
-/
def smoothDifferentialLocallyFreeStatement (f : X ⟶ Y) [Smooth f] : Prop :=
  (relativeDifferentialSheaf f).IsLocallyFree

/-- Smooth fixed relative dimension gives actual local free frames of that rank.

[source] Stacks02G1
[locator] Lemma 29.35.12, smooth differential sheaf finite locally free with the fiber rank.
[relation] fixed_rank_reformulation
[source] Stacks02G2
[locator] Definition 29.35.13, smooth morphisms of fixed relative dimension.
[relation] hypothesis_definition
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Morphisms/Smooth.lean, SmoothOfRelativeDimension; Mathlib/Algebra/Category/ModuleCat/Sheaf/Free.lean, SheafOfModules.free.
[relation] existing_definition_reuse
[status] statement
[scope] For SmoothOfRelativeDimension n f, each point has an open neighborhood on which the actual differential sheaf is isomorphic to the actual free sheaf on ULift(Fin n). No frame or freeness witness is supplied as input.
-/
def smoothDifferentialFrameStatement (f : X ⟶ Y) (n : ℕ)
    [SmoothOfRelativeDimension n f] : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty
    ((relativeDifferentialSheaf f).restrict U.ι ≅
      SheafOfModules.free (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin n)))

/-- The actual top exterior sheaf for a smooth morphism of fixed relative dimension.

[source] Stacks0B37
[locator] Section 17.26, unnumbered Determinants paragraph preceding Lemma 17.26.1: the top exterior power on the rank-n component.
[relation] smooth_determinant_construction
[source] Stacks02G1
[locator] Lemma 29.35.12, finite local freeness of smooth relative differentials.
[relation] smoothness_hypothesis
[source] CLS2011
[locator] Theorem 8.2.3, smooth-case discussion, pp.366-367.
[relation] smooth_toric_specialization
[status] definition
[scope] The name is restricted by the explicit SmoothOfRelativeDimension n f hypothesis. This is the relative determinant of ordinary Kahler forms; no singular/reflexive extension or dualizing-complex identification is asserted.
-/
def smoothRelativeCanonicalSheaf (f : X ⟶ Y) (n : ℕ)
    [SmoothOfRelativeDimension n f] : X.Modules :=
  relativeFormsSheaf f n

/-- The constructed smooth relative canonical sheaf is locally the structure module.

[source] Stacks0B37
[locator] Section 17.26, unnumbered Determinants paragraph preceding Lemma 17.26.1, local rank-one property of the determinant.
[relation] derived_smooth_top_exterior_consequence
[source] Stacks02G1
[locator] Lemma 29.35.12, smooth differential sheaf finite locally free.
[relation] differential_rank_input
[status] statement
[scope] Smoothness of fixed relative dimension is explicit. The statement asks for an actual isomorphism on an actual neighborhood of every point; this rank-one conclusion is not built into the sheaf constructor.
-/
def smoothCanonicalLocallyRankOneStatement (f : X ⟶ Y) (n : ℕ)
    [SmoothOfRelativeDimension n f] : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty
    ((smoothRelativeCanonicalSheaf f n).restrict U.ι ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf)

/-- The actual identification between the native and categorical Kahler modules of an algebra map.

[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Defs.lean, toAlgebra_algebraMap; Mathlib/Algebra/Category/ModuleCat/Differentials/Basic.lean, CommRingCat.KaehlerDifferential; CategoryTheory.eqToIso.
[relation] auxiliary_instance_transport
[status] definition
[scope] Transports the complete module object along the proved equality between algebraMap.toAlgebra and the original algebra structure. This resolves an algebra-instance diamond without assuming an affine geometric comparison.
-/
def kaehlerOfAlgebraMapIso (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] :
    ModuleCat.of A (KaehlerDifferential k A) ≅
      CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap k A)) := by
  let F : Algebra k A → ModuleCat A := fun a =>
    letI : Algebra k A := a
    ModuleCat.of A (KaehlerDifferential k A)
  exact eqToIso (congrArg F (toAlgebra_algebraMap (R := k) (S := A))).symm


/-- The actual map from the previously constructed affine cone differential sheaf to the general relative sheaf.

[source] Stacks01UT
[locator] Lemma 29.33.5, affine identification of the differential sheaf with the tilde module.
[relation] definition_implementation
[source] CLS2011
[locator] Equation (8.1.3), pp.358-359; Exercise 8.1.2(b), p.364.
[relation] affine_toric_differential_bridge
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Modules/Tilde.lean, AlgebraicGeometry.tilde.map.
[relation] existing_definition_reuse
[status] definition
[scope] Uses the original cone structure morphism and the constructed native-to-categorical Kahler identification, then the actual affine comparison. It requires only a rational-polyhedral cone and a commutative coefficient ring.
-/
def coneDifferentialComparison (k : Type u) [CommRing k] {n : ℕ} {C : Toric.Cone n}
    (hC : Toric.RationalPolyhedral C) :
    Toric.DifferentialStatements.coneDifferentialSheaf k hC ⟶
      relativeDifferentialSheaf (hC.dualAffineSemigroup.structureMap k) :=
  tilde.map (kaehlerOfAlgebraMapIso k (Toric.DifferentialStatements.coneAlgebra k C)).hom ≫
    affineDifferentialComparison (CommRingCat.ofHom
      (algebraMap k (Toric.DifferentialStatements.coneAlgebra k C)))

/-- The actual map from the previous affine exterior differential sheaf to the general relative-form sheaf.

[source] Stacks01UT
[locator] Lemma 29.33.5, affine identification of the differential sheaf with the tilde module.
[relation] definition_implementation
[source] Stacks01CG
[locator] Lemma 17.21.1, exterior powers of sheaves by sheafification of objectwise exterior powers.
[relation] definition_implementation
[source] CLS2011
[locator] Proposition 8.2.1, p.366; Exercise 8.1.2(b), p.364.
[relation] affine_toric_exterior_bridge
[status] definition
[scope] Uses the actual cone structure map and transports the native Kahler module by the existing algebraMap equality. The construction works even for singular cones; it makes no canonical-sheaf claim there.
-/
def coneFormsComparison (k : Type u) [CommRing k] {n : ℕ} {C : Toric.Cone n}
    (hC : Toric.RationalPolyhedral C) (q : ℕ) :
    Toric.DifferentialStatements.coneExteriorDifferentialSheaf k hC q ⟶
      relativeFormsSheaf (hC.dualAffineSemigroup.structureMap k) q :=
  tilde.map (ModuleCat.ofHom (exteriorPower.map q
    (kaehlerOfAlgebraMapIso k (Toric.DifferentialStatements.coneAlgebra k C)).hom.hom)) ≫
    affineRelativeFormsComparison (CommRingCat.ofHom
      (algebraMap k (Toric.DifferentialStatements.coneAlgebra k C))) q

end Toric.GlobalDifferentialStatements
