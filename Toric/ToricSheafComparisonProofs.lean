module
public import Toric.ToricSheafComparisonStatements

/-!
# Rational formulas for the actual toric Cartier-sheaf comparisons

This module proves compatibility of the fixed comparison maps with the
actual function field. It keeps the independent geometric hypotheses of
ToricSheafComparisonStatements and does not replace them by a desired
comparison conclusion.

The fixed affine Laurent formula and the geometric character-regularity
criterion are proved. Consequently the global Cartier-section module is
concretely identified with the supported Laurent module under the
remaining explicit fan-ray generation and scheme-gluing inputs. The
global basis and dimension statements are for actual geometric sections.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

namespace Toric.ToricSheafComparisonProofs

open FanoMirrorStatements PolytopeSupportStatements FanSchemeStatements
open ToricBoundaryStatements ToricCartierStatements CartierDivisorStatements
open CartierSheafStatements DivisorialModuleStatements ToricSheafComparisonStatements
open ConeMorphismStatements

universe u
variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- On an actual open subscheme, the inverse trivialization multiplies by the reciprocal equation.

[source] Stacks02AR; Stacks01X5; CLS2011; Mathlib401d
[locator] Stacks Definition 111.49.1(7), tag 02AR, and Lemma 31.26.3, tag 01X5; CLS Theorem 6.0.18, p.253; Mathlib Scheme.Modules.overFunctorEquiv.
[relation] derived_coordinate_identity
[status] proved
[scope] Computes the fixed cartierRestrictTrivialization, rather than choosing a different isomorphism with the same source and target.
-/
theorem cartierRestrictTrivialization_inv_value {X : Scheme.{u}} [IsIntegral X]
    (D : CartierDivisor X) (U : X.Opens)
    (f : X.functionFieldˣ) (hf : RepresentsOn X D U f)
    (V : U.toScheme.Opens) (s : Γ(U.toScheme, V)) (y : V) :
    (((cartierRestrictTrivialization X D U f hf).inv.app V) s).val
        ⟨U.ι y.val, ⟨y.val, y.property, rfl⟩⟩ =
      (f⁻¹ : X.functionFieldˣ).val *
        sectionGermFunction X (U.ι ''ᵁ V) ((U.ι.appIso V).inv s)
          ⟨U.ι y.val, ⟨y.val, y.property, rfl⟩⟩ := by
  rfl

/-- Equal open-immersion maps give the same regular rational value after pushing a section to their image.

[source] Stacks01X5; Mathlib401d
[locator] Stacks Lemma 31.26.3, tag 01X5; Mathlib Scheme.Hom.appIso and Scheme.algebraMap_germ_eq_germToFunctionField.
[relation] auxiliary_transport_identity
[status] proved
[scope] A transport identity for actual ring sections and actual germs; it makes no toric or divisor assumption.
-/
theorem openImageSectionValue_congr {X Y : Scheme.{u}} [IsIntegral X]
    (j l : Y ⟶ X) [IsOpenImmersion j] [IsOpenImmersion l] (hjl : j = l)
    (U : Y.Opens) (s : Γ(Y, U)) (x : X)
    (hxj : x ∈ j ''ᵁ U) (hxl : x ∈ l ''ᵁ U) :
    sectionGermFunction X (j ''ᵁ U) ((j.appIso U).inv s) ⟨x, hxj⟩ =
      sectionGermFunction X (l ''ᵁ U) ((l.appIso U).inv s) ⟨x, hxl⟩ := by
  subst l
  rfl

/-- Pushing a regular section through two open immersions preserves its actual rational value.

[source] Stacks01X5; Mathlib401d
[locator] Stacks Lemma 31.26.3, tag 01X5; Mathlib Scheme.Hom.comp_appIso and TopCat.Presheaf.germ_res.
[relation] derived_restriction_identity
[status] proved
[scope] Compares genuine regular section maps before and after composing two open immersions, using the same point of the ambient integral scheme.
-/
theorem openImageSectionValue_comp {X Y Z : Scheme.{u}} [IsIntegral X]
    (j : Z ⟶ Y) (l : Y ⟶ X) [IsOpenImmersion j] [IsOpenImmersion l]
    (U : Z.Opens) (s : Γ(Z, U)) (x : X)
    (hxc : x ∈ (j ≫ l) ''ᵁ U) (hxn : x ∈ l ''ᵁ (j ''ᵁ U)) :
    sectionGermFunction X ((j ≫ l) ''ᵁ U) (((j ≫ l).appIso U).inv s) ⟨x, hxc⟩ =
      sectionGermFunction X (l ''ᵁ (j ''ᵁ U))
        ((l.appIso _).inv ((j.appIso U).inv s)) ⟨x, hxn⟩ := by
  change algebraMap (X.presheaf.stalk x) X.functionField
      (X.presheaf.germ ((j ≫ l) ''ᵁ U) x hxc (((j ≫ l).appIso U).inv s)) =
    algebraMap (X.presheaf.stalk x) X.functionField
      (X.presheaf.germ (l ''ᵁ (j ''ᵁ U)) x hxn
        ((l.appIso _).inv ((j.appIso U).inv s)))
  rw [Scheme.Hom.comp_appIso]
  simp only [Iso.trans_inv, Iso.op_inv, Functor.mapIso_inv, eqToIso.inv,
    ConcreteCategory.comp_apply, X.presheaf.germ_res_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse local Cartier trivialization has its prescribed reciprocal-equation formula.

[source] Stacks02AR; Stacks01X5; CLS2011; Mathlib401d
[locator] Stacks Definition 111.49.1(7), tag 02AR, and Lemma 31.26.3, tag 01X5; CLS Theorem 6.0.18, p.253; Mathlib Scheme.Hom.comp_appIso and Scheme.Modules.restrictFunctorComp.
[relation] derived_coordinate_identity
[status] proved
[scope] A formula for the previously constructed isomorphism, evaluated in the actual function field after transport along an arbitrary open immersion. The local equation is a quotient-germ representative, not a freeness assumption.
-/
theorem cartierTrivialization_inv_value {X Y : Scheme.{u}} [IsIntegral X]
    (D : CartierDivisor X) (j : Y ⟶ X) [IsOpenImmersion j]
    (f : X.functionFieldˣ) (hf : RepresentsOn X D j.opensRange f)
    (U : Y.Opens) (s : Γ(Y, U)) (y : U) :
    (((cartierTrivializationAlongOpenImmersion D j f hf).inv.app U) s).val
        ⟨j y.val, ⟨y.val, y.property, rfl⟩⟩ =
      (f⁻¹ : X.functionFieldˣ).val *
        sectionGermFunction X (j ''ᵁ U) ((j.appIso U).inv s)
          ⟨j y.val, ⟨y.val, y.property, rfl⟩⟩ := by
  have hcomp : j y.val ∈ (j.isoOpensRange.hom ≫ j.opensRange.ι) ''ᵁ U :=
    ⟨y.val, y.property, congrArg (fun q : Y ⟶ X => q y.val) j.isoOpensRange_hom_ι⟩
  have hnested : j y.val ∈ j.opensRange.ι ''ᵁ (j.isoOpensRange.hom ''ᵁ U) :=
    ⟨j.isoOpensRange.hom y.val, ⟨y.val, y.property, rfl⟩,
      congrArg (fun q : Y ⟶ X => q y.val) j.isoOpensRange_hom_ι⟩
  change (f⁻¹ : X.functionFieldˣ).val *
      sectionGermFunction X (j.opensRange.ι ''ᵁ (j.isoOpensRange.hom ''ᵁ U))
        ((j.opensRange.ι.appIso _).inv ((j.isoOpensRange.hom.appIso U).inv s))
        ⟨j y.val, hnested⟩ = _
  exact congrArg (fun z => (f⁻¹ : X.functionFieldˣ).val * z)
    ((openImageSectionValue_comp j.isoOpensRange.hom j.opensRange.ι U s
      (j y.val) hcomp hnested).symm.trans
        (openImageSectionValue_congr (j.isoOpensRange.hom ≫ j.opensRange.ι) j
          j.isoOpensRange_hom_ι U s (j y.val) hcomp ⟨y.val, y.property, rfl⟩))

/-- Every affine-chart torus map composes to the same prescribed torus map into the fan colimit.

[source] CLS2011; Mathlib401d; ToricBaseline20261106
[locator] CLS Section 3.1, pp.106-108; Mathlib CategoryTheory.Limits.colimit.w; Toric/Semigroup.lean, algebraMapOf_comp; DivisorialModuleStatements.coneCoordinateInclusion_face.
[relation] derived_gluing_compatibility
[status] proved
[scope] Proved from the actual diagram and zero-cone inclusion over any commutative coefficient ring. No open-immersion, completeness, or smoothness condition is needed for this equality of scheme morphisms.
-/
theorem fanTorusInclusion_chart (k : Type u) [CommRing k] (fan : FiniteRationalFan n)
    (h : HasColimit (chartDiagram k fan)) (C : ConeIndex fan) :
    torusInclusion (k := k) (fan.rational C.val C.property).dualAffineSemigroup ≫
        chartInclusion k fan h C = fanTorusInclusion k fan h := by
  have := h
  let z : zeroIndex fan ⟶ C := homOfLE (by change (⊥ : Cone n) ≤ C.val; exact bot_le)
  let t0 : torusScheme k n ⟶ (chartDiagram k fan).obj (zeroIndex fan) :=
    torusInclusion (k := k) (fan.rational ⊥ fan.zero_mem).dualAffineSemigroup
  let tC : torusScheme k n ⟶ (chartDiagram k fan).obj C :=
    torusInclusion (k := k) (fan.rational C.val C.property).dualAffineSemigroup
  have ht : t0 ≫ (chartDiagram k fan).map z = tC := by
    change Spec.map (CommRingCat.ofHom
        (coneCoordinateInclusion (k := k) (⊥ : Cone n)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (faceAlgebraMap k (show (⊥ : Cone n) ≤ C.val
          from bot_le)).toRingHom) =
      Spec.map (CommRingCat.ofHom (coneCoordinateInclusion (k := k) C.val).toRingHom)
    rw [← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom
      (((coneCoordinateInclusion (k := k) (⊥ : Cone n)).comp
        (faceAlgebraMap k (show (⊥ : Cone n) ≤ C.val from bot_le))).toRingHom)) = _
    rw [coneCoordinateInclusion_face]
  change tC ≫ colimit.ι (chartDiagram k fan) C =
    t0 ≫ colimit.ι (chartDiagram k fan) (zeroIndex fan)
  rw [← ht, Category.assoc, colimit.w]

/-- Pushing regular global sections along an open immersion gives an actual function-field ring map.

[source] Stacks01X5; Mathlib401d
[locator] Stacks Lemma 31.26.3, tag 01X5; Mathlib Scheme.Hom.appIso and Scheme.germToFunctionField.
[relation] derived_implementation
[status] definition
[scope] The source scheme is explicitly nonempty, so its image open has a genuine generic germ. The map uses the actual open-immersion isomorphism of section rings.
-/
def openGlobalFunctionValue {X Y : Scheme.{u}} [IsIntegral X] [Nonempty Y]
    (j : Y ⟶ X) [IsOpenImmersion j] : Γ(Y, ⊤) →+* X.functionField := by
  let y : Y := Classical.choice ‹Nonempty Y›
  have : Nonempty (j ''ᵁ (⊤ : Y.Opens)) := ⟨⟨j y, ⟨y, trivial, rfl⟩⟩⟩
  exact ((j.appIso ⊤).inv ≫ X.germToFunctionField (j ''ᵁ ⊤)).hom

/-- Equal open immersions induce the same ring map from regular global functions.

[source] Stacks01X5; Mathlib401d
[locator] Stacks Lemma 31.26.3, tag 01X5; openGlobalFunctionValue above.
[relation] auxiliary_transport_identity
[status] proved
[scope] Proof irrelevance handles the image-open nonemptiness witnesses; no arbitrary identification of function fields is used.
-/
theorem openGlobalFunctionValue_congr {X Y : Scheme.{u}} [IsIntegral X] [Nonempty Y]
    (j l : Y ⟶ X) [IsOpenImmersion j] [IsOpenImmersion l] (hjl : j = l) :
    openGlobalFunctionValue j = openGlobalFunctionValue l := by
  subst l
  rfl

/-- Restricting global regular functions along an open immersion is compatible with their ambient rational values.

[source] Stacks01X5; Mathlib401d
[locator] Stacks Lemma 31.26.3, tag 01X5; Mathlib Scheme.Hom.comp_appIso, Scheme.Hom.appLE_appIso_inv, Scheme.Hom.appIso_inv_naturality, and TopCat.Presheaf.germ_res.
[relation] derived_restriction_identity
[status] proved
[scope] A proved compatibility of actual ring maps for composable open immersions. Both source schemes are nonempty; no toric coordinate formula is assumed.
-/
theorem openGlobalFunctionValue_comp {X Y Z : Scheme.{u}} [IsIntegral X]
    [Nonempty Y] [Nonempty Z] (j : Z ⟶ Y) (l : Y ⟶ X)
    [IsOpenImmersion j] [IsOpenImmersion l] :
    (openGlobalFunctionValue (j ≫ l)).comp j.appTop.hom = openGlobalFunctionValue l := by
  let z : Z := Classical.choice ‹Nonempty Z›
  have : Nonempty (j ''ᵁ (⊤ : Z.Opens)) := ⟨⟨j z, ⟨z, trivial, rfl⟩⟩⟩
  have : Nonempty (l ''ᵁ (⊤ : Y.Opens)) := ⟨⟨l (j z), ⟨j z, trivial, rfl⟩⟩⟩
  have : Nonempty ((j ≫ l) ''ᵁ (⊤ : Z.Opens)) := ⟨⟨(j ≫ l) z, ⟨z, trivial, rfl⟩⟩⟩
  have : Nonempty (l ''ᵁ (j ''ᵁ (⊤ : Z.Opens))) :=
    ⟨⟨l (j z), ⟨j z, ⟨z, trivial, rfl⟩, rfl⟩⟩⟩
  have hg : j.appTop ≫ (j.appIso ⊤).inv =
      Y.presheaf.map (homOfLE (show j ''ᵁ ⊤ ≤ ⊤ from le_top)).op := by
    simpa only [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE,
      Scheme.Hom.preimage_top] using
      j.appLE_appIso_inv (U := ⊤) (V := ⊤) (by simp)
  have heq : j.appTop ≫ ((j ≫ l).appIso ⊤).inv ≫
      X.germToFunctionField ((j ≫ l) ''ᵁ ⊤) =
      (l.appIso ⊤).inv ≫ X.germToFunctionField (l ''ᵁ ⊤) := by
    rw [Scheme.Hom.comp_appIso]
    simp only [Iso.trans_inv, Iso.op_inv, Functor.mapIso_inv, eqToIso.inv, Category.assoc]
    rw [X.presheaf.germ_res, ← Category.assoc j.appTop, hg]
    rw [← Category.assoc, l.appIso_inv_naturality, Category.assoc]
    rw [X.presheaf.germ_res']
  exact congrArg CommRingCat.Hom.hom heq

variable (k : Type u) [Field k] (fan : FiniteRationalFan n)
variable (h : HasColimit (chartDiagram k fan))

/-- Every actual affine fan-chart scheme is nonempty over a field.

[source] Mathlib401d; ToricBaseline20261106
[locator] Toric/Scheme.lean, the proved IsIntegral instance for coneScheme; Mathlib AlgebraicGeometry.IsIntegral and its nonempty underlying-space consequence.
[relation] exact_api_specialization
[status] proved
[scope] Exposes the existing coneScheme instance through the actual chartDiagram object, without assuming a point or a geometric colimit property.
-/
instance chartSchemeNonempty (C : ConeIndex fan) : Nonempty ((chartDiagram k fan).obj C) :=
  inferInstanceAs (Nonempty (coneScheme k (fan.rational C.val C.property)))

variable [hIntegral : IsIntegral (gluedFanScheme k fan h)]
  [hTorusOpen : IsOpenImmersion (fanTorusInclusion k fan h)]
variable (ho : chartOpenImmersionStatement k fan h)

include ho hIntegral hTorusOpen

omit hIntegral in
/-- Each chart's torus morphism is open once the actual chart and global torus maps are open.

[source] CLS2011; Mathlib401d
[locator] CLS Section 3.1, pp.106-108; Mathlib AlgebraicGeometry.IsOpenImmersion.of_comp; fanTorusInclusion_chart above.
[relation] derived_geometric_consequence
[status] proved
[scope] Uses the explicit chart-openness and global-torus-openness inputs already present in the comparison statements. No new dual-semigroup generation theorem is assumed.
-/
theorem chartTorus_isOpenImmersion (C : ConeIndex fan) :
    IsOpenImmersion
      (torusInclusion (k := k) (fan.rational C.val C.property).dualAffineSemigroup) := by
  have hcomp : IsOpenImmersion
      (torusInclusion (k := k) (fan.rational C.val C.property).dualAffineSemigroup ≫
        chartInclusion k fan h C) :=
    (fanTorusInclusion_chart k fan h C).symm ▸ inferInstance
  exact @IsOpenImmersion.of_comp _ _ _ _ (chartInclusion k fan h C) (ho C) hcomp

/-- The cone coordinate algebra and the global Laurent algebra have the same prescribed rational realization.

[source] CLS2011; Mathlib401d
[locator] CLS Theorem 1.2.18, pp.30-31, and Section 3.1, pp.106-108; Mathlib Scheme.ΓSpecIso_inv_naturality; the proved fan-torus compatibility and openGlobalFunctionValue_comp above.
[relation] derived_coordinate_comparison
[status] proved
[scope] Compares the actual semigroup-to-Laurent algebra inclusion with the regular section of the actual affine chart, both inside the existing function field. This is a proved formula, not an additional geometric comparison input.
-/
theorem chartCoordinate_rationalValue (C : ConeIndex fan)
    (r : coneCoordinateAlgebra k C.val) :
    letI : IsOpenImmersion (chartInclusion k fan h C) := ho C
    rationalLaurentMap k (fanTorusInclusion k fan h) (coneCoordinateInclusion C.val r) =
      openGlobalFunctionValue (chartInclusion k fan h C)
        ((Scheme.ΓSpecIso (CommRingCat.of (coneCoordinateAlgebra k C.val))).inv r) := by
  let : IsOpenImmersion (chartInclusion k fan h C) := ho C
  let t := torusInclusion (k := k) (fan.rational C.val C.property).dualAffineSemigroup
  have htOpen : IsOpenImmersion t := chartTorus_isOpenImmersion k fan h ho C
  have hcompOpen : IsOpenImmersion (t ≫ chartInclusion k fan h C) :=
    (fanTorusInclusion_chart k fan h C).symm ▸ hTorusOpen
  have hnat : (Scheme.ΓSpecIso
      (CommRingCat.of (AddMonoidAlgebra k (Lattice n)))).inv
        (coneCoordinateInclusion C.val r) =
      t.appTop ((Scheme.ΓSpecIso (CommRingCat.of (coneCoordinateAlgebra k C.val))).inv r) :=
    ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (coneCoordinateInclusion (k := k) C.val).toRingHom)) r
  change openGlobalFunctionValue (fanTorusInclusion k fan h)
      ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k (Lattice n)))).inv
        (coneCoordinateInclusion C.val r)) = _
  rw [hnat]
  have heq := @openGlobalFunctionValue_congr _ _ hIntegral inferInstance
    (t ≫ chartInclusion k fan h C) (fanTorusInclusion k fan h)
    hcompOpen hTorusOpen (fanTorusInclusion_chart k fan h C)
  rw [← heq]
  exact RingHom.congr_fun (@openGlobalFunctionValue_comp _ _ _ hIntegral
    (chartSchemeNonempty k fan C) inferInstance t (chartInclusion k fan h C) htOpen (ho C))
    ((Scheme.ΓSpecIso (CommRingCat.of (coneCoordinateAlgebra k C.val))).inv r)

/-- The rational cone-coordinate value agrees with its actual regular germ at every chart point.

[source] CLS2011; Stacks01X5; Mathlib401d
[locator] CLS Theorem 1.2.18, pp.30-31; Stacks Lemma 31.26.3, tag 01X5; Mathlib Scheme.algebraMap_germ_eq_germToFunctionField.
[relation] derived_coordinate_identity
[status] proved
[scope] Evaluates the proved coordinate comparison at an actual point of the affine chart. It uses the image-open regular section induced by ΓSpecIso and the chart map.
-/
theorem chartCoordinate_germValue (C : ConeIndex fan)
    (r : coneCoordinateAlgebra k C.val)
    (y : coneScheme k (fan.rational C.val C.property)) :
    letI : IsOpenImmersion (chartInclusion k fan h C) := ho C
    rationalLaurentMap k (fanTorusInclusion k fan h) (coneCoordinateInclusion C.val r) =
      sectionGermFunction (gluedFanScheme k fan h) (chartInclusion k fan h C ''ᵁ ⊤)
        (((chartInclusion k fan h C).appIso ⊤).inv
          ((Scheme.ΓSpecIso (CommRingCat.of (coneCoordinateAlgebra k C.val))).inv r))
        ⟨chartInclusion k fan h C y, ⟨y, trivial, rfl⟩⟩ := by
  let : IsOpenImmersion (chartInclusion k fan h C) := ho C
  have hne : Nonempty (chartInclusion k fan h C ''ᵁ (⊤ : (coneScheme k
      (fan.rational C.val C.property)).Opens)) :=
    ⟨⟨chartInclusion k fan h C y, ⟨y, trivial, rfl⟩⟩⟩
  refine (chartCoordinate_rationalValue k fan h ho C r).trans ?_
  exact (@Scheme.algebraMap_germ_eq_germToFunctionField
    (gluedFanScheme k fan h) inferInstance _ hne _
    (show chartInclusion k fan h C y ∈ chartInclusion k fan h C ''ᵁ ⊤ from
      ⟨y, trivial, rfl⟩)
    (((chartInclusion k fan h C).appIso ⊤).inv
      ((Scheme.ΓSpecIso (CommRingCat.of (coneCoordinateAlgebra k C.val))).inv r))).symm

omit ho hIntegral hTorusOpen in
/-- The affine tilde unit has the ordinary coefficient-ring section formula.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Modules/Tilde.lean, tilde.toTildeΓNatIso, tilde.toOpen, and tildeSelf; Scheme.ΓSpecIso_inv.
[relation] exact_api_coordinate_identity
[status] proved
[scope] Identifies the actual section of the structure module obtained from a coefficient ring element. No toric or geometric comparison hypothesis is used.
-/
theorem tildeUnitSection_value (A : CommRingCat.{u}) (r : A) :
    (((tilde.toTildeΓNatIso (R := A)).app (ModuleCat.of A A)).hom.hom r) =
      (Scheme.ΓSpecIso A).inv r := by
  rfl

omit ho hIntegral hTorusOpen in
/-- Tilde naturality sends a regular scalar section through the specified module homomorphism.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Modules/Tilde.lean, tilde.toOpen_map_app and tilde.toTildeΓNatIso; tildeUnitSection_value above.
[relation] exact_api_specialization
[status] proved
[scope] This is naturality for an actual module homomorphism out of A, expressed as equality of actual global sheaf sections. It does not assume the desired Laurent-value comparison.
-/
theorem tildeGeneratorSection_naturality (A : CommRingCat.{u}) (M : ModuleCat A)
    (g : ModuleCat.of A A ⟶ M) (r : A) :
    ((tilde.map g).app ⊤) ((Scheme.ΓSpecIso A).inv r) =
      (((tilde.toTildeΓNatIso (R := A)).app M).hom.hom (g.hom r)) := by
  exact ConcreteCategory.congr_hom (tilde.toOpen_map_app g ⊤) r

variable (R : RayEnumeration fan) (a : DivisorCoefficients R)
variable (data : LocalCartierData fan R a) (hc : chartCoverStatement k fan h)
variable (hu : localEquationsUnitOnOverlapStatement k fan h R a data ho)

/-- The fixed affine comparison sends an algebraic Cartier generator to the inverse geometric trivialization.

[source] CLS2011; Mathlib401d
[locator] CLS Theorem 4.2.8, pp.181-182; Proposition 4.3.3, p.190; Mathlib tilde.toOpen_map_app and the inverse laws of the actual comparison isomorphism.
[relation] derived_fixed_map_identity
[status] proved
[scope] This identifies the previously constructed affine section map on every element of the form chi(m_sigma) times a cone-coordinate polynomial. It uses the actual generator map and the actual local trivialization, not a newly chosen rank-one isomorphism.
-/
theorem toricLocalSectionComparison_generator (C : ConeIndex fan)
    (hgen : RaysGenerateCone R C.val) (r : coneCoordinateAlgebra k C.val) :
    (toricLocalSectionComparisonOfRayHull k fan h R a data ho hc hu C hgen).hom.hom
        (cartierGeneratorMap (k := k) R a C.val (data.linearPart C) (data.localEquation C) r) =
      ((toricChartTrivialization k fan h R a data ho hc hu C).inv.app ⊤)
        ((Scheme.ΓSpecIso (CommRingCat.of (coneCoordinateAlgebra k C.val))).inv r) := by
  let A := CommRingCat.of (coneCoordinateAlgebra k C.val)
  let M := ModuleCat.of (coneCoordinateAlgebra k C.val)
    (localSectionModule (k := k) R a C.val)
  let g : ModuleCat.of A A ⟶ M := ModuleCat.ofHom
    (cartierGeneratorMap (k := k) R a C.val (data.linearPart C) (data.localEquation C))
  let T := toricChartTrivialization k fan h R a data ho hc hu C
  let E := toricLocalComparisonIsoOfRayHull k fan h R a data ho hc hu C hgen
  let G := cartierGeneratorSheafMap (k := k) R a (fan.rational C.val C.property)
    (data.linearPart C) (data.localEquation C)
  let s := (Scheme.ΓSpecIso A).inv r
  have hn : G.app ⊤ s = ((tilde.toTildeΓNatIso (R := A)).app M).hom.hom (g.hom r) := by
    change (tilde.map g).app ⊤ s = _
    exact tildeGeneratorSection_naturality A M g r
  have he : T.inv ≫ E.hom = G := by
    change T.inv ≫ (T.hom ≫ G) = G
    exact T.inv_hom_id_assoc G
  have hesection : E.hom.app ⊤ (T.inv.app ⊤ s) = G.app ⊤ s :=
    congrArg (fun q => q.app ⊤ s) he
  have hcancel : E.inv.app ⊤ (E.hom.app ⊤ (T.inv.app ⊤ s)) = T.inv.app ⊤ s :=
    congrArg (fun q => q.app ⊤ (T.inv.app ⊤ s)) E.hom_inv_id
  change E.inv.app ⊤ (((tilde.toTildeΓNatIso (R := A)).app M).hom.hom (g.hom r)) =
    T.inv.app ⊤ s
  exact (congrArg (fun x => E.inv.app ⊤ x) hn.symm).trans
    ((congrArg (fun x => E.inv.app ⊤ x) hesection.symm).trans hcancel)

/-- The fixed local tilde comparison has its prescribed Laurent-polynomial value in the actual function field.

[source] CLS2011; Mathlib401d
[locator] CLS Theorem 4.2.8, pp.181-182; Proposition 4.3.3, p.190; equation (9.1.2), p.399, with the official p.398 Weil-divisor correction; the actual tilde naturality and open-immersion coordinate formulas proved above.
[relation] derived_geometric_comparison
[status] proved
[scope] Discharges toricLocalComparisonRationalFormulaStatement under the same independent ray-generation and existing scheme-geometry hypotheses. No chart-character regularity or desired local comparison formula is supplied as a premise.
-/
theorem toricLocalComparisonRationalFormula (C : ConeIndex fan)
    (hgen : RaysGenerateCone R C.val) :
    toricLocalComparisonRationalFormulaStatement k fan h R a data ho hc hu C hgen := by
  intro p
  let e := cartierGeneratorEquivOfRayHull (k := k) R a C.val hgen
    (data.linearPart C) (data.localEquation C)
  obtain ⟨r, rfl⟩ := e.surjective p
  have hgenSection := toricLocalSectionComparison_generator k fan h ho R a data hc hu C hgen r
  let y := genericPoint (coneScheme k (fan.rational C.val C.property))
  have htval := @cartierTrivialization_inv_value (gluedFanScheme k fan h)
    (coneScheme k (fan.rational C.val C.property)) hIntegral
    (toricCartierDivisor k fan h R a data ho hc hu) (chartInclusion k fan h C) (ho C)
    (localCharacterEquation k fan h R a data C)
    (toricCartier_represents k fan h R a data ho hc hu C) ⊤
    ((Scheme.ΓSpecIso (CommRingCat.of (coneCoordinateAlgebra k C.val))).inv r)
    ⟨y, trivial⟩
  have hcoord := chartCoordinate_germValue k fan h ho C r y
  refine (congrArg (toricChartSectionValue k fan h R a data ho hc hu C) hgenSection).trans
    (htval.trans ?_)
  have hunit : ((localCharacterEquation k fan h R a data C)⁻¹ :
      (gluedFanScheme k fan h).functionFieldˣ).val =
      rationalLaurentMap k (fanTorusInclusion k fan h) (chi (data.linearPart C)) := by
    change rationalLaurentMap k (fanTorusInclusion k fan h) (chi (- -data.linearPart C)) = _
    rw [neg_neg]
  exact (congrArg₂ (fun u v : (gluedFanScheme k fan h).functionField => u * v)
    hunit hcoord.symm).trans ((mul_comm _ _).trans
      ((rationalLaurentMap k (fanTorusInclusion k fan h)).map_mul
        (coneCoordinateInclusion C.val r) (chi (data.linearPart C))).symm)

omit ho hIntegral hTorusOpen in
/-- The cone coordinate algebra has exactly the Laurent polynomials supported in its dual semigroup as image.

[source] CLS2011; Mathlib401d
[locator] CLS Theorem 1.2.18, pp.30-31; Mathlib AddMonoidAlgebra.mapDomain_comapDomain and Finsupp.mapDomain_support.
[relation] derived_coordinate_algebra_identity
[status] proved
[scope] This is a proved characterization of the actual algebra-map range, independent of geometric regularity or Cartier data.
-/
theorem coneCoordinateInclusion_range_support (C : Cone n)
    (p : AddMonoidAlgebra k (Lattice n)) :
    (∃ r : coneCoordinateAlgebra k C, coneCoordinateInclusion C r = p) ↔
      ↑p.coeff.support ⊆ (dualSemigroup C : Set (Lattice n)) := by
  constructor
  · rintro ⟨r, rfl⟩ m hm
    have hm' : m ∈ (r.coeff.mapDomain ((dualSemigroup C).subtype)).support := hm
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hm')
    exact hv ▸ v.property
  · intro hp
    refine ⟨AddMonoidAlgebra.comapDomain (dualSemigroup C).subtype Subtype.val_injective p, ?_⟩
    exact AddMonoidAlgebra.mapDomain_comapDomain
      (fun m hm => ⟨⟨m, hp hm⟩, rfl⟩) Subtype.val_injective

omit ho hIntegral hTorusOpen in
/-- An actual Laurent character belongs to a cone coordinate algebra precisely when its exponent is in the dual cone.

[source] CLS2011; Mathlib401d
[locator] CLS Theorem 1.2.18, pp.30-31; the semigroup algebra's monomial basis; coneCoordinateInclusion_range_support above.
[relation] derived_coordinate_algebra_criterion
[status] proved
[scope] The converse uses the nonzero coefficient of the actual monomial, so the field hypothesis supplies nontriviality. No chart regularity theorem is an input.
-/
theorem coneCoordinateInclusion_character_iff (C : Cone n) (m : Lattice n) :
    (∃ r : coneCoordinateAlgebra k C, coneCoordinateInclusion C r = chi m) ↔
      realize m ∈ dualCone C := by
  constructor
  · intro hm
    have hs := (coneCoordinateInclusion_range_support k C (chi m)).mp hm
    exact hs (by simp [chi])
  · intro hm
    exact ⟨chi ⟨m, hm⟩, algebraMapOf_chi (dualSemigroup C).subtype ⟨m, hm⟩⟩

/-- A Laurent polynomial is regular on an actual affine chart exactly when it comes from its coordinate algebra.

[source] CLS2011; Stacks01X5; Mathlib401d
[locator] CLS Theorem 1.2.18, pp.30-31, and the local-section formula of Section 9.1, pp.398-399; Stacks Lemma 31.26.3, tag 01X5; CartierSheafStatements.regularOnSectionComparison.
[relation] derived_geometric_coordinate_criterion
[status] proved
[scope] Uses the proved recovery of a regular section from all regular germs, the actual ΓSpec isomorphism, and the proved coordinate/function-field map. It does not assume any coefficientwise regularity criterion or character regularity result.
-/
theorem chartLaurent_regularOn_iff (C : ConeIndex fan)
    (p : AddMonoidAlgebra k (Lattice n)) :
    letI : IsOpenImmersion (chartInclusion k fan h C) := ho C
    RegularOn (gluedFanScheme k fan h) (chartInclusion k fan h C ''ᵁ ⊤)
        (rationalLaurentMap k (fanTorusInclusion k fan h) p) ↔
      ∃ r : coneCoordinateAlgebra k C.val, coneCoordinateInclusion C.val r = p := by
  let : IsOpenImmersion (chartInclusion k fan h C) := ho C
  let U := chartInclusion k fan h C ''ᵁ (⊤ : ((chartDiagram k fan).obj C).Opens)
  let y : (chartDiagram k fan).obj C := Classical.choice (chartSchemeNonempty k fan C)
  have : Nonempty U := ⟨⟨chartInclusion k fan h C y, ⟨y, trivial, rfl⟩⟩⟩
  let A := CommRingCat.of (coneCoordinateAlgebra k C.val)
  let E : A ≅ Γ(gluedFanScheme k fan h, U) :=
    (Scheme.ΓSpecIso A).symm ≪≫ ((chartInclusion k fan h C).appIso ⊤).symm
  have hcoord (r : A) : rationalLaurentMap k (fanTorusInclusion k fan h)
      (coneCoordinateInclusion C.val r) =
      (gluedFanScheme k fan h).germToFunctionField U (E.hom r) :=
    chartCoordinate_rationalValue k fan h ho C r
  constructor
  · intro hp
    obtain ⟨s, hs⟩ := (regularOnSectionComparison (gluedFanScheme k fan h) U
      (rationalLaurentMap k (fanTorusInclusion k fan h) p)).mp hp
    refine ⟨E.inv s, (rationalLaurentMap_injective k (fanTorusInclusion k fan h)) ?_⟩
    exact (hcoord (E.inv s)).trans
      ((congrArg (fun z => (gluedFanScheme k fan h).germToFunctionField U z)
        (ConcreteCategory.congr_hom E.inv_hom_id s)).trans hs)
  · rintro ⟨r, rfl⟩
    exact (regularOnSectionComparison (gluedFanScheme k fan h) U
      (rationalLaurentMap k (fanTorusInclusion k fan h) (coneCoordinateInclusion C.val r))).mpr
        ⟨E.hom r, (hcoord r).symm⟩

/-- The geometric character-regularity target follows from the actual chart coordinate algebra.

[source] CLS2011; Mathlib401d
[locator] CLS Theorem 1.2.18, pp.30-31; local-character criterion in equation (9.1.2), p.399, specialized to the zero divisor; chartLaurent_regularOn_iff and coneCoordinateInclusion_character_iff above.
[relation] derived_geometric_criterion
[status] proved
[scope] Discharges characterRegularOnChartStatement for the actual glued fan scheme under the existing integral/open-chart/open-torus hypotheses. No ray-generation, Cartier, or completeness hypothesis is needed for this zero-divisor character criterion.
-/
theorem characterRegularOnChart (C : ConeIndex fan) (m : Lattice n) :
    characterRegularOnChartStatement k fan h ho C m := by
  let : IsOpenImmersion (chartInclusion k fan h C) := ho C
  have hopen : chartInclusion k fan h C ''ᵁ (⊤ : ((chartDiagram k fan).obj C).Opens) =
      chartOpen k fan h ho C := (chartInclusion k fan h C).image_top_eq_opensRange
  have hp : RegularOn (gluedFanScheme k fan h) (chartOpen k fan h ho C)
      (rationalLaurentMap k (fanTorusInclusion k fan h) (chi m)) ↔
      ∃ r : coneCoordinateAlgebra k C.val, coneCoordinateInclusion C.val r = chi m :=
    hopen ▸ chartLaurent_regularOn_iff k fan h ho C (chi m)
  exact hp.trans (coneCoordinateInclusion_character_iff k C.val m)

/-- The actual geometric Cartier-section condition for a monomial is the stated local divisor inequality.

[source] CLS2011
[locator] Theorem 4.2.8, pp.181-182; equation (9.1.2), p.399, with the official p.398 Weil-divisor correction.
[relation] derived_geometric_section_criterion
[status] proved
[scope] Discharges toricMonomialChartCriterionStatement using the independently named ray-generation condition and the character-regularity theorem proved in this module. No regularity conclusion is taken as an input.
-/
theorem toricMonomialChartCriterion (C : ConeIndex fan) (m : Lattice n)
    (hgen : RaysGenerateCone R C.val) :
    toricMonomialChartCriterionStatement k fan h R a data ho hc hu C m :=
  toricMonomialChartCriterion_of_characterRegularity k fan h R a data ho hc hu C m hgen
    (characterRegularOnChart k fan h ho C (m - data.linearPart C))

/-- The actual global Cartier sections have exactly the supported Laurent rational functions as image.

[source] CLS2011
[locator] Proposition 4.3.3, p.190, and equation (4.3.1), p.189; the affine comparison formula of Section 9.1, pp.398-399.
[relation] derived_geometric_global_comparison
[status] proved
[scope] Discharges the old global-image target. The only remaining inputs beyond the explicit glued-scheme and Cartier construction are the independent fan-ray generation statements; both the local rational formulas and chart-character regularity are now proved.
-/
theorem toricGlobalSectionImageOfRayHull
    (hgen : ∀ C : ConeIndex fan, RaysGenerateCone R C.val) :
    toricGlobalSectionImageStatement k fan h R a data ho hc hu :=
  toricGlobalSectionImage_of_localFormula k fan h R a data ho hc hu hgen
    (characterRegularOnChart k fan h ho)
    (fun C => toricLocalComparisonRationalFormula k fan h ho R a data hc hu C (hgen C))

/-- The fixed global comparison is surjective after supplying the proved character-regularity theorem.

[source] CLS2011
[locator] Proposition 4.3.3, p.190; the proved affine rational formula and global descent argument in ToricSheafComparisonStatements.
[relation] derived_geometric_global_comparison
[status] proved
[scope] Discharges the previous surjectivity target at the canonical proved regularity witness. The actual comparison map is unchanged; no surjectivity assumption is used.
-/
theorem toricGlobalSectionComparison_surjective_of_rayHull
    (hgen : ∀ C : ConeIndex fan, RaysGenerateCone R C.val) :
    toricGlobalSectionComparisonSurjectiveStatement k fan h R a data ho hc hu hgen
      (characterRegularOnChart k fan h ho) :=
  toricGlobalSectionComparison_surjective_of_localFormula k fan h R a data ho hc hu hgen
    (characterRegularOnChart k fan h ho)
    (fun C => toricLocalComparisonRationalFormula k fan h ho R a data hc hu C (hgen C))

/-- A concrete global linear equivalence realizes the toric divisor's lattice-section formula.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190; Theorem 4.2.8, pp.181-182; the fixed comparison constructed in ToricSheafComparisonStatements.
[relation] derived_geometric_construction
[status] definition
[scope] An actual linear equivalence to global sections of the actual Cartier sheaf, with scalar structures induced by the actual scheme structure map. It requires the stated scheme-gluing inputs and ray generation, but no desired regularity or bijectivity conclusion.
-/
def toricGlobalSectionEquivOfRayHull
    (hgen : ∀ C : ConeIndex fan, RaysGenerateCone R C.val) :
    sectionModule (k := k) R a ≃ₗ[k]
      Γ(toricDivisorSheaf k fan h R a data ho hc hu, ⊤) :=
  toricGlobalSectionEquivOfLocalFormula k fan h R a data ho hc hu hgen
    (characterRegularOnChart k fan h ho)
    (fun C => toricLocalComparisonRationalFormula k fan h ho R a data hc hu C (hgen C))

/-- The concrete global equivalence preserves the prescribed actual Laurent rational function.

[source] CLS2011
[locator] Proposition 4.3.3, p.190; toricGlobalSectionComparison_value and the local rational compatibility proved in this module.
[relation] derived_fixed_map_identity
[status] proved
[scope] Identifies the constructed equivalence inside the actual function field for every supported Laurent polynomial. This distinguishes the comparison from an arbitrary vector-space isomorphism.
-/
theorem toricGlobalSectionEquivOfRayHull_value
    (hgen : ∀ C : ConeIndex fan, RaysGenerateCone R C.val)
    (p : sectionModule (k := k) R a) :
    toricGlobalSectionValue k fan h R a data ho hc hu
        (toricGlobalSectionEquivOfRayHull k fan h ho R a data hc hu hgen p) =
      supportedLaurentValue k fan h R a p :=
  LinearMap.congr_fun
    (toricGlobalSectionComparison_value k fan h R a data ho hc hu hgen
      (characterRegularOnChart k fan h ho)) p

/-- The actual geometric global-section module has the divisor-polyhedron monomial basis.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190; Mathlib Module.Basis.map; the constructed global linear equivalence above.
[relation] derived_geometric_construction
[status] definition
[scope] The index set is the actual sectionExponents predicate. The basis exists for finite or infinite index sets and has its prescribed rational-character interpretation through the proved comparison formula.
-/
def toricGlobalSectionBasisOfRayHull
    (hgen : ∀ C : ConeIndex fan, RaysGenerateCone R C.val) :
    Module.Basis (sectionExponents R a) k
      Γ(toricDivisorSheaf k fan h R a data ho hc hu, ⊤) :=
  (sectionMonomialBasis (k := k) R a).map
    (toricGlobalSectionEquivOfRayHull k fan h ho R a data hc hu hgen)

/-- Finite divisor-polyhedron lattice support gives finite-dimensional actual geometric sections.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190, and Proposition 4.3.8, p.193; Mathlib Module.Finite.of_basis.
[relation] derived_geometric_consequence
[status] proved
[scope] Finiteness of the actual exponent set is an explicit combinatorial hypothesis. The theorem does not silently discharge the separate complete-fan boundedness theorem.
-/
theorem toricGlobalSections_finite_of_rayHull
    (hgen : ∀ C : ConeIndex fan, RaysGenerateCone R C.val)
    (hfinite : (sectionExponents R a).Finite) :
    Module.Finite k Γ(toricDivisorSheaf k fan h R a data ho hc hu, ⊤) := by
  let : Finite (sectionExponents R a) := hfinite.to_subtype
  exact Module.Finite.of_basis
    (toricGlobalSectionBasisOfRayHull k fan h ho R a data hc hu hgen)

/-- The actual geometric global-section finrank equals the cardinality of the lattice-section set.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190, and Proposition 4.3.8, p.193; Mathlib Module.finrank_eq_nat_card_basis.
[relation] derived_geometric_dimension_formula
[status] proved
[scope] With finite sectionExponents this is the ordinary lattice-point dimension count. Mathlib finrank and Nat.card both use zero for infinite objects; that convention is not an assertion of finite-dimensionality.
-/
theorem toricGlobalSections_finrank_of_rayHull
    (hgen : ∀ C : ConeIndex fan, RaysGenerateCone R C.val) :
    Module.finrank k Γ(toricDivisorSheaf k fan h R a data ho hc hu, ⊤) =
      Nat.card (sectionExponents R a) :=
  Module.finrank_eq_nat_card_basis
    (toricGlobalSectionBasisOfRayHull k fan h ho R a data hc hu hgen)

end Toric.ToricSheafComparisonProofs
