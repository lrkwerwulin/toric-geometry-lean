module
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Actual nearby and vanishing cycle complexes with rational coefficients
We use the actual pullback of exp : C -> C* along the potential. The nearby
complex is i^{-1} Rp_* p^{-1} K, represented by an actual injective resolution.
The specialization is induced by the actual pullback/pushforward adjunction
unit. Its unshifted mapping cone is the vanishing complex. Hypercohomology is
computed by the actual total right derived global-sections functor.
The same construction accepts bounded-below complexes, in particular Rj_*Q.
No arbitrary cohomology vector space or supplied vanishing-cycle operator is used.
Canonical mixed Hodge filtrations are NOT constructed in this module.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace Toric.PrzyjalkowskiVanishingCyclesStatements
/-- The category of actual rational-vector-space sheaves on a topological space.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
abbrev RationalSheaf (X : TopCat.{0}) := X.Sheaf (ModuleCat.{0} ℚ)
variable {X Y : TopCat.{0}} (f : X ⟶ Y)

/-- The actual direct image functor is additive, by its componentwise action.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] proved; proved implementation fact.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
instance pushAdd : (TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) f).Additive where
  map_add := by intros; rfl
/-- The actual inverse image functor is additive, using its left adjunction.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] proved; proved implementation fact.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
instance pullAdd : (TopCat.Sheaf.pullback (ModuleCat.{0} ℚ) f).Additive := by
  let : (TopCat.Sheaf.pullback (ModuleCat.{0} ℚ) f).IsLeftAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℚ) f).isLeftAdjoint
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (TopCat.Sheaf.pullback (ModuleCat.{0} ℚ) f)
  exact Functor.additive_of_preservesBinaryBiproducts _
variable (X) (w : C(X, ℂ))
/-- The zero fibre with its actual induced topology.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
abbrev ZeroFiber := {x : X // w x = 0}
/-- The actual pullback of the complex exponential covering along the potential.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
abbrev CoverSpace := {xz : X × ℂ // w xz.1 = Complex.exp xz.2}
/-- The inclusion of the zero fibre as a continuous map.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def zeroInclusion : TopCat.of (ZeroFiber X w) ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
/-- The projection from the actual exponential pullback.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def coverProjection : TopCat.of (CoverSpace X w) ⟶ X :=
  TopCat.ofHom ⟨fun xz => xz.val.1, continuous_fst.comp continuous_subtype_val⟩
/-- Actual inverse image to the zero fibre.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def restrictionFunctor : RationalSheaf X ⥤ RationalSheaf (TopCat.of (ZeroFiber X w)) :=
  TopCat.Sheaf.pullback (ModuleCat.{0} ℚ) (zeroInclusion X w)
/-- Actual direct image from the exponential pullback.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def coverPushFunctor : RationalSheaf (TopCat.of (CoverSpace X w)) ⥤ RationalSheaf X :=
  TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) (coverProjection X w)
/-- Actual inverse image to the exponential pullback.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def coverPullFunctor : RationalSheaf X ⥤ RationalSheaf (TopCat.of (CoverSpace X w)) :=
  TopCat.Sheaf.pullback (ModuleCat.{0} ℚ) (coverProjection X w)
/-- Additivity of the displayed actual sheaf functor.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] proved; proved implementation fact.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
instance restrictionFunctorAdditive : (restrictionFunctor X w).Additive := pullAdd _
/-- Additivity of the displayed actual sheaf functor.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] proved; proved implementation fact.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
instance coverPushFunctorAdditive : (coverPushFunctor X w).Additive := pushAdd _
/-- Additivity of the displayed actual sheaf functor.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] proved; proved implementation fact.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
instance coverPullFunctorAdditive : (coverPullFunctor X w).Additive := pullAdd _
/-- An injective-resolution representative of nearby cycles for a sheaf.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def nearbyNatComplex (K : RationalSheaf X) : CochainComplex (RationalSheaf (TopCat.of (ZeroFiber X w))) ℕ :=
  ((coverPushFunctor X w ⋙ restrictionFunctor X w).mapHomologicalComplex (.up ℕ)).obj
    (injectiveResolution ((coverPullFunctor X w).obj K)).cocomplex
/-- Actual specialization from the adjunction unit and resolution augmentation.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def specializationNat (K : RationalSheaf X) :
    (CochainComplex.single₀ _).obj ((restrictionFunctor X w).obj K) ⟶ nearbyNatComplex X w K :=
  (CochainComplex.single₀ _).map ((restrictionFunctor X w).map
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℚ) (coverProjection X w)).unit.app K)) ≫
  (HomologicalComplex.singleMapHomologicalComplex
    (coverPushFunctor X w ⋙ restrictionFunctor X w) (.up ℕ) 0).inv.app
      ((coverPullFunctor X w).obj K) ≫
  ((coverPushFunctor X w ⋙ restrictionFunctor X w).mapHomologicalComplex (.up ℕ)).map
    (injectiveResolution ((coverPullFunctor X w).obj K)).ι

/-- The nearby-cycle representative extended by zero to negative degrees.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def nearbyComplex (K : RationalSheaf X) : CochainComplex (RationalSheaf (TopCat.of (ZeroFiber X w))) ℤ :=
  (nearbyNatComplex X w K).extend ComplexShape.embeddingUpNat

/-- Specialization as a morphism of integer-indexed complexes.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def specialization (K : RationalSheaf X) :
    (HomologicalComplex.single _ (.up ℤ) 0).obj ((restrictionFunctor X w).obj K) ⟶
    nearbyComplex X w K :=
  (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat _ 0 0 rfl).inv ≫
  HomologicalComplex.extendMap (specializationNat X w K) ComplexShape.embeddingUpNat

/-- The unshifted actual mapping cone of specialization.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def vanishingComplex (K : RationalSheaf X) : CochainComplex (RationalSheaf (TopCat.of (ZeroFiber X w))) ℤ :=
  CochainComplex.mappingCone (specialization X w K)

/-- The standard actual localization defining the derived category of rational sheaves.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
instance sheafDerived (Z : TopCat.{0}) : HasDerivedCategory (RationalSheaf Z) :=
  HasDerivedCategory.standard _
/-- The standard actual localization for complexes of rational vector spaces.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
instance ratDerived : HasDerivedCategory (ModuleCat.{0} ℚ) :=
  HasDerivedCategory.standard _
/-- The sheaf vanishing-cycle complex as a bounded-below complex.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def vanishingPlus (K : RationalSheaf X) : CochainComplex.Plus (RationalSheaf (TopCat.of (ZeroFiber X w))) :=
  ⟨vanishingComplex X w K, ⟨-1, by
    have : (nearbyComplex X w K).IsStrictlyGE 0 := by
      dsimp [nearbyComplex]
      infer_instance
    apply CochainComplex.isStrictlyGE_mappingCone (specialization X w K) 0 0 (-1)
⟩⟩

/-- Actual global sections, evaluated at the entire topological space.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def rationalGlobalSections (Z : TopCat.{0}) : RationalSheaf Z ⥤ ModuleCat.{0} ℚ :=
  TopCat.Sheaf.forget (ModuleCat.{0} ℚ) Z ⋙
    (CategoryTheory.evaluation (TopologicalSpace.Opens Z)ᵒᵖ (ModuleCat.{0} ℚ)).obj
      (Opposite.op ⊤)
/-- Additivity of the displayed actual sheaf functor.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] proved; proved implementation fact.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
instance rationalGlobalSectionsAdd (Z : TopCat.{0}) : (rationalGlobalSections Z).Additive where
  map_add := by intros; rfl

/-- Actual hypercohomology via the total right derived global-sections functor.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def hypercohomology (Z : TopCat.{0}) (K : CochainComplex.Plus (RationalSheaf Z)) (n : ℤ) : ModuleCat.{0} ℚ :=
  (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℚ) n).obj
    ((rationalGlobalSections Z).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.{0,1,1}.obj K))

/-- Actual rational hypercohomology of vanishing cycles of a sheaf.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def vanishingHypercohomology (K : RationalSheaf X) (n : ℤ) : ModuleCat.{0} ℚ :=
  hypercohomology (TopCat.of (ZeroFiber X w)) (vanishingPlus X w K) n

/-- A genuine bounded-below injective complex and an actual quasi-isomorphism into it.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
structure InjectiveComplexResolution {Z : TopCat.{0}} (K : CochainComplex.Plus (RationalSheaf Z)) where
  target : CochainComplex.Plus (InjectiveObject (RationalSheaf Z))
  comparison : K ⟶ (InjectiveObject.ι (RationalSheaf Z)).mapCochainComplexPlus.obj target
  quasiIso : CochainComplex.Plus.quasiIso (RationalSheaf Z) comparison

/-- Existence of the actual complex resolution, proved from mathlib enough-injectives theory.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] proved; proved implementation fact.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
theorem existsInjectiveComplexResolution {Z : TopCat.{0}} (K : CochainComplex.Plus (RationalSheaf Z)) :
    Nonempty (InjectiveComplexResolution K) := by
  obtain ⟨n, hn⟩ := K.property
  let : K.obj.IsStrictlyGE n := hn
  obtain ⟨L, _, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  exact ⟨⟨L, i, hi⟩⟩

/-- A selected actual injective resolution, using the proved existence theorem.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def chosenComplexResolution {Z : TopCat.{0}} (K : CochainComplex.Plus (RationalSheaf Z)) :
    InjectiveComplexResolution K := Classical.choice (existsInjectiveComplexResolution K)

/-- The actual sheaf-valued complex underlying the chosen injective resolution.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def resolvedComplex {Z : TopCat.{0}} (K : CochainComplex.Plus (RationalSheaf Z)) : CochainComplex.Plus (RationalSheaf Z) :=
  (InjectiveObject.ι (RationalSheaf Z)).mapCochainComplexPlus.obj (chosenComplexResolution K).target

/-- Nearby cycles of an actual bounded-below complex.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def nearbyFromComplex (K : CochainComplex.Plus (RationalSheaf X)) :
    CochainComplex.Plus (RationalSheaf (TopCat.of (ZeroFiber X w))) :=
  (coverPushFunctor X w ⋙ restrictionFunctor X w).mapCochainComplexPlus.obj
    (resolvedComplex ((coverPullFunctor X w).mapCochainComplexPlus.obj K))

/-- The actual specialization morphism for a bounded-below complex.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def specializationFromComplex (K : CochainComplex.Plus (RationalSheaf X)) :
    (restrictionFunctor X w).mapCochainComplexPlus.obj K ⟶ nearbyFromComplex X w K := by
  let η : 𝟭 (RationalSheaf X) ⟶ coverPullFunctor X w ⋙ coverPushFunctor X w :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℚ) (coverProjection X w)).unit
  exact (restrictionFunctor X w).mapCochainComplexPlus.map
    (η.mapCochainComplexPlus.app K) ≫
      (coverPushFunctor X w ⋙ restrictionFunctor X w).mapCochainComplexPlus.map
        (chosenComplexResolution ((coverPullFunctor X w).mapCochainComplexPlus.obj K)).comparison

/-- Actual bounded-below mapping cone, with the unshifted vanishing-cycle convention.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def vanishingFromComplex (K : CochainComplex.Plus (RationalSheaf X)) :
    CochainComplex.Plus (RationalSheaf (TopCat.of (ZeroFiber X w))) := by
  refine ⟨CochainComplex.mappingCone (specializationFromComplex X w K).hom, ?_⟩
  let A := (restrictionFunctor X w).mapCochainComplexPlus.obj K
  let B := nearbyFromComplex X w K
  obtain ⟨a, ha⟩ := A.property
  obtain ⟨b, hb⟩ := B.property
  let : A.obj.IsStrictlyGE a := ha
  let : B.obj.IsStrictlyGE b := hb
  exact ⟨min (a-1) b, CochainComplex.isStrictlyGE_mappingCone
      (specializationFromComplex X w K).hom a b (min (a-1) b) (by omega) (by omega)⟩


/-- The constant rational sheaf, obtained by sheafifying the constant presheaf.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def constantRationalSheaf (Z : TopCat.{0}) : RationalSheaf Z :=
  (CategoryTheory.constantSheaf (Opens.grothendieckTopology Z)
    (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)

/-- An actual sheaf placed in degree zero.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def sheafAsComplex {Z : TopCat.{0}} (K : RationalSheaf Z) : CochainComplex.Plus (RationalSheaf Z) :=
  ⟨(HomologicalComplex.single _ (.up ℤ) 0).obj K, ⟨0, by infer_instance⟩⟩

/-- The actual constant rational sheaf in degree zero.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def rationalConstantComplex (Z : TopCat.{0}) : CochainComplex.Plus (RationalSheaf Z) :=
  sheafAsComplex (constantRationalSheaf Z)

/-- A concrete injective-resolution representative of Rj_*K.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def derivedDirectImageComplex {U Z : TopCat.{0}} (j : U ⟶ Z)
    (K : CochainComplex.Plus (RationalSheaf U)) : CochainComplex.Plus (RationalSheaf Z) :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) j).mapCochainComplexPlus.obj (resolvedComplex K)

/-- The actual shifted potential w minus the complex value.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def shiftedPotential (w : C(X, ℂ)) (lam : ℂ) : C(X, ℂ) :=
  ⟨fun x => w x - lam, w.continuous.sub continuous_const⟩

/-- The actual fibrewise hypercohomology used in Definition 6.12.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def complexVanishingHypercohomology (K : CochainComplex.Plus (RationalSheaf X)) (lam : ℂ) (n : ℤ) :
    ModuleCat.{0} ℚ :=
  hypercohomology (TopCat.of (ZeroFiber X (shiftedPotential X w lam)))
    (vanishingFromComplex X (shiftedPotential X w lam) K) n

/-- Actual constant-coefficient vanishing-cycle hypercohomology for Definition 6.12(i).

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def properVanishingHypercohomology (lam : ℂ) (n : ℤ) : ModuleCat.{0} ℚ :=
  complexVanishingHypercohomology X w (rationalConstantComplex X) lam n

/-- Actual vanishing-cycle hypercohomology with Rj_*Q coefficients for Definition 6.12(ii).

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12 and preceding paragraph; Gross–Katzarkov–Ruddat Definition 4.1, Section 4; mathlib derived functors and mapping cones.
[relation] actual_exponential_cover_derived_functor_mapping_cone_construction
[status] definition; actual construction.
[scope] Rational coefficients; the unshifted cone convention is explicit. No canonical mixed Hodge filtration is asserted.
-/
def openVanishingHypercohomology {U : TopCat.{0}} (j : U ⟶ X) (lam : ℂ) (n : ℤ) :
    ModuleCat.{0} ℚ :=
  complexVanishingHypercohomology X w
    (derivedDirectImageComplex j (rationalConstantComplex U)) lam n


/-- The actual exponential map with values in the punctured complex plane.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12; Gross–Katzarkov–Ruddat Definition 4.1; derived-functor comparison and universal exponential cover.
[relation] explicit_well_definedness_or_resolution_comparison
[status] definition; actual construction.
[scope] This is a proposition target about the constructed objects, not a supplied certificate or new axiom.
-/
def exponentialCover : ℂ → {z : ℂ // z ≠ 0} :=
  fun z => ⟨Complex.exp z, Complex.exp_ne_zero z⟩

/-- The precise covering-space properties used in the nearby-cycle construction.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12; Gross–Katzarkov–Ruddat Definition 4.1; derived-functor comparison and universal exponential cover.
[relation] explicit_well_definedness_or_resolution_comparison
[status] statement; target proposition, no proof supplied.
[scope] This is a proposition target about the constructed objects, not a supplied certificate or new axiom.
-/
def exponentialUniversalCoverStatement : Prop :=
  IsCoveringMap exponentialCover ∧ Function.Surjective exponentialCover ∧ SimplyConnectedSpace ℂ

/-- Exactness of the actual sheaf inverse-image functor.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12; Gross–Katzarkov–Ruddat Definition 4.1; derived-functor comparison and universal exponential cover.
[relation] explicit_well_definedness_or_resolution_comparison
[status] statement; target proposition, no proof supplied.
[scope] This is a proposition target about the constructed objects, not a supplied certificate or new axiom.
-/
def sheafInverseImageExactStatement {U Z : TopCat.{0}} (j : U ⟶ Z) : Prop :=
  PreservesFiniteLimits (TopCat.Sheaf.pullback (ModuleCat.{0} ℚ) j) ∧
    PreservesFiniteColimits (TopCat.Sheaf.pullback (ModuleCat.{0} ℚ) j)

/-- Left exactness of the actual sheaf direct-image functor.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12; Gross–Katzarkov–Ruddat Definition 4.1; derived-functor comparison and universal exponential cover.
[relation] explicit_well_definedness_or_resolution_comparison
[status] statement; target proposition, no proof supplied.
[scope] This is a proposition target about the constructed objects, not a supplied certificate or new axiom.
-/
def sheafDirectImageLeftExactStatement {U Z : TopCat.{0}} (j : U ⟶ Z) : Prop :=
  PreservesFiniteLimits (TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) j)

/-- Left exactness of actual global sections.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12; Gross–Katzarkov–Ruddat Definition 4.1; derived-functor comparison and universal exponential cover.
[relation] explicit_well_definedness_or_resolution_comparison
[status] statement; target proposition, no proof supplied.
[scope] This is a proposition target about the constructed objects, not a supplied certificate or new axiom.
-/
def rationalGlobalSectionsLeftExactStatement (Z : TopCat.{0}) : Prop :=
  PreservesFiniteLimits (rationalGlobalSections Z)

/-- The sheaf-only and full-complex constructions define isomorphic vanishing objects.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12; Gross–Katzarkov–Ruddat Definition 4.1; derived-functor comparison and universal exponential cover.
[relation] explicit_well_definedness_or_resolution_comparison
[status] statement; target proposition, no proof supplied.
[scope] This is a proposition target about the constructed objects, not a supplied certificate or new axiom.
-/
def sheafComplexVanishingComparisonStatement (K : RationalSheaf X) : Prop :=
  letI : HasDerivedCategory.{1} (RationalSheaf (TopCat.of (ZeroFiber X w))) :=
    sheafDerived (TopCat.of (ZeroFiber X w))
  Nonempty (DerivedCategory.Plus.Q.{0,1,1}.obj (vanishingPlus X w K) ≅
    DerivedCategory.Plus.Q.{0,1,1}.obj (vanishingFromComplex X w (sheafAsComplex K)))

/-- Nearby and vanishing objects are invariant under a quasi-isomorphism of coefficient complexes.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12; Gross–Katzarkov–Ruddat Definition 4.1; derived-functor comparison and universal exponential cover.
[relation] explicit_well_definedness_or_resolution_comparison
[status] statement; target proposition, no proof supplied.
[scope] This is a proposition target about the constructed objects, not a supplied certificate or new axiom.
-/
def cycleComplexQuasiIsomorphismInvariantStatement
    (K L : CochainComplex.Plus (RationalSheaf X)) (u : K ⟶ L)
    (_hu : CochainComplex.Plus.quasiIso (RationalSheaf X) u) : Prop :=
  letI : HasDerivedCategory.{1} (RationalSheaf (TopCat.of (ZeroFiber X w))) :=
    sheafDerived (TopCat.of (ZeroFiber X w))
  Nonempty (DerivedCategory.Plus.Q.{0,1,1}.obj (nearbyFromComplex X w K) ≅
    DerivedCategory.Plus.Q.{0,1,1}.obj (nearbyFromComplex X w L)) ∧
  Nonempty (DerivedCategory.Plus.Q.{0,1,1}.obj (vanishingFromComplex X w K) ≅
    DerivedCategory.Plus.Q.{0,1,1}.obj (vanishingFromComplex X w L))

/-- Actual hypercohomology is invariant under quasi-isomorphism.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12; Gross–Katzarkov–Ruddat Definition 4.1; derived-functor comparison and universal exponential cover.
[relation] explicit_well_definedness_or_resolution_comparison
[status] statement; target proposition, no proof supplied.
[scope] This is a proposition target about the constructed objects, not a supplied certificate or new axiom.
-/
def hypercohomologyQuasiIsomorphismStatement {Z : TopCat.{0}}
    (K L : CochainComplex.Plus (RationalSheaf Z)) (u : K ⟶ L)
    (_hu : CochainComplex.Plus.quasiIso (RationalSheaf Z) u) (n : ℤ) : Prop :=
  Nonempty (hypercohomology Z K n ≅ hypercohomology Z L n)

/-- Vanishing-cycle hypercohomology vanishes below the coefficient lower bound minus one.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12; Gross–Katzarkov–Ruddat Definition 4.1; derived-functor comparison and universal exponential cover.
[relation] explicit_well_definedness_or_resolution_comparison
[status] statement; target proposition, no proof supplied.
[scope] This is a proposition target about the constructed objects, not a supplied certificate or new axiom.
-/
def vanishingLowerBoundStatement (K : CochainComplex.Plus (RationalSheaf X))
    (a : ℤ) (_ha : K.obj.IsStrictlyGE a) (lam : ℂ) (n : ℤ) (_hn : n < a-1) : Prop :=
  Subsingleton (complexVanishingHypercohomology X w K lam n)

/-- Constant-coefficient vanishing cycles vanish for a locally invertible potential.

[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12; Gross–Katzarkov–Ruddat Definition 4.1; derived-functor comparison and universal exponential cover.
[relation] explicit_well_definedness_or_resolution_comparison
[status] statement; target proposition, no proof supplied.
[scope] This is a proposition target about the constructed objects, not a supplied certificate or new axiom.
-/
def locallyInvertibleVanishingStatement (_hw : IsLocalHomeomorph w)
    (lam : ℂ) (n : ℤ) : Prop :=
  Subsingleton (properVanishingHypercohomology X w lam n)

end Toric.PrzyjalkowskiVanishingCyclesStatements
