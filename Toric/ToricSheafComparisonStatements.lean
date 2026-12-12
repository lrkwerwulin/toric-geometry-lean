module
public import Toric.ToricCartierStatements
public import Toric.CartierSheafStatements
public import Toric.DivisorialModuleStatements

/-!
# Actual toric Cartier sheaves and their Laurent-module comparisons

The Cartier divisor assembled from local character equations now has an actual
sheaf O(D). The affine comparisons below use the same integral local part
m_sigma on both sides: the divisor equation is chi(-m_sigma), and the
combinatorial section-module generator is chi(m_sigma).

The resulting maps are concrete maps between existing Mathlib sheaves and
modules. Their canonical formulas in the common function field are kept
separate from the existence of an isomorphism between locally free objects.
The geometric character-regularity and chart-comparison targets remain named
statements, not axioms or hidden fields of a fan.

The global comparison is an actual linear map with its scalar structure
induced by the fan scheme's structure morphism. Its rational-value formula
and injectivity are proved from independent chart-character regularity and
ray generation. The remaining affine rational-formula targets imply its
surjectivity, a genuine monomial basis of geometric global sections, and
the usual finite lattice-point dimension count.

Primary reference: CLS2011, Theorem 4.2.8, pp.181-182; Proposition 4.3.3,
p.190; Theorem 6.0.18, p.253; equation (9.1.2), pp.398-399, with the official
2025-06-27 correction on p.398 from Cartier to Weil for the local weight formula.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

namespace Toric.ToricSheafComparisonStatements

open FanoMirrorStatements PolytopeSupportStatements FanSchemeStatements
open ToricBoundaryStatements ToricCartierStatements CartierDivisorStatements
open CartierSheafStatements DivisorialModuleStatements

universe u
variable {n : ℕ}

/-- A local Cartier equation trivializes the sheaf after restriction along any open immersion.

[source] Stacks02AR; Stacks01X5; CLS2011; Mathlib401d
[locator] Stacks Definition 111.49.1(7), tag 02AR, and Lemma 31.26.3, tag 01X5; CLS Theorem 6.0.18, p.253; Mathlib/AlgebraicGeometry/Restrict.lean, Scheme.Hom.isoOpensRange; Modules/Sheaf.lean, restrictFunctorComp and restrictFunctorCongr.
[relation] derived_implementation
[status] definition
[scope] An actual isomorphism on the source scheme of the open immersion. It transports the proved local-equation trivialization through the canonical image-open isomorphism; no freeness assumption is supplied.
-/
def cartierTrivializationAlongOpenImmersion {X Y : Scheme.{u}} [IsIntegral X]
    (D : CartierDivisor X) (j : Y ⟶ X) [IsOpenImmersion j]
    (f : X.functionFieldˣ) (hf : RepresentsOn X D j.opensRange f) :
    (cartierSheaf X D).restrict j ≅ SheafOfModules.unit Y.ringCatSheaf :=
  ((Scheme.Modules.restrictFunctorCongr j.isoOpensRange_hom_ι).app
    (cartierSheaf X D)).symm ≪≫
    (Scheme.Modules.restrictFunctorComp j.isoOpensRange.hom j.opensRange.ι).app
      (cartierSheaf X D) ≪≫
    (Scheme.Modules.restrictFunctor j.isoOpensRange.hom).mapIso
      (cartierRestrictTrivialization X D j.opensRange f hf) ≪≫
    Scheme.Modules.restrictUnitIso j.isoOpensRange.hom

variable (k : Type u) [Field k] (fan : FiniteRationalFan n)
variable (h : HasColimit (chartDiagram k fan))
variable (R : RayEnumeration fan) (a : DivisorCoefficients R)
variable (data : LocalCartierData fan R a)
variable [IsIntegral (gluedFanScheme k fan h)] [IsOpenImmersion (fanTorusInclusion k fan h)]
variable (ho : chartOpenImmersionStatement k fan h) (hc : chartCoverStatement k fan h)
variable (hu : localEquationsUnitOnOverlapStatement k fan h R a data ho)

/-- The actual module sheaf of the assembled toric Cartier divisor.

[source] CLS2011; Stacks02AR; Stacks01X5
[locator] CLS Theorem 4.2.8, pp.181-182, and Theorem 6.0.18, p.253; Stacks Definition 111.49.1(7), tag 02AR, and Lemma 31.26.3, tag 01X5.
[relation] field_generalized_implementation
[status] definition
[scope] The colimit, integral scheme, torus openness, chart openness, chart cover and overlap-unit comparison remain explicit hypotheses. The output is an actual (gluedFanScheme k fan h).Modules object from the previously proved Cartier construction.
-/
def toricDivisorSheaf : (gluedFanScheme k fan h).Modules :=
  cartierSheaf (gluedFanScheme k fan h) (toricCartierDivisor k fan h R a data ho hc hu)

/-- Local freeness of the actual toric divisor sheaf follows from its Cartier construction.

[source] CLS2011; Mathlib401d
[locator] CLS Theorem 6.0.18, p.253; Toric/CartierSheafStatements.lean, cartierSheafIsLocallyFree; Mathlib/Algebra/Category/ModuleCat/Sheaf/LocallyFree.lean, SheafOfModules.IsLocallyFree.
[relation] exact_api_specialization
[status] proved
[scope] The existing local-freeness class is instantiated for the actual toric sheaf. The explicit geometric inputs used to assemble the divisor are retained.
-/
instance toricDivisorSheafIsLocallyFree :
    (toricDivisorSheaf k fan h R a data ho hc hu).IsLocallyFree :=
  cartierSheafIsLocallyFree (gluedFanScheme k fan h) (toricCartierDivisor k fan h R a data ho hc hu)

/-- The actual restriction of the toric divisor sheaf to the specified affine chart.

[source] CLS2011; Mathlib401d
[locator] CLS Theorem 3.1.5, pp.107-108, and Theorem 4.2.8, p.181; Mathlib/AlgebraicGeometry/Modules/Sheaf.lean, Scheme.Modules.restrict.
[relation] field_generalized_implementation
[status] definition
[scope] Restricts along the prescribed chartInclusion map, using the independent chart-open-immersion proof. The chart is the existing dual-cone semigroup Spec.
-/
def toricDivisorChartSheaf (C : ConeIndex fan) :
    (coneScheme k (fan.rational C.val C.property)).Modules :=
  @Scheme.Modules.restrict _ _ (toricDivisorSheaf k fan h R a data ho hc hu)
    (chartInclusion k fan h C) (ho C)

/-- The prescribed character local equation gives an actual affine-chart trivialization.

[source] CLS2011; Stacks02AR; Stacks01X5
[locator] CLS Theorem 4.2.8(c)-(d), pp.181-182, and Theorem 6.0.18, p.253; Stacks Definition 111.49.1(7), tag 02AR, and Lemma 31.26.3, tag 01X5.
[relation] field_generalized_implementation
[status] definition
[scope] The actual equation is chi(-m_sigma). This trivialization uses the proved represents law of the assembled divisor; no equality with a Laurent section module is assumed.
-/
def toricChartTrivialization (C : ConeIndex fan) :
    toricDivisorChartSheaf k fan h R a data ho hc hu C ≅
      localStructureModuleSheaf (k := k) (fan.rational C.val C.property) := by
  letI : IsOpenImmersion (chartInclusion k fan h C) := ho C
  exact cartierTrivializationAlongOpenImmersion
    (toricCartierDivisor k fan h R a data ho hc hu) (chartInclusion k fan h C)
    (localCharacterEquation k fan h R a data C)
    (toricCartier_represents k fan h R a data ho hc hu C)

/-- The concrete comparison morphism from the geometric Cartier sheaf to the Laurent tilde sheaf.

[source] CLS2011; Mathlib401d
[locator] CLS Theorem 4.2.8, p.181; Proposition 4.3.3, p.190; equation (9.1.2), p.399, with official p.398 errata; Mathlib AlgebraicGeometry.tilde.map.
[relation] derived_comparison_map
[status] definition
[scope] The map first multiplies by the local equation in the geometric sheaf, then uses the specified Laurent generator chi(m_sigma). It exists without assuming bijectivity or ray generation. Its function-field formula remains a separate target.
-/
def toricLocalComparisonMap (C : ConeIndex fan) :
    toricDivisorChartSheaf k fan h R a data ho hc hu C ⟶
      localDivisorialSheaf (k := k) R a (fan.rational C.val C.property) :=
  (toricChartTrivialization k fan h R a data ho hc hu C).hom ≫
    cartierGeneratorSheafMap (k := k) R a (fan.rational C.val C.property)
      (data.linearPart C) (data.localEquation C)

/-- The prescribed generator morphism is an isomorphism under the independent ray-generation theorem.

[source] CLS2011; Mathlib401d
[locator] CLS Lemma 1.2.15, p.29; Theorem 4.2.8, p.181; equation (9.1.2), p.399; Toric/DivisorialModuleStatements.lean, cartierSheafIsoOfRayHull.
[relation] derived_implementation
[status] proved
[scope] This proves the isomorphism property of the previously constructed map using a concrete cone-generation hypothesis, not a bijectivity certificate supplied by the caller.
-/
theorem toricLocalComparisonMap_isIso_of_rayHull (C : ConeIndex fan)
    (hgen : RaysGenerateCone R C.val) :
    IsIso (toricLocalComparisonMap k fan h R a data ho hc hu C) := by
  let e := cartierSheafIsoOfRayHull (k := k) R a (fan.rational C.val C.property)
    hgen (data.linearPart C) (data.localEquation C)
  have hg : IsIso (cartierGeneratorSheafMap (k := k) R a
      (fan.rational C.val C.property) (data.linearPart C) (data.localEquation C)) := by
    change IsIso e.hom
    exact e.isIso_hom
  change IsIso ((toricChartTrivialization k fan h R a data ho hc hu C).hom ≫
    cartierGeneratorSheafMap (k := k) R a (fan.rational C.val C.property)
      (data.linearPart C) (data.localEquation C))
  exact IsIso.comp_isIso

/-- The concrete comparison map as an actual affine sheaf isomorphism under ray generation.

[source] CLS2011; Mathlib401d
[locator] CLS Theorem 4.2.8, p.181; Proposition 4.3.3, p.190; equation (9.1.2), p.399; CategoryTheory.asIso.
[relation] derived_comparison_isomorphism
[status] definition
[scope] Packages the proved isomorphism property of the fixed comparison map. It is not an arbitrary chosen isomorphism between two rank-one objects.
-/
def toricLocalComparisonIsoOfRayHull (C : ConeIndex fan) (hgen : RaysGenerateCone R C.val) :
    toricDivisorChartSheaf k fan h R a data ho hc hu C ≅
      localDivisorialSheaf (k := k) R a (fan.rational C.val C.property) :=
  @asIso _ _ _ _ (toricLocalComparisonMap k fan h R a data ho hc hu C)
    (toricLocalComparisonMap_isIso_of_rayHull k fan h R a data ho hc hu C hgen)

/-- The fixed affine geometric-to-Laurent comparison is an isomorphism for every fan chart.

[source] CLS2011
[locator] Theorem 4.2.8, p.181; Proposition 4.3.3, p.190; equation (9.1.2), p.399, with official p.398 errata.
[relation] field_generalized_comparison_target
[status] statement
[scope] The intended theorem retains the original fan hypotheses and does not add ray generation as a premise; the conditional construction above exposes precisely that remaining combinatorial bridge.
-/
def toricLocalComparisonIsIsoStatement (C : ConeIndex fan) : Prop :=
  IsIso (toricLocalComparisonMap k fan h R a data ho hc hu C)

/-- The corresponding actual affine global-section module isomorphism.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190, and equation (9.1.2), p.399; Mathlib/AlgebraicGeometry/Modules/Tilde.lean, moduleSpecΓFunctor and tilde.toTildeΓNatIso.
[relation] derived_affine_module_comparison
[status] definition
[scope] An isomorphism over the actual semigroup coordinate algebra. Its underlying function-field formula will be stated explicitly, rather than inferred merely from isomorphism existence.
-/
def toricLocalSectionComparisonOfRayHull (C : ConeIndex fan)
    (hgen : RaysGenerateCone R C.val) :
    ModuleCat.of (coneCoordinateAlgebra k C.val) (localSectionModule (k := k) R a C.val) ≅
      moduleSpecΓFunctor.obj (toricDivisorChartSheaf k fan h R a data ho hc hu C) :=
  localModuleSectionsIso (k := k) R a (fan.rational C.val C.property) ≪≫
    moduleSpecΓFunctor.mapIso
      (toricLocalComparisonIsoOfRayHull k fan h R a data ho hc hu C hgen).symm

/-- The actual Laurent-to-function-field map is injective.

[source] CLS2011; Mathlib401d
[locator] CLS Section 4.1, before Proposition 4.1.1, p.171; Mathlib Scheme.ΓSpecIso, Scheme.Hom.appIso, ConcreteCategory.bijective_of_isIso, and Scheme.germToFunctionField_injective.
[relation] derived_implementation
[status] proved
[scope] Proved for any integral scheme with the specified open torus, by composing two actual section-ring isomorphisms and the injective generic germ. No arbitrary field embedding is supplied.
-/
theorem rationalLaurentMap_injective {X : Scheme.{u}} [IsIntegral X]
    (j : torusScheme k n ⟶ X) [IsOpenImmersion j] :
    Function.Injective (rationalLaurentMap k j) := by
  let t : torusScheme k n := Classical.choice (inferInstance : Nonempty (torusScheme k n))
  let : Nonempty (j ''ᵁ (⊤ : (torusScheme k n).Opens)) :=
    ⟨⟨j t, ⟨t, trivial, rfl⟩⟩⟩
  change Function.Injective (fun p => X.germToFunctionField (j ''ᵁ ⊤)
    ((j.appIso ⊤).inv ((Scheme.ΓSpecIso
      (CommRingCat.of (AddMonoidAlgebra k (Lattice n)))).inv p)))
  exact (X.germToFunctionField_injective _).comp
    ((ConcreteCategory.bijective_of_isIso (j.appIso ⊤).inv).1.comp
      (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k (Lattice n)))).inv).1)

/-- Evaluate an actual Cartier section at one point of its nonempty open domain.

[source] Stacks01X5; Stacks02AR
[locator] Stacks Lemma 31.26.3, tag 01X5; Definition 111.49.1(7), tag 02AR; Toric/CartierSheafStatements.lean, cartierSections.
[relation] derived_implementation
[status] definition
[scope] The sections are explicitly constant rational-value functions. A point is an explicit argument, so no evaluation of an empty-domain section into the nontrivial function field is introduced.
-/
def cartierSectionValue {X : Scheme.{u}} [IsIntegral X] (D : CartierDivisor X)
    (U : X.Opens) (x : U) : Γ(cartierSheaf X D, U) →+ X.functionField where
  toFun s := (show cartierSections X D U from s).val x
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The rational value determines a Cartier section on a nonempty open set.

[source] Stacks01X5; Stacks02AR
[locator] Stacks Lemma 31.26.3, tag 01X5; Definition 111.49.1(7), tag 02AR; explicit constant-function implementation of CartierSheafStatements.
[relation] derived_implementation
[status] proved
[scope] Injectivity follows from the proved constancy condition, not from a new regularity or separatedness hypothesis.
-/
theorem cartierSectionValue_injective {X : Scheme.{u}} [IsIntegral X]
    (D : CartierDivisor X) (U : X.Opens) (x : U) :
    Function.Injective (cartierSectionValue D U x) := by
  intro s t hst
  change cartierSections X D U at s t
  apply Subtype.ext
  funext y
  exact (s.property.1 y x).trans (hst.trans (t.property.1 x y))

/-- The global sections of the actual toric divisor sheaf inject into its function field.

[source] CLS2011; Stacks01X5
[locator] CLS Equation (4.0.6), p.167, and Proposition 4.3.3, p.190; Stacks Lemma 31.26.3, tag 01X5.
[relation] derived_implementation
[status] definition
[scope] Evaluates at the actual generic point of the integral fan scheme. This is an additive map of actual global sections, before the Laurent-image theorem or a coefficient-field linearity refinement.
-/
def toricGlobalSectionValue :
    Γ(toricDivisorSheaf k fan h R a data ho hc hu, ⊤) →+
      (gluedFanScheme k fan h).functionField :=
  cartierSectionValue (toricCartierDivisor k fan h R a data ho hc hu) ⊤
    ⟨genericPoint (gluedFanScheme k fan h), trivial⟩

/-- The global rational-value map is injective.

[source] CLS2011; Stacks01X5
[locator] CLS Equation (4.0.6), p.167; Stacks Lemma 31.26.3, tag 01X5; cartierSectionValue_injective above.
[relation] derived_implementation
[status] proved
[scope] The actual global-section group is faithfully represented inside the actual function field; the supported-Laurent image equality is a distinct statement.
-/
theorem toricGlobalSectionValue_injective :
    Function.Injective (toricGlobalSectionValue k fan h R a data ho hc hu) :=
  cartierSectionValue_injective (toricCartierDivisor k fan h R a data ho hc hu) ⊤
    ⟨genericPoint (gluedFanScheme k fan h), trivial⟩

/-- The supported Laurent module maps to actual rational functions through the open torus.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190, and Section 4.1, p.171; Toric/ToricBoundaryStatements.lean, rationalLaurentMap; Submodule.subtype.
[relation] derived_implementation
[status] definition
[scope] An actual additive map on the previously constructed k-submodule of k[M]. Its codomain is the scheme function field, not a formal Laurent copy.
-/
def supportedLaurentValue : sectionModule (k := k) R a →+
    (gluedFanScheme k fan h).functionField :=
  (rationalLaurentMap k (fanTorusInclusion k fan h)).toAddMonoidHom.comp
    (sectionModule (k := k) R a).subtype.toAddMonoidHom

/-- The prescribed Laurent map on the supported module is injective.

[source] CLS2011; Mathlib401d
[locator] CLS Section 4.1, p.171, and Proposition 4.3.3, p.190; rationalLaurentMap_injective above and the actual submodule inclusion.
[relation] derived_implementation
[status] proved
[scope] This proves faithfulness of the formal Laurent realization without assuming the geometric global-section formula.
-/
theorem supportedLaurentValue_injective :
    Function.Injective (supportedLaurentValue k fan h R a) :=
  (rationalLaurentMap_injective k (fanTorusInclusion k fan h)).comp Subtype.val_injective

/-- The global section formula as equality of two actual subgroups of the common function field.

[source] CLS2011
[locator] Proposition 4.3.3, p.190, using the coefficient inequalities in equation (4.3.1), p.189.
[relation] field_generalized_geometric_comparison
[status] statement
[scope] Both maps and both ranges are constructed independently. This is the missing equality between actual geometric global sections and the actual supported Laurent module, with no arbitrary identification of their ambient spaces.
-/
def toricGlobalSectionImageStatement : Prop :=
  (toricGlobalSectionValue k fan h R a data ho hc hu).range =
    (supportedLaurentValue k fan h R a).range

/-- An actual rational value for a section of the geometric affine-chart module.

[source] CLS2011; Stacks01X5; Mathlib401d
[locator] CLS Section 9.1, pp.398-399, equation (9.1.2); Stacks Lemma 31.26.3, tag 01X5; Mathlib Scheme.Modules.restrictAppIso and moduleSpecΓFunctor.
[relation] derived_implementation
[status] definition
[scope] Evaluates the restricted section at the image of the affine chart's generic point. This retains the actual chart map and the actual function field of the glued scheme.
-/
def toricChartSectionValue (C : ConeIndex fan) :
    moduleSpecΓFunctor.obj (toricDivisorChartSheaf k fan h R a data ho hc hu C) →+
      (gluedFanScheme k fan h).functionField := by
  letI : IsOpenImmersion (chartInclusion k fan h C) := ho C
  let j := chartInclusion k fan h C
  let x := genericPoint (coneScheme k (fan.rational C.val C.property))
  exact cartierSectionValue (toricCartierDivisor k fan h R a data ho hc hu)
    (j ''ᵁ ⊤) ⟨j x, ⟨x, trivial, rfl⟩⟩

/-- The actual affine comparison has the prescribed Laurent-polynomial formula in the function field.

[source] CLS2011
[locator] Proposition 4.3.3, p.190; local decomposition before equation (9.1.2), pp.398-399; Theorem 4.2.8 local equation signs, pp.181-182.
[relation] field_generalized_geometric_comparison
[status] statement
[scope] This target compares the fixed constructed map with the actual rationalLaurentMap on every polynomial. An isomorphism of rank-one modules alone does not discharge this formula.
-/
def toricLocalComparisonRationalFormulaStatement (C : ConeIndex fan)
    (hgen : RaysGenerateCone R C.val) : Prop :=
  ∀ p : localSectionModule (k := k) R a C.val,
    toricChartSectionValue k fan h R a data ho hc hu C
      ((toricLocalSectionComparisonOfRayHull k fan h R a data ho hc hu C hgen).hom.hom p) =
      rationalLaurentMap k (fanTorusInclusion k fan h) p.val

/-- The local geometric monomial condition is exactly the prescribed ray inequalities.

[source] CLS2011
[locator] Equation (9.1.2), p.399, and the local decomposition on p.398, with the official p.398 Weil-divisor correction; Theorem 4.2.8, pp.181-182.
[relation] field_generalized_geometric_comparison
[status] statement
[scope] The left side is the actual local-ring condition for the assembled geometric Cartier sheaf. The right side is independently defined from the primitive ray pairings.
-/
def toricMonomialChartCriterionStatement (C : ConeIndex fan) (m : Lattice n) : Prop :=
  CartierRegular (gluedFanScheme k fan h) (toricCartierDivisor k fan h R a data ho hc hu)
    (U := chartOpen k fan h ho C)
    (fun _ => (rationalCharacterUnit k (fanTorusInclusion k fan h) m :
      (gluedFanScheme k fan h).functionField)) ↔
    m ∈ localSectionExponents R a C.val

/-- The monomial criterion follows from the independent character-regularity and ray-generation bridges.

[source] CLS2011
[locator] Lemma 1.2.15, p.29; Theorem 4.2.8, pp.181-182; Section 4.3, p.189; equation (9.1.2), p.399.
[relation] derived
[status] proved
[scope] The geometric input is characterRegularOnChartStatement for m-m_sigma, not the desired section criterion itself. The proof uses the already constructed divisor equation chi(-m_sigma) and the independently proved conditional exponent equivalence.
-/
theorem toricMonomialChartCriterion_of_characterRegularity (C : ConeIndex fan)
    (m : Lattice n) (hgen : RaysGenerateCone R C.val)
    (hreg : characterRegularOnChartStatement k fan h ho C (m - data.linearPart C)) :
    toricMonomialChartCriterionStatement k fan h R a data ho hc hu C m := by
  let D := toricCartierDivisor k fan h R a data ho hc hu
  let U := chartOpen k fan h ho C
  let f := localCharacterEquation k fan h R a data C
  let c := rationalCharacterUnit k (fanTorusInclusion k fan h) m
  let b := rationalCharacterUnit k (fanTorusInclusion k fan h) (m - data.linearPart C)
  have hrep : RepresentsOn (gluedFanScheme k fan h) D U f :=
    toricCartier_represents k fan h R a data ho hc hu C
  have hprod : f * c = b := by
    change rationalCharacterUnit k (fanTorusInclusion k fan h) (-data.linearPart C) *
      rationalCharacterUnit k (fanTorusInclusion k fan h) m = _
    rw [← rationalCharacterUnit_add]
    congr 1
    abel
  have hprodval : (f : (gluedFanScheme k fan h).functionField) * c = b :=
    congrArg Units.val hprod
  have hlocal : CartierRegular (gluedFanScheme k fan h) D
      (U := U) (fun _ => (c : (gluedFanScheme k fan h).functionField)) ↔
      RegularOn (gluedFanScheme k fan h) U (b : (gluedFanScheme k fan h).functionField) := by
    refine (cartierRegular_iff_of_represents (gluedFanScheme k fan h) D U f hrep
      (fun _ => (c : (gluedFanScheme k fan h).functionField))).trans ?_
    constructor
    · intro hs x hx
      have hx' := hs ⟨x, hx⟩
      simpa only [hprodval] using hx'
    · intro hs x
      simpa only [hprodval] using hs x.val x.property
  have hex : realize (m - data.linearPart C) ∈ dualCone C.val ↔
      m ∈ localSectionExponents R a C.val := by
    let e := cartierExponentEquivOfRayHull R a C.val hgen
      (data.linearPart C) (data.localEquation C)
    constructor
    · intro hm
      have hs : data.linearPart C + (m - data.linearPart C) ∈
          localSectionExponents R a C.val := (e ⟨m - data.linearPart C, hm⟩).property
      convert hs using 1; abel
    · intro hm
      exact (e.symm ⟨m, hm⟩).property
  exact (hlocal.trans hreg).trans hex

/-- A globally admissible exponent gives an actual global Cartier-sheaf section.

[source] CLS2011
[locator] Proposition 4.3.3, p.190; equation (4.3.1), p.189; equation (9.1.2), p.399.
[relation] derived_conditional_construction
[status] definition
[scope] Uses named geometric character regularity on charts and independent ray generation. The output is the literal constant rational character satisfying all actual local-ring conditions, not a formal monomial symbol.
-/
def toricMonomialSection
    (hgen : ∀ C : ConeIndex fan, RaysGenerateCone R C.val)
    (hreg : ∀ (C : ConeIndex fan) (m : Lattice n),
      characterRegularOnChartStatement k fan h ho C m)
    (m : Lattice n) (hm : m ∈ sectionExponents R a) :
    Γ(toricDivisorSheaf k fan h R a data ho hc hu, ⊤) := by
  refine ⟨fun _ => (rationalCharacterUnit k (fanTorusInclusion k fan h) m :
    (gluedFanScheme k fan h).functionField), ⟨fun _ _ => rfl, ?_⟩⟩
  intro x f hf
  obtain ⟨C, hxC⟩ := chartOpenCover k fan h ho hc x.val
  have hmC : m ∈ localSectionExponents R a C.val := fun i _ => hm i
  have hlocal := (toricMonomialChartCriterion_of_characterRegularity k fan h R a data
    ho hc hu C m (hgen C) (hreg C (m - data.linearPart C))).mpr hmC
  exact hlocal ⟨x.val, hxC⟩ f hf

/-- The constructed global monomial section has the prescribed actual rational value.

[source] CLS2011
[locator] Proposition 4.3.3, p.190, monomial global sections; the construction above fixes the actual rational character.
[relation] derived_coordinate_identity
[status] proved
[scope] This verifies the rational-value formula for the constructed monomial itself; it is distinct from the still-unproved formula for the previously constructed affine comparison on every Laurent polynomial.
-/
theorem toricMonomialSection_value
    (hgen : ∀ C : ConeIndex fan, RaysGenerateCone R C.val)
    (hreg : ∀ (C : ConeIndex fan) (m : Lattice n),
      characterRegularOnChartStatement k fan h ho C m)
    (m : Lattice n) (hm : m ∈ sectionExponents R a) :
    toricGlobalSectionValue k fan h R a data ho hc hu
      (toricMonomialSection k fan h R a data ho hc hu hgen hreg m hm) =
      (rationalCharacterUnit k (fanTorusInclusion k fan h) m :
        (gluedFanScheme k fan h).functionField) := rfl

/-- The actual torus inclusion commutes with the prescribed coefficient-ring structure map.

[source] CLS2011; Mathlib401d; ToricBaseline20261106
[locator] CLS Section 3.1, fan gluing pp.106-108; Mathlib CategoryTheory.Limits.colimit.ι_desc and Scheme.Spec.map_comp; Toric/Semigroup.lean, algebraMapOf.commutes.
[relation] derived_implementation
[status] proved
[scope] Proved over any commutative ring from the actual zero-cone chart and colimit structure map, without geometric openness or integrality assumptions.
-/
theorem fanTorusStructureCompatibility (A : Type u) [CommRing A]
    (fanA : FiniteRationalFan n) (hA : HasColimit (chartDiagram A fanA)) :
    fanTorusInclusion A fanA hA ≫ gluedStructureMap A fanA hA =
      Spec.map (CommRingCat.ofHom (algebraMap A (AddMonoidAlgebra A (Lattice n)))) := by
  have := hA
  change (torusInclusion (k := A) (fanA.rational ⊥ fanA.zero_mem).dualAffineSemigroup ≫
      colimit.ι (chartDiagram A fanA) (zeroIndex fanA)) ≫
      colimit.desc (chartDiagram A fanA) (baseCocone A fanA) = _
  erw [Category.assoc, colimit.ι_desc]
  change Spec.map (CommRingCat.ofHom
      (algebraMapOf (k := A) (ConeMorphismStatements.dualSemigroup (⊥ : Cone n)).subtype).toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap A (AddMonoidAlgebra A (ConeMorphismStatements.dualSemigroup (⊥ : Cone n))))) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact (algebraMapOf (k := A)
    (ConeMorphismStatements.dualSemigroup (⊥ : Cone n)).subtype).commutes r

/-- Scalar compatibility of the actual Laurent rational map follows from a commuting base triangle.

[source] CLS2011; Mathlib401d
[locator] CLS Section 4.1, p.171; Mathlib Scheme.ΓSpecIso_inv_naturality, Scheme.Hom.comp_appTop, Scheme.Hom.appLE_appIso_inv, and TopCat.Presheaf.germ_res.
[relation] derived_implementation
[status] proved
[scope] The triangle hypothesis is explicit for a general open torus map. The toric specialization discharges it using fanTorusStructureCompatibility; no arbitrary k-algebra structure is silently imposed on the function field.
-/
theorem rationalLaurentMap_algebraMap {X : Scheme.{u}} [IsIntegral X]
    (j : torusScheme k n ⟶ X) [IsOpenImmersion j]
    (p : X ⟶ Spec (CommRingCat.of k))
    (hjp : j ≫ p = Spec.map (CommRingCat.ofHom
      (algebraMap k (AddMonoidAlgebra k (Lattice n))))) (r : k) :
    rationalLaurentMap k j (algebraMap k (AddMonoidAlgebra k (Lattice n)) r) =
      X.presheaf.germ ⊤ (genericPoint X) trivial
        (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop) r) := by
  let t : torusScheme k n := Classical.choice (inferInstance : Nonempty (torusScheme k n))
  have : Nonempty (j ''ᵁ (⊤ : (torusScheme k n).Opens)) :=
    ⟨⟨j t, ⟨t, trivial, rfl⟩⟩⟩
  have heq :
      CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (Lattice n))) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k (Lattice n)))).inv ≫
        (j.appIso ⊤).inv ≫ X.germToFunctionField (j ''ᵁ ⊤) =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop ≫
        X.presheaf.germ ⊤ (genericPoint X) trivial := by
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, ← hjp,
      Scheme.Hom.comp_appTop]
    simp only [Category.assoc]
    have htop : j.appTop ≫ (j.appIso ⊤).inv =
        X.presheaf.map (homOfLE (show j ''ᵁ ⊤ ≤ ⊤ from le_top)).op := by
      exact j.appLE_appIso_inv (U := ⊤) (V := ⊤) (by simp)
    rw [← Category.assoc j.appTop, htop]
    exact congrArg (fun f => (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop ≫ f)
      (X.presheaf.germ_res (homOfLE (show j ''ᵁ ⊤ ≤ ⊤ from le_top))
        (genericPoint X) _)
  exact ConcreteCategory.congr_hom heq r

/-- The actual coefficient-field map into global regular functions of the glued fan scheme.

[source] CLS2011; Mathlib401d
[locator] CLS Section 3.1, pp.106-108; Mathlib Scheme.ΓSpecIso and Scheme.Hom.appTop; FanSchemeStatements.gluedStructureMap.
[relation] derived_implementation
[status] definition
[scope] The scalar structure comes from the already constructed morphism to Spec k, rather than from a chosen vector-space identification.
-/
def fanGlobalCoefficientMap : k →+* Γ(gluedFanScheme k fan h, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (gluedStructureMap k fan h).appTop).hom

/-- The actual coefficient-field map into the function field through the generic germ.

[source] CLS2011; Mathlib401d
[locator] CLS Section 4.1, p.171; Mathlib/AlgebraicGeometry/FunctionField.lean, Scheme.functionField; the actual generic-point germ of the global coefficient map.
[relation] derived_implementation
[status] definition
[scope] This uses the fixed scheme structure map. The generic-point stalk is the existing function field, so no extra field extension object is introduced.
-/
def fanFunctionFieldCoefficientMap : k →+* (gluedFanScheme k fan h).functionField :=
  ((gluedFanScheme k fan h).presheaf.germ ⊤
    (genericPoint (gluedFanScheme k fan h)) trivial).hom.comp (fanGlobalCoefficientMap k fan h)

/-- The actual function field as a k-algebra via the scheme structure morphism.

[source] Mathlib401d; CLS2011
[locator] Mathlib RingHom.toAlgebra; CLS Section 4.1, p.171; fanFunctionFieldCoefficientMap above.
[relation] derived_implementation
[status] definition
[scope] The instance records the actual coefficient map and will be checked against rationalLaurentMap, not chosen to force that compatibility by definition.
-/
instance fanFunctionFieldAlgebra : Algebra k (gluedFanScheme k fan h).functionField :=
  (fanFunctionFieldCoefficientMap k fan h).toAlgebra

/-- The actual global Cartier-section group is a k-module through regular scalar functions.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190; Mathlib/Algebra/Module/RingHom.lean, Module.compHom; the actual ring of global regular functions.
[relation] derived_implementation
[status] definition
[scope] Restriction of scalars along fanGlobalCoefficientMap constructs the module structure on the actual geometric global sections.
-/
instance toricGlobalSectionModule :
    Module k Γ(toricDivisorSheaf k fan h R a data ho hc hu, ⊤) :=
  Module.compHom Γ(toricDivisorSheaf k fan h R a data ho hc hu, ⊤)
    (fanGlobalCoefficientMap k fan h)

/-- The rational Laurent map is an actual k-algebra homomorphism for the scheme's scalar structure.

[source] CLS2011; Mathlib401d
[locator] CLS Section 4.1, p.171; rationalLaurentMap_algebraMap and fanTorusStructureCompatibility above; Mathlib AlgHom.
[relation] derived_implementation
[status] definition
[scope] Scalar compatibility is proved from the actual torus/base commuting triangle. It is not an additional hypothesis of the global comparison map.
-/
def rationalLaurentAlgHom : AddMonoidAlgebra k (Lattice n) →ₐ[k]
    (gluedFanScheme k fan h).functionField where
  __ := rationalLaurentMap k (fanTorusInclusion k fan h)
  commutes' r := rationalLaurentMap_algebraMap k (fanTorusInclusion k fan h)
    (gluedStructureMap k fan h) (fanTorusStructureCompatibility k fan h) r

/-- The actual rational value map on geometric global sections is k-linear.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190; Mathlib Scheme.algebraMap_germ_eq_germToFunctionField; the actual module action through global regular functions.
[relation] derived_implementation
[status] definition
[scope] Refines the existing injective additive value map using the coefficient action induced by the structure morphism. No Laurent section formula is assumed.
-/
def toricGlobalSectionValueLinear :
    Γ(toricDivisorSheaf k fan h R a data ho hc hu, ⊤) →ₗ[k]
      (gluedFanScheme k fan h).functionField where
  __ := toricGlobalSectionValue k fan h R a data ho hc hu
  map_smul' r s := by
    let x := genericPoint (gluedFanScheme k fan h)
    have : Nonempty (⊤ : (gluedFanScheme k fan h).Opens) := ⟨⟨x, trivial⟩⟩
    dsimp only [toricGlobalSectionValue, cartierSectionValue,
      toricGlobalSectionModule, Module.compHom, RingHom.id_apply]
    change sectionGermFunction (gluedFanScheme k fan h) ⊤
        (fanGlobalCoefficientMap k fan h r) ⟨x, trivial⟩ * s.val ⟨x, trivial⟩ =
      ((gluedFanScheme k fan h).presheaf.germ ⊤ x trivial
        (fanGlobalCoefficientMap k fan h r)) * s.val ⟨x, trivial⟩
    congr 1
    exact (gluedFanScheme k fan h).algebraMap_germ_eq_germToFunctionField
      (show x ∈ (⊤ : (gluedFanScheme k fan h).Opens) from trivial)
      (fanGlobalCoefficientMap k fan h r)

/-- The supported Laurent rational map is k-linear for the same actual scalar structure.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190; rationalLaurentAlgHom above; Submodule.subtype and AlgHom.toLinearMap.
[relation] derived_implementation
[status] definition
[scope] Both the formal Laurent module and the geometric global-section module now map linearly into the same actual k-vector space.
-/
def supportedLaurentValueLinear : sectionModule (k := k) R a →ₗ[k]
    (gluedFanScheme k fan h).functionField :=
  (rationalLaurentAlgHom k fan h).toLinearMap.comp (sectionModule (k := k) R a).subtype

/-- The actual k-linear map from the supported Laurent module to global geometric sections.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190, and equation (4.3.1), p.189; Mathlib/LinearAlgebra/Basis/Defs.lean, Module.Basis.constr; DivisorialModuleStatements.sectionMonomialBasis.
[relation] derived_conditional_construction
[status] definition
[scope] Sends each actual monomial basis vector to its previously constructed global rational-character section, then extends linearly through the genuine basis. The only extra theorem inputs are independent ray generation and geometric character regularity on charts, not injectivity or surjectivity of the desired comparison.
-/
def toricGlobalSectionComparison
    (hgen : ∀ C : ConeIndex fan, RaysGenerateCone R C.val)
    (hreg : ∀ (C : ConeIndex fan) (m : Lattice n),
      characterRegularOnChartStatement k fan h ho C m) :
    sectionModule (k := k) R a →ₗ[k]
      Γ(toricDivisorSheaf k fan h R a data ho hc hu, ⊤) :=
  (sectionMonomialBasis (k := k) R a).constr k
    (fun m => toricMonomialSection k fan h R a data ho hc hu hgen hreg m.val m.property)

/-- The previously constructed supported-module basis consists of the prescribed Laurent monomials.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190; Mathlib AddMonoidAlgebra.supportedEquivFinsupp, Finsupp.supportedEquivFinsupp_symm_single, and Finsupp.coe_basisSingleOne.
[relation] derived_coordinate_identity
[status] proved
[scope] Identifies an actual basis vector after the submodule inclusion into k[M]. This is an algebraic implementation identity, without any geometric section theorem.
-/
theorem sectionMonomialBasis_val (m : sectionExponents R a) :
    ((sectionMonomialBasis (k := k) R a) m).val = chi m.val := by
  change AddMonoidAlgebra.ofCoeff
    (((Finsupp.supportedEquivFinsupp (R := k) (sectionExponents R a)).symm
      (Finsupp.single m 1)).val) = chi m.val
  rw [Finsupp.supportedEquivFinsupp_symm_single]
  rfl

/-- The constructed global comparison has exactly the prescribed rational value on every section.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190; Mathlib Module.Basis.ext and Module.Basis.constr_basis; toricMonomialSection_value and sectionMonomialBasis_val above.
[relation] derived_conditional_comparison
[status] proved
[scope] Equality of actual k-linear maps into the scheme function field, proved by the actual monomial basis. This verifies the whole polynomial formula and does not assume surjectivity onto geometric sections.
-/
theorem toricGlobalSectionComparison_value
    (hgen : ∀ C : ConeIndex fan, RaysGenerateCone R C.val)
    (hreg : ∀ (C : ConeIndex fan) (m : Lattice n),
      characterRegularOnChartStatement k fan h ho C m) :
    (toricGlobalSectionValueLinear k fan h R a data ho hc hu).comp
        (toricGlobalSectionComparison k fan h R a data ho hc hu hgen hreg) =
      supportedLaurentValueLinear k fan h R a := by
  apply (sectionMonomialBasis (k := k) R a).ext
  intro m
  simp only [LinearMap.comp_apply, toricGlobalSectionComparison, Module.Basis.constr_basis]
  change (rationalCharacterUnit k (fanTorusInclusion k fan h) m.val :
    (gluedFanScheme k fan h).functionField) =
    rationalLaurentMap k (fanTorusInclusion k fan h)
      ((sectionMonomialBasis (k := k) R a) m).val
  rw [sectionMonomialBasis_val]
  rfl

/-- The constructed global section comparison is injective.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190; toricGlobalSectionComparison_value and supportedLaurentValue_injective above.
[relation] derived_conditional_comparison
[status] proved
[scope] Injectivity follows from its proved rational-value identity and the actual injective torus-to-function-field map. Only the separately named ray-generation and chart-character regularity results are inputs.
-/
theorem toricGlobalSectionComparison_injective
    (hgen : ∀ C : ConeIndex fan, RaysGenerateCone R C.val)
    (hreg : ∀ (C : ConeIndex fan) (m : Lattice n),
      characterRegularOnChartStatement k fan h ho C m) :
    Function.Injective
      (toricGlobalSectionComparison k fan h R a data ho hc hu hgen hreg) := by
  intro p q hpq
  apply supportedLaurentValue_injective k fan h R a
  have hp := LinearMap.congr_fun
    (toricGlobalSectionComparison_value k fan h R a data ho hc hu hgen hreg) p
  have hq := LinearMap.congr_fun
    (toricGlobalSectionComparison_value k fan h R a data ho hc hu hgen hreg) q
  exact hp.symm.trans ((congrArg
    (toricGlobalSectionValueLinear k fan h R a data ho hc hu) hpq).trans hq)

/-- Surjectivity onto the actual global geometric sections remains a specific comparison target.

[source] CLS2011
[locator] Proposition 4.3.3, p.190, with equation (4.3.1), p.189.
[relation] field_generalized_geometric_comparison
[status] statement
[scope] This is surjectivity of the fixed, explicitly constructed k-linear map, rather than existence of an unspecified isomorphism. Its injectivity and rational-value identity have already been proved, conditional on the independent geometric inputs listed in its type.
-/
def toricGlobalSectionComparisonSurjectiveStatement
    (hgen : ∀ C : ConeIndex fan, RaysGenerateCone R C.val)
    (hreg : ∀ (C : ConeIndex fan) (m : Lattice n),
      characterRegularOnChartStatement k fan h ho C m) : Prop :=
  Function.Surjective
    (toricGlobalSectionComparison k fan h R a data ho hc hu hgen hreg)

/-- Global Laurent support is equivalent to the local support conditions on every fan cone.

[source] CLS2011
[locator] Equation (4.3.1), p.189, and equation (9.1.2), p.399, with the official p.398 Weil-divisor correction; Definition 3.1.2, p.106, includes every fan ray among the cones.
[relation] derived_combinatorial_identity
[status] proved
[scope] A proved identity of actual polynomial membership predicates. The reverse implication uses the enumerated ray itself as a fan cone; it requires neither ray-generation nor a geometric sheaf comparison.
-/
theorem sectionModule_mem_iff_local (p : AddMonoidAlgebra k (Lattice n)) :
    p ∈ sectionModule R a ↔
      ∀ C : ConeIndex fan, p ∈ localSectionModule R a C.val := by
  constructor
  · intro hp C m hm i _
    exact hp hm i
  · intro hp m hm i
    have hi : ConeFaceStatements.rayOf (R.vector i) ∈ fan.cones :=
      ((R.ray_iff (ConeFaceStatements.rayOf (R.vector i))).mpr ⟨i, rfl⟩).1
    exact hp ⟨ConeFaceStatements.rayOf (R.vector i), hi⟩ hm i
      (realize_mem_coneOf (fun _ : Fin 1 => R.vector i) 0)

/-- An actual geometric global section restricts to the module of sections on each affine chart.

[source] CLS2011; Mathlib401d
[locator] CLS Section 9.1, pp.398-399, the affine-chart section construction; Mathlib Scheme.Modules.restrictAppIso and moduleSpecΓFunctor; CartierSheafStatements.cartierRestriction.
[relation] derived_implementation
[status] definition
[scope] The target is the actual global-section module of the already constructed restricted sheaf. This map is the genuine restriction of its constant rational-value function, with divisor regularity inherited at each point.
-/
def toricGlobalToChartSection (C : ConeIndex fan) :
    Γ(toricDivisorSheaf k fan h R a data ho hc hu, ⊤) →+
      moduleSpecΓFunctor.obj (toricDivisorChartSheaf k fan h R a data ho hc hu C) := by
  letI : IsOpenImmersion (chartInclusion k fan h C) := ho C
  exact (cartierRestriction (gluedFanScheme k fan h)
    (toricCartierDivisor k fan h R a data ho hc hu)
    (homOfLE (show chartInclusion k fan h C ''ᵁ ⊤ ≤ ⊤ from le_top))).toAddMonoidHom

/-- Geometric restriction to a chart preserves the actual rational value.

[source] CLS2011; Stacks01X5
[locator] CLS Equation (4.0.6), p.167, and Section 9.1, pp.398-399; Stacks Lemma 31.26.3, tag 01X5.
[relation] derived_restriction_law
[status] proved
[scope] This is proved directly from constancy of rational sections and the actual restriction map. It does not use the unproved Laurent formula for the affine tilde comparison.
-/
theorem toricGlobalToChartSection_value (C : ConeIndex fan)
    (s : Γ(toricDivisorSheaf k fan h R a data ho hc hu, ⊤)) :
    toricChartSectionValue k fan h R a data ho hc hu C
        (toricGlobalToChartSection k fan h R a data ho hc hu C s) =
      toricGlobalSectionValue k fan h R a data ho hc hu s := by
  exact s.property.1 _ _

/-- The affine rational-value comparisons imply the global supported-Laurent surjectivity theorem.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190, and the local section decomposition preceding equation (9.1.2), pp.398-399; sectionModule_mem_iff_local and the constructed chart isomorphisms above.
[relation] derived_conditional_comparison
[status] proved
[scope] The remaining input is the explicitly stated rational formula for the fixed affine tilde comparisons, separately for every chart. The proof uses their already constructed inverses, identifies all local Laurent polynomials by injectivity into the common function field, and verifies global support on the actual fan rays. Global surjectivity itself is not an input.
-/
theorem toricGlobalSectionComparison_surjective_of_localFormula
    (hgen : ∀ C : ConeIndex fan, RaysGenerateCone R C.val)
    (hreg : ∀ (C : ConeIndex fan) (m : Lattice n),
      characterRegularOnChartStatement k fan h ho C m)
    (hformula : ∀ C : ConeIndex fan,
      toricLocalComparisonRationalFormulaStatement k fan h R a data ho hc hu C (hgen C)) :
    toricGlobalSectionComparisonSurjectiveStatement k fan h R a data ho hc hu hgen hreg := by
  intro s
  let e := fun C : ConeIndex fan =>
    toricLocalSectionComparisonOfRayHull k fan h R a data ho hc hu C (hgen C)
  let sC := fun C : ConeIndex fan => toricGlobalToChartSection k fan h R a data ho hc hu C s
  let pC := fun C : ConeIndex fan => (e C).inv.hom (sC C)
  have hval (C : ConeIndex fan) :
      rationalLaurentMap k (fanTorusInclusion k fan h) (pC C).val =
        toricGlobalSectionValue k fan h R a data ho hc hu s := by
    have hcomp : (e C).hom.hom ((e C).inv.hom (sC C)) = sC C :=
      ConcreteCategory.congr_hom (e C).inv_hom_id (sC C)
    have hp := hformula C (pC C)
    change toricChartSectionValue k fan h R a data ho hc hu C
      ((e C).hom.hom ((e C).inv.hom (sC C))) = _ at hp
    rw [hcomp] at hp
    exact hp.symm.trans (toricGlobalToChartSection_value k fan h R a data ho hc hu C s)
  have hpeq (C : ConeIndex fan) : (pC C).val = (pC (zeroIndex fan)).val := by
    apply rationalLaurentMap_injective k (fanTorusInclusion k fan h)
    exact (hval C).trans (hval (zeroIndex fan)).symm
  have hp : (pC (zeroIndex fan)).val ∈ sectionModule (k := k) R a := by
    apply (sectionModule_mem_iff_local k fan R a _).mpr
    intro C
    exact hpeq C ▸ (pC C).property
  let p : sectionModule (k := k) R a := ⟨(pC (zeroIndex fan)).val, hp⟩
  refine ⟨p, (toricGlobalSectionValue_injective k fan h R a data ho hc hu) ?_⟩
  exact (LinearMap.congr_fun
    (toricGlobalSectionComparison_value k fan h R a data ho hc hu hgen hreg) p).trans
      (hval (zeroIndex fan))

/-- The supported Laurent module is concretely equivalent to geometric global sections once the local rational formulas are known.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190; Mathlib LinearEquiv.ofBijective; the proved injectivity and surjectivity results above.
[relation] derived_conditional_construction
[status] definition
[scope] Packages the fixed constructed comparison map using the preceding proofs. The inputs contain independent chart geometry and the prescribed affine rational formulas, never an assumed bijection or unspecified section-space isomorphism.
-/
def toricGlobalSectionEquivOfLocalFormula
    (hgen : ∀ C : ConeIndex fan, RaysGenerateCone R C.val)
    (hreg : ∀ (C : ConeIndex fan) (m : Lattice n),
      characterRegularOnChartStatement k fan h ho C m)
    (hformula : ∀ C : ConeIndex fan,
      toricLocalComparisonRationalFormulaStatement k fan h R a data ho hc hu C (hgen C)) :
    sectionModule (k := k) R a ≃ₗ[k]
      Γ(toricDivisorSheaf k fan h R a data ho hc hu, ⊤) :=
  LinearEquiv.ofBijective
    (toricGlobalSectionComparison k fan h R a data ho hc hu hgen hreg)
    ⟨toricGlobalSectionComparison_injective k fan h R a data ho hc hu hgen hreg,
      toricGlobalSectionComparison_surjective_of_localFormula k fan h R a data
        ho hc hu hgen hreg hformula⟩

/-- The global geometric section image equals the supported Laurent image under the local rational formulas.

[source] CLS2011
[locator] Proposition 4.3.3, p.190; the local section decomposition in Section 9.1, pp.398-399.
[relation] derived_conditional_comparison
[status] proved
[scope] Proves equality of the two independently constructed subgroups of the actual function field. The only remaining comparison hypothesis is the explicit formula for the fixed affine chart maps.
-/
theorem toricGlobalSectionImage_of_localFormula
    (hgen : ∀ C : ConeIndex fan, RaysGenerateCone R C.val)
    (hreg : ∀ (C : ConeIndex fan) (m : Lattice n),
      characterRegularOnChartStatement k fan h ho C m)
    (hformula : ∀ C : ConeIndex fan,
      toricLocalComparisonRationalFormulaStatement k fan h R a data ho hc hu C (hgen C)) :
    toricGlobalSectionImageStatement k fan h R a data ho hc hu := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨p, rfl⟩ := toricGlobalSectionComparison_surjective_of_localFormula k fan h
      R a data ho hc hu hgen hreg hformula s
    exact ⟨p, (LinearMap.congr_fun
      (toricGlobalSectionComparison_value k fan h R a data ho hc hu hgen hreg) p).symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨toricGlobalSectionComparison k fan h R a data ho hc hu hgen hreg p,
      LinearMap.congr_fun
        (toricGlobalSectionComparison_value k fan h R a data ho hc hu hgen hreg) p⟩

/-- Actual global geometric sections acquire the prescribed lattice-monomial basis.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190; Mathlib Module.Basis.map; sectionMonomialBasis and toricGlobalSectionEquivOfLocalFormula above.
[relation] derived_conditional_construction
[status] definition
[scope] The basis is transported through the fixed map whose actual rational-value formula was proved. Its index set is precisely the previously defined divisor-inequality lattice exponents, including possibly infinite sets.
-/
def toricGlobalSectionBasisOfLocalFormula
    (hgen : ∀ C : ConeIndex fan, RaysGenerateCone R C.val)
    (hreg : ∀ (C : ConeIndex fan) (m : Lattice n),
      characterRegularOnChartStatement k fan h ho C m)
    (hformula : ∀ C : ConeIndex fan,
      toricLocalComparisonRationalFormulaStatement k fan h R a data ho hc hu C (hgen C)) :
    Module.Basis (sectionExponents R a) k
      Γ(toricDivisorSheaf k fan h R a data ho hc hu, ⊤) :=
  (sectionMonomialBasis (k := k) R a).map
    (toricGlobalSectionEquivOfLocalFormula k fan h R a data ho hc hu hgen hreg hformula)

/-- Finite combinatorial support gives finite-dimensional actual global geometric sections.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190, and Proposition 4.3.8, p.193; Mathlib Module.Finite.of_basis.
[relation] derived_conditional_consequence
[status] proved
[scope] Uses an explicit finiteness proof for the actual lattice-exponent set plus the named geometric comparison inputs. The separate theorem that complete fans make this set finite is not assumed proved here.
-/
theorem toricGlobalSections_finite_of_localFormula
    (hgen : ∀ C : ConeIndex fan, RaysGenerateCone R C.val)
    (hreg : ∀ (C : ConeIndex fan) (m : Lattice n),
      characterRegularOnChartStatement k fan h ho C m)
    (hformula : ∀ C : ConeIndex fan,
      toricLocalComparisonRationalFormulaStatement k fan h R a data ho hc hu C (hgen C))
    (hfinite : (sectionExponents R a).Finite) :
    Module.Finite k Γ(toricDivisorSheaf k fan h R a data ho hc hu, ⊤) := by
  let : Finite (sectionExponents R a) := hfinite.to_subtype
  exact Module.Finite.of_basis
    (toricGlobalSectionBasisOfLocalFormula k fan h R a data ho hc hu hgen hreg hformula)

/-- The geometric global-section dimension is the cardinality of the prescribed monomial index set.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190, and Proposition 4.3.8, p.193; Mathlib Module.finrank_eq_nat_card_basis.
[relation] derived_conditional_consequence
[status] proved
[scope] Both Mathlib finrank and Nat.card use zero for infinite dimension or infinite index sets. For a finite polyhedron lattice set, the preceding finite-dimensionality theorem gives the usual numerical lattice-point count; no completeness-to-finiteness bridge is hidden in this formula.
-/
theorem toricGlobalSections_finrank_of_localFormula
    (hgen : ∀ C : ConeIndex fan, RaysGenerateCone R C.val)
    (hreg : ∀ (C : ConeIndex fan) (m : Lattice n),
      characterRegularOnChartStatement k fan h ho C m)
    (hformula : ∀ C : ConeIndex fan,
      toricLocalComparisonRationalFormulaStatement k fan h R a data ho hc hu C (hgen C)) :
    Module.finrank k Γ(toricDivisorSheaf k fan h R a data ho hc hu, ⊤) =
      Nat.card (sectionExponents R a) :=
  Module.finrank_eq_nat_card_basis
    (toricGlobalSectionBasisOfLocalFormula k fan h R a data ho hc hu hgen hreg hformula)

end Toric.ToricSheafComparisonStatements
