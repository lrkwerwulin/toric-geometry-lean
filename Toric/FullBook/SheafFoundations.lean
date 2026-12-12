module

public import Toric.CartierAmplenessStatements
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# CLS 6.0: direct limits, stalks, exactness and locally free sheaves

The underlying objects and maps are the actual Mathlib sheaves of modules.
Unproved characterizations below are propositions, not instances or axioms.
The direct-limit model is categorical; comparison with the printed additive
direct-sum quotient remains a separate target. The downloaded Chapter 6 TeX
is an automatic transcription and has not been visually checked against the PDF.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

namespace Toric.FullBook.SheafFoundations

universe u

/-- [source] CLS2011 [locator] Definition 6.0.1.
[relation] literal directedness of the ordered index set.
[status] definition [scope] nonemptiness is kept separate, as the printed condition alone permits an empty set. -/
def DirectedIndex (I : Type u) [PartialOrder I] : Prop :=
  ∀ i j : I, ∃ k : I, i ≤ k ∧ j ≤ k

/-- [source] CLS2011 [locator] Definition 6.0.1, directed system.
[relation] actual diagram of commutative rings, with identity and composition laws included in the functor.
[status] definition [scope] maps run from smaller to larger indices. -/
abbrev RingSystem (I : Type u) [PartialOrder I] := I ⥤ CommRingCat.{u}

/-- [source] CLS2011; Mathlib401d [locator] Definition 6.0.1; Ring.Colimits.
[relation] actual colimit ring of the diagram.
[status] construction [scope] the additive direct-sum quotient comparison is not supplied by this definition. -/
abbrev directLimit {I : Type u} [PartialOrder I] (R : RingSystem I) := colimit R

/-- [source] CLS2011 [locator] maps to the direct limit after Definition 6.0.1.
[relation] canonical ring homomorphism from a stage.
[status] construction [scope] no arbitrary choice of a compatible family of maps. -/
def directLimitMap {I : Type u} [PartialOrder I] (R : RingSystem I) (i : I) :
    R.obj i ⟶ directLimit R := colimit.ι R i

/-- [source] CLS2011 [locator] compatibility of the canonical maps after Definition 6.0.1.
[relation] identified elements have the same actual image in the colimit.
[status] proved [scope] the converse requires filteredness and is separately stated. -/
theorem directLimitMap_compatibility {I : Type u} [PartialOrder I]
    (R : RingSystem I) {i j : I} (hij : i ≤ j) (r : R.obj i) :
    directLimitMap R j (R.map (homOfLE hij) r) = directLimitMap R i r :=
  congrArg (fun f : R.obj i ⟶ colimit R => f r) (colimit.w R (homOfLE hij))

/-- [source] CLS2011 [locator] element description following Definition 6.0.1.
[relation] every element is represented at a stage of the actual colimit ring.
[status] statement; unproved [scope] filteredness includes a nonempty index category. -/
def directLimitRepresentativeStatement {I : Type u} [PartialOrder I] [IsFiltered I]
    (R : RingSystem I) : Prop :=
  ∀ z : directLimit R, ∃ (i : I) (r : R.obj i), directLimitMap R i r = z

/-- [source] CLS2011 [locator] common-stage equality following Definition 6.0.1.
[relation] equality of actual colimit images is detected at a common upper stage.
[status] statement; unproved [scope] filtered, nonempty ordered systems of commutative rings. -/
def directLimitEqualityStatement {I : Type u} [PartialOrder I] [IsFiltered I]
    (R : RingSystem I) : Prop :=
  ∀ (i j : I) (r : R.obj i) (s : R.obj j),
    directLimitMap R i r = directLimitMap R j s ↔
      ∃ (k : I) (hik : i ≤ k) (hjk : j ≤ k),
        R.map (homOfLE hik) r = R.map (homOfLE hjk) s

variable (X : Scheme.{u})

/-- [source] CLS2011; Mathlib401d [locator] Definition 6.0.3; TopCat.Presheaf.stalk.
[relation] actual colimit of the sections over shrinking open neighborhoods.
[status] construction [scope] underlying abelian group of the module stalk. -/
abbrev stalk (F : X.Modules) (x : X) : Ab := F.presheaf.stalk x

/-- [source] CLS2011; Mathlib401d [locator] module action on the stalk in section 6.0; PresheafOfModules.germ_smul.
[relation] the canonical module structure over the actual local ring.
[status] constructed library instance [scope] scalar and vector representatives use the same shrinking-neighborhood colimit. -/
instance stalkModule (F : X.Modules) (x : X) : Module (X.presheaf.stalk x) (stalk X F x) :=
  _root_.PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) F.val x

/-- [source] CLS2011 [locator] Definition 6.0.3, germ of a section.
[relation] canonical section-to-stalk map.
[status] construction [scope] membership of the point in the open set is explicit. -/
def germ (F : X.Modules) (U : X.Opens) (x : X) (hx : x ∈ U) :
    Γ(F, U) → stalk X F x := F.presheaf.germ U x hx

/-- [source] CLS2011 [locator] induced maps on stalks in section 6.0.
[relation] actual additive map obtained by applying the stalk functor.
[status] construction [scope] linearity over the local ring is recorded separately below. -/
def stalkMap {F G : X.Modules} (f : F ⟶ G) (x : X) : stalk X F x ⟶ stalk X G x :=
  (TopCat.Presheaf.stalkFunctor Ab x).map f.mapPresheaf

/-- [source] CLS2011; Mathlib401d [locator] section 6.0; stalkFunctor_map_germ_apply.
[relation] the actual induced map has the prescribed value on every germ.
[status] proved [scope] compatibility with the original sheaf morphism. -/
theorem stalkMap_germ {F G : X.Modules} (f : F ⟶ G) (U : X.Opens) (x : X)
    (hx : x ∈ U) (s : Γ(F, U)) :
    stalkMap X f x (germ X F U x hx s) = germ X G U x hx (f.app U s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx f.mapPresheaf s

/-- [source] CLS2011; StacksProject [locator] section 6.0; modules.tex, section-kernels.
[relation] local-ring linearity of the specified induced stalk map.
[status] statement; unproved [scope] not a free parameter used in the later characterizations. -/
def stalkLinearityStatement {F G : X.Modules} (f : F ⟶ G) : Prop :=
  ∀ (x : X) (r : X.presheaf.stalk x) (s : stalk X F x),
    stalkMap X f x (r • s) = r • stalkMap X f x s

/-- [source] CLS2011 [locator] Definition 6.0.4, injective clause.
[relation] literal neighborhood criterion using the actual component maps.
[status] definition [scope] for every initial neighborhood, an injective restriction exists around each point. -/
def LocallyInjective {F G : X.Modules} (f : F ⟶ G) : Prop :=
  ∀ (x : X) (U : X.Opens), x ∈ U →
    ∃ V : X.Opens, x ∈ V ∧ V ≤ U ∧ Function.Injective (f.app V)

/-- [source] CLS2011 [locator] Definition 6.0.4, surjective clause.
[relation] actual local lifting of every section after shrinking its domain.
[status] definition [scope] the original section is restricted along V subset U; global lifting is not asserted. -/
def LocallySurjective {F G : X.Modules} (f : F ⟶ G) : Prop :=
  ∀ (x : X) (U : X.Opens), x ∈ U → ∀ s : Γ(G, U),
    ∃ (V : X.Opens) (_hx : x ∈ V) (hVU : V ≤ U) (t : Γ(F, V)),
      f.app V t = G.val.map (homOfLE hVU).op s

/-- [source] CLS2011; StacksProject [locator] Definition 6.0.4; modules.tex, section-kernels.
[relation] comparison of the literal source injectivity with stalk and categorical criteria.
[status] statement; unproved [scope] all three predicates refer to the same sheaf morphism. -/
def injectivityComparisonStatement {F G : X.Modules} (f : F ⟶ G) : Prop :=
  (LocallyInjective X f ↔ ∀ x : X, Function.Injective (stalkMap X f x)) ∧
  (LocallyInjective X f ↔ Mono f)

/-- [source] CLS2011; StacksProject [locator] Definition 6.0.4; modules.tex, section-kernels.
[relation] comparison of the literal local lifting with stalk and categorical surjectivity.
[status] statement; unproved [scope] an epi need not be surjective on global sections. -/
def surjectivityComparisonStatement {F G : X.Modules} (f : F ⟶ G) : Prop :=
  (LocallySurjective X f ↔ ∀ x : X, Function.Surjective (stalkMap X f x)) ∧
  (LocallySurjective X f ↔ Epi f)

/-- [source] CLS2011; StacksProject [locator] kernel construction preceding Definition 6.0.6; modules.tex, section-kernels.
[relation] actual categorical kernel sheaf.
[status] construction [scope] not a possibly non-sheaf assignment of abstract kernels. -/
abbrev kernelSheaf {F G : X.Modules} (f : F ⟶ G) : X.Modules := kernel f

/-- [source] CLS2011; StacksProject [locator] image sheaf preceding Definition 6.0.6; modules.tex, section-kernels.
[relation] actual abelian-category image, namely kernel of the cokernel.
[status] construction [scope] sheafification is built into the categorical construction; no objectwise surjectivity is assumed. -/
abbrev imageSheaf {F G : X.Modules} (f : F ⟶ G) : X.Modules := Abelian.image f

/-- [source] CLS2011 [locator] Definition 6.0.6.
[relation] exactness of an actual composable complex of sheaf morphisms.
[status] definition [scope] the zero-composition law is part of S; the kernel-image identification is stated explicitly below. -/
def Exact (S : ShortComplex X.Modules) : Prop := S.Exact

/-- [source] CLS2011; Mathlib401d [locator] Definition 6.0.6; ShortComplex.abelianImageToKernel.
[relation] exactness means the canonical map from the image into the kernel is an isomorphism.
[status] statement; unproved [scope] the canonical inclusions commute by construction, so an arbitrary abstract isomorphism is insufficient. -/
def imageKernelComparisonStatement (S : ShortComplex X.Modules) : Prop :=
  Exact X S ↔ IsIso S.abelianImageToKernel

/-- [source] CLS2011; StacksProject [locator] Proposition 6.0.7; modules.tex, lemma-abelian.
[relation] exactness of the sheaf complex iff every actual stalk complex is exact.
[status] statement; unproved [scope] no replacement by exactness on every open set. -/
def stalkExactnessStatement (S : ShortComplex X.Modules) : Prop :=
  Exact X S ↔ ∀ x : X, Function.Exact (stalkMap X S.f x) (stalkMap X S.g x)

/-- [source] CLS2011 [locator] Proposition 6.0.8.
[relation] global sections of a short exact sheaf sequence are injective on the left and exact in the middle.
[status] statement; unproved [scope] no surjectivity of the right global-section map is claimed. -/
def globalSectionsLeftExactStatement (S : ShortComplex X.Modules) : Prop :=
  S.ShortExact → Function.Injective (S.f.app ⊤) ∧
    Function.Exact (S.f.app ⊤) (S.g.app ⊤)

/-- [source] CLS2011 [locator] Definition 6.0.12.
[relation] germs of the specified actual global sections span every stalk over its local ring.
[status] definition [scope] index set and sections are supplied explicitly. -/
def GeneratedByFamily (F : X.Modules) {I : Type u} (s : I → Γ(F, ⊤)) : Prop :=
  ∀ x : X, Submodule.span (X.presheaf.stalk x)
    (Set.range (fun i => germ X F ⊤ x (by simp) (s i))) = ⊤

/-- [source] CLS2011 [locator] Definition 6.0.12.
[relation] all global-section germs span every stalk.
[status] definition [scope] equivalent to existence of a generating subset; no finite-generation assumption. -/
def GeneratedByGlobals (F : X.Modules) : Prop := GeneratedByFamily X F (fun s => s)

/-- [source] CLS2011; StacksProject [locator] the surjection after Definition 6.0.12; modules.tex, definition-globally-generated.
[relation] stalk generation iff the fixed free-sheaf evaluation is an epimorphism.
[status] statement; unproved [scope] reuses the actual evaluation map of CartierAmplenessStatements. -/
def globalGenerationComparisonStatement (F : X.Modules) : Prop :=
  GeneratedByGlobals X F ↔ CartierAmplenessStatements.GloballyGenerated X F

/-- [source] CLS2011; StacksProject [locator] Definition 6.0.13; modules.tex, definition-locally-free.
[relation] local isomorphisms to the actual free sheaf of the prescribed finite rank.
[status] definition [scope] defined at every point without requiring an affine restriction. -/
def LocallyFreeRank (F : X.Modules) (r : ℕ) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (F.restrict U.ι ≅
      SheafOfModules.free (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin r)))

/-- [source] CLS2011; StacksProject [locator] Definition 6.0.13, rank one; modules.tex, definition-locally-free.
[relation] invertible sheaf means locally free of rank one.
[status] definition [scope] algebraic vector-bundle total spaces and their equivalence with this condition are not silently supplied. -/
def Invertible (F : X.Modules) : Prop := LocallyFreeRank X F 1

end Toric.FullBook.SheafFoundations
