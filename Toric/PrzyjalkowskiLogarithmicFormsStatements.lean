module
public import Toric.PrzyjalkowskiTameStatements
public import Toric.CartierSheafStatements
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

/-!
# Global logarithmic and potential-adapted differential sheaves

The construction uses the actual function field of an integral complex scheme.
Regular q-form germs are generated, over the actual local ring, by wedges of
differentials of local-ring elements.  For every local equation g of the
boundary, a logarithmic form omega satisfies that g omega and dg wedge omega
are regular.  On a smooth normal-crossings pair this is the usual logarithmic
condition (Deligne, Theorie de Hodge II, 3.1.2--3.1.3).

We construct an actual sheaf of O_Z-modules using constant rational differential
sections subject to these pointwise conditions.  The adapted subsheaf imposes
df wedge omega logarithmic.  Neither the sheaf nor its sections are free input
parameters.  Comparisons with standard local frames and local freeness are
separate unproved proposition definitions.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Toric.PrzyjalkowskiLogarithmicFormsStatements

open CartierSheafStatements PrzyjalkowskiTameStatements
open PrzyjalkowskiGeometryStatements PrzyjalkowskiLogCompactificationStatements
open ProjectiveLineGeometryStatements ProjectiveLineCoordinateStatements
open GlobalDifferentialStatements
attribute [local instance] IsScalarTower.of_compHom SMulCommClass.of_commMonoid

variable {X : Scheme.{0}} [IsIntegral X]

/--
[source] Mathlib401d; ToricLocal20261125
[locator] Scheme.germToFunctionField; Scheme.ΓSpecIso; CartierSheafStatements
[relation] Actual coefficient homomorphism C to the scheme function field.
[status] definition
[scope] Derived from the specified complex structure morphism.
-/
def functionFieldComplexMap (s : X ⟶ Spec (CommRingCat.of ℂ)) : ℂ →+* X.functionField := by
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice (inferInstance : Nonempty X), trivial⟩⟩
  exact (X.germToFunctionField ⊤).hom.comp
    (s.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)

/--
[source] Mathlib401d
[locator] RingHom.toAlgebra
[relation] The actual complex algebra structure on the function field.
[status] definition
[scope] Determined by s, not an unrelated field action.
-/
@[instance_reducible]
def functionFieldComplexAlgebra (s : X ⟶ Spec (CommRingCat.of ℂ)) :
    Algebra ℂ X.functionField := (functionFieldComplexMap s).toAlgebra

variable (s : X ⟶ Spec (CommRingCat.of ℂ))

/--
[source] Mathlib401d; Deligne1971
[locator] KaehlerDifferential; Theorie de Hodge II, 3.1.2
[relation] Actual rational one-forms over the scheme function field.
[status] definition
[scope] Ordinary algebraic Kahler differentials relative to C.
-/
abbrev GlobalRationalOneForms :=
  letI := functionFieldComplexAlgebra s
  KaehlerDifferential ℂ X.functionField

/--
[source] Mathlib401d; Deligne1971
[locator] exteriorPower; Theorie de Hodge II, 3.1.2
[relation] Actual q-th exterior power of rational one-forms.
[status] definition
[scope] The scalar field is the actual function field of X.
-/
abbrev GlobalRationalForms (q : ℕ) := ⋀[X.functionField]^q (GlobalRationalOneForms s)

/--
[source] Mathlib401d
[locator] Module.compHom; stalkFunctionFieldAlgebra
[relation] The actual local ring acts on rational forms through its function-field inclusion.
[status] definition
[scope] Supports regular-germ and logarithmic-germ submodules.
-/
instance rationalFormsStalkModule (q : ℕ) (x : X) :
    Module (X.presheaf.stalk x) (GlobalRationalForms s q) :=
  Module.compHom (GlobalRationalForms s q) (algebraMap (X.presheaf.stalk x) X.functionField)

attribute [instance 10] rationalFormsStalkModule

/--
[source] Mathlib401d; Deligne1971
[locator] KaehlerDifferential.D; exteriorPower.ιMulti; Theorie de Hodge II, 3.1.2
[relation] Regular differential germs embedded in rational q-forms.
[status] definition
[scope] Actual local-ring span of wedges of differentials of actual local-ring elements.
-/
def regularFormsAt (q : ℕ) (x : X) :
    Submodule (X.presheaf.stalk x) (GlobalRationalForms s q) := by
  letI := functionFieldComplexAlgebra s
  exact Submodule.span (X.presheaf.stalk x) (Set.range fun a : Fin q → X.presheaf.stalk x =>
    exteriorPower.ιMulti X.functionField q (fun i =>
      KaehlerDifferential.D ℂ X.functionField (algebraMap (X.presheaf.stalk x) X.functionField (a i))))

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definition 6.5; exteriorPower.wedge and KaehlerDifferential.D
[relation] Actual wedge multiplication by the differential of a rational function.
[status] definition
[scope] Linear over the function field; degree changes from q to 1+q.
-/
def rationalPotentialWedge (f : X.functionField) (q : ℕ) :
    GlobalRationalForms s q →ₗ[X.functionField] GlobalRationalForms s (1 + q) := by
  letI := functionFieldComplexAlgebra s
  exact exteriorPower.wedge X.functionField (GlobalRationalOneForms s) 1 q
    (exteriorPower.ιMulti X.functionField 1 (fun _ => KaehlerDifferential.D ℂ X.functionField f))

/--
[source] Mathlib401d
[locator] Scheme.presheaf.germ; stalkFunctionFieldAlgebra
[relation] An actual local equation viewed in the common function field.
[status] definition
[scope] Requires a point of the affine open, so no empty-open field identification occurs.
-/
def localEquationValue (x : X) (U : X.affineOpens) (hx : x ∈ (U : X.Opens))
    (g : Γ(X, U)) : X.functionField :=
  algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx g)

/--
[source] Deligne1971; Saito1980
[locator] Theorie de Hodge II, Proposition 3.1.3; logarithmic forms, Section 1
[relation] Simple-pole and differential simple-pole conditions using a local equation.
[status] definition
[scope] The equivalent conditions g omega and dg wedge omega regular avoid an unspecified global d.
-/
def logarithmicEquationSubmodule (q : ℕ) (x : X) (g : X.functionField) :
    Submodule (X.presheaf.stalk x) (GlobalRationalForms s q) :=
  (regularFormsAt s q x).comap
      ((LinearMap.lsmul X.functionField (GlobalRationalForms s q) g).restrictScalars (X.presheaf.stalk x)) ⊓
    (regularFormsAt s (1 + q) x).comap
      ((rationalPotentialWedge s g q).restrictScalars (X.presheaf.stalk x))

/--
[source] Deligne1971; Stacks01WQ
[locator] Proposition 3.1.3; Section 31.14, local principal divisor equations
[relation] Intrinsic logarithmic germ module, independent of a chosen local equation.
[status] definition
[scope] Intersects the conditions for every nonzero affine local generator of the actual ideal.
-/
def logarithmicFormsAt (I : X.IdealSheafData) (q : ℕ) (x : X) :
    Submodule (X.presheaf.stalk x) (GlobalRationalForms s q) :=
  ⨅ (U : X.affineOpens) (hx : x ∈ (U : X.Opens)) (g : Γ(X, U))
    (_hg : I.ideal U = Ideal.span {g}) (_hne : g ≠ 0),
    logarithmicEquationSubmodule s q x (localEquationValue x U hx g)

/--
[source] Przyjalkowski2018v2
[locator] Definition 6.5
[relation] Actual f-adapted logarithmic germs as an intersection and inverse image.
[status] definition
[scope] Uses the differential of the specified rational function f.
-/
def adaptedLogarithmicFormsAt (I : X.IdealSheafData) (f : X.functionField) (q : ℕ) (x : X) :
    Submodule (X.presheaf.stalk x) (GlobalRationalForms s q) :=
  logarithmicFormsAt s I q x ⊓
    (logarithmicFormsAt s I (1 + q) x).comap
      ((rationalPotentialWedge s f q).restrictScalars (X.presheaf.stalk x))

/--
[source] Mathlib401d; ToricLocal20261125
[locator] Pi.module; CartierSheafStatements.sectionGermFunction
[relation] Ambient functions valued in actual rational q-forms.
[status] definition
[scope] Before imposing constancy or logarithmic conditions.
-/
abbrev RationalFormFunctions (q : ℕ) (U : X.Opens) := U → GlobalRationalForms s q

/--
[source] Mathlib401d; ToricLocal20261125
[locator] Module.compHom; CartierSheafStatements.sectionGermFunction
[relation] Regular sections act pointwise through their actual local germs.
[status] definition
[scope] Also defined on the empty open.
-/
instance rationalFormFunctionsModule (q : ℕ) (U : X.Opens) :
    Module Γ(X, U) (RationalFormFunctions s q U) := by
  letI : Module (RationalValueFunctions X U) (RationalFormFunctions s q U) :=
    inferInstanceAs (Module (U → X.functionField) (U → GlobalRationalForms s q))
  exact Module.compHom (RationalFormFunctions s q U) (sectionGermFunction X U)

/--
[source] Deligne1971; ToricLocal20261125
[locator] Section 3.1; CartierSheafStatements.rationalSections
[relation] Actual constant rational sections satisfying specified local-ring submodule conditions.
[status] definition
[scope] The empty open has the zero section module automatically.
-/
def admissibleRationalSections (q : ℕ)
    (L : ∀ x : X, Submodule (X.presheaf.stalk x) (GlobalRationalForms s q)) (U : X.Opens) :
    Submodule Γ(X, U) (RationalFormFunctions s q U) where
  carrier := {f | (∀ x y : U, f x = f y) ∧ ∀ x : U, f x ∈ L x.val}
  zero_mem' := ⟨fun _ _ => rfl, fun x => (L x.val).zero_mem⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨fun x y => by change f x + g x = f y + g y; rw [hf.1 x y, hg.1 x y],
      fun x => (L x.val).add_mem (hf.2 x) (hg.2 x)⟩
  smul_mem' := by
    intro r f hf
    constructor
    · intro x y
      let : Nonempty U := ⟨x⟩
      change algebraMap (X.presheaf.stalk x.val) X.functionField
          (X.presheaf.germ U x.val x.property r) • f x =
        algebraMap (X.presheaf.stalk y.val) X.functionField
          (X.presheaf.germ U y.val y.property r) • f y
      rw [X.algebraMap_germ_eq_germToFunctionField,
        X.algebraMap_germ_eq_germToFunctionField, hf.1 x y]
    · intro x
      exact (L x.val).smul_mem (X.presheaf.germ U x.val x.property r) (hf.2 x)

/--
[source] Mathlib401d; ToricLocal20261125
[locator] Presheaf.germ_res_apply; CartierSheafStatements.rationalRestriction
[relation] Actual semilinear restriction of admissible rational form sections.
[status] definition
[scope] Uses the source scheme's exact structure-sheaf restriction map.
-/
def admissibleRationalRestriction (q : ℕ)
    (L : ∀ x : X, Submodule (X.presheaf.stalk x) (GlobalRationalForms s q))
    {U V : X.Opens} (i : U ⟶ V) :
    admissibleRationalSections s q L V →ₛₗ[(X.presheaf.map i.op).hom]
      admissibleRationalSections s q L U where
  toFun f := ⟨fun x => f.val ⟨x.val, i.le x.property⟩,
    ⟨fun x y => f.property.1 ⟨x.val, i.le x.property⟩ ⟨y.val, i.le y.property⟩,
      fun x => f.property.2 ⟨x.val, i.le x.property⟩⟩⟩
  map_add' _ _ := rfl
  map_smul' r f := by
    apply Subtype.ext
    funext x
    change algebraMap (X.presheaf.stalk x.val) X.functionField
        (X.presheaf.germ V x.val (i.le x.property) r) • f.val ⟨x.val, i.le x.property⟩ =
      algebraMap (X.presheaf.stalk x.val) X.functionField
        (X.presheaf.germ U x.val x.property (X.presheaf.map i.op r)) •
          f.val ⟨x.val, i.le x.property⟩
    rw [X.presheaf.germ_res_apply]

/--
[source] Mathlib401d
[locator] PresheafOfModules; admissibleRationalRestriction
[relation] Actual presheaf with proved identity and composition laws.
[status] definition
[scope] No gluing witness or invented sheaf is supplied as data.
-/
def admissibleRationalPresheaf (q : ℕ)
    (L : ∀ x : X, Submodule (X.presheaf.stalk x) (GlobalRationalForms s q)) : X.PresheafOfModules where
  obj U := ModuleCat.of Γ(X, U.unop) (admissibleRationalSections s q L U.unop)
  map {U V} i := ModuleCat.ofHom
    (X := ModuleCat.of Γ(X, U.unop) (admissibleRationalSections s q L U.unop))
    (Y := (ModuleCat.restrictScalars (X.presheaf.map i).hom).obj
      (ModuleCat.of Γ(X, V.unop) (admissibleRationalSections s q L V.unop))) {
      toFun := admissibleRationalRestriction s q L i.unop
      map_add' := (admissibleRationalRestriction s q L i.unop).map_add
      map_smul' := (admissibleRationalRestriction s q L i.unop).map_smulₛₗ }
  map_id _ := by ext f; rfl
  map_comp _ _ := by ext f; rfl

/--
[source] Mathlib401d; ToricLocal20261125
[locator] TopCat.LocalPredicate; CartierSheafStatements.rationalLocalPredicate
[relation] Constancy and the prescribed germ condition form a genuine local predicate.
[status] definition
[scope] Locality of constancy uses irreducibility of the actual integral scheme.
-/
def admissibleRationalLocalPredicate (q : ℕ)
    (L : ∀ x : X, Submodule (X.presheaf.stalk x) (GlobalRationalForms s q)) :
    TopCat.LocalPredicate (fun _ : X => GlobalRationalForms s q) where
  pred f := (∀ x y, f x = f y) ∧ ∀ x, f x ∈ L x.val
  res i f hf := ⟨fun x y => hf.1 (i x) (i y), fun x => hf.2 (i x)⟩
  locality f hf := by
    constructor
    · intro x y
      obtain ⟨V, hxV, i, hV⟩ := hf x
      obtain ⟨W, hyW, j, hW⟩ := hf y
      obtain ⟨z, hzV, hzW⟩ := nonempty_preirreducible_inter
        V.isOpen W.isOpen ⟨x.val, hxV⟩ ⟨y.val, hyW⟩
      exact (hV.1 ⟨x.val, hxV⟩ ⟨z, hzV⟩).trans (hW.1 ⟨z, hzW⟩ ⟨y.val, hyW⟩)
    · intro x
      obtain ⟨V, hxV, i, hV⟩ := hf x
      exact hV.2 ⟨x.val, hxV⟩

/--
[source] Mathlib401d
[locator] TopCat.subpresheafToTypes.isSheaf; Presheaf.isSheaf_iff_isSheaf_comp'
[relation] Actual sheaf of admissible rational forms, with its sheaf law proved.
[status] definition
[scope] No sheafification approximation is needed; the explicit sections already form a sheaf.
-/
def admissibleRationalSheaf (q : ℕ)
    (L : ∀ x : X, Submodule (X.presheaf.stalk x) (GlobalRationalForms s q)) : X.Modules where
  val := admissibleRationalPresheaf s q L
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp'
      (forget AddCommGrpCat) (admissibleRationalPresheaf s q L).presheaf).mpr
    exact TopCat.subpresheafToTypes.isSheaf (admissibleRationalLocalPredicate s q L)

/--
[source] Deligne1971; Przyjalkowski2018v2
[locator] Proposition 3.1.3; Definition 6.5
[relation] Actual global logarithmic differential sheaf for the specified boundary ideal.
[status] definition
[scope] Standard logarithmic interpretation requires the separate smooth normal-crossings comparison targets.
-/
def globalLogFormsSheaf (I : X.IdealSheafData) (q : ℕ) : X.Modules :=
  admissibleRationalSheaf s q (logarithmicFormsAt s I q)

/--
[source] Przyjalkowski2018v2
[locator] Definition 6.5
[relation] Actual global f-adapted logarithmic differential sheaf.
[status] definition
[scope] Membership is logarithmic together with df wedge omega logarithmic in degree 1+q.
-/
def globalAdaptedLogFormsSheaf (I : X.IdealSheafData) (f : X.functionField) (q : ℕ) : X.Modules :=
  admissibleRationalSheaf s q (adaptedLogarithmicFormsAt s I f q)

/--
[source] Mathlib401d
[locator] SheafOfModules.Hom; Submodule inclusion
[relation] Actual sheaf inclusion induced by pointwise inclusion of local-ring submodules.
[status] definition
[scope] Restriction compatibility and linearity are checked directly.
-/
def admissibleRationalInclusion (q : ℕ)
    {L M : ∀ x : X, Submodule (X.presheaf.stalk x) (GlobalRationalForms s q)}
    (h : ∀ x, L x ≤ M x) : admissibleRationalSheaf s q L ⟶ admissibleRationalSheaf s q M where
  val.app U := ModuleCat.ofHom {
    toFun := fun f => ⟨f.val, ⟨f.property.1, fun x => h x.val (f.property.2 x)⟩⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  val.naturality := by intros; ext f; rfl

/--
[source] Przyjalkowski2018v2
[locator] Definition 6.5
[relation] Actual inclusion of the constructed adapted sheaf in the logarithmic sheaf.
[status] definition
[scope] Uses the first projection of the actual intersection defining adapted germs.
-/
def globalAdaptedInclusion (I : X.IdealSheafData) (f : X.functionField) (q : ℕ) :
    globalAdaptedLogFormsSheaf s I f q ⟶ globalLogFormsSheaf s I q :=
  admissibleRationalInclusion s q (fun _ => inf_le_left)

/--
[source] Deligne1971; ToricLocal20261125
[locator] Section 3.1; GlobalDifferentialStatements.relativeFormsSheaf
[relation] Actual sheaf obtained from ordinary regular differential germs in the function field.
[status] definition
[scope] Comparison with the original differential sheaf is a separate smooth-case target.
-/
def globalRegularFormsSheaf (q : ℕ) : X.Modules :=
  admissibleRationalSheaf s q (regularFormsAt s q)

/--
[source] Stacks0CBN; Stacks01WQ
[locator] Section 41.21; Section 31.14
[relation] Normal-crossings ideal has nonzero principal equations on affine neighborhoods.
[status] statement
[scope] Ensures the local-equation quantifiers in logarithmicFormsAt are nonvacuous.
-/
def normalCrossingsAffineEquationStatement (I : X.IdealSheafData) (n : ℕ) : Prop :=
  IsNormalCrossingsBoundary s n I →
    ∀ x : X, ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧
      ∃ g : Γ(X, U), g ≠ 0 ∧ I.ideal U = Ideal.span {g}

/--
[source] Deligne1971; Saito1980
[locator] Proposition 3.1.3; Section 1, equation-independent logarithmic forms
[relation] Changing a local equation by a local unit preserves the concrete logarithmic germ module.
[status] statement
[scope] Both equations generate the same actual ideal on neighborhoods of the specified point.
-/
def logarithmicLocalEquationIndependenceStatement (I : X.IdealSheafData) (q : ℕ) (x : X)
    (U V : X.affineOpens) (hxU : x ∈ (U : X.Opens)) (hxV : x ∈ (V : X.Opens))
    (g : Γ(X, U)) (h : Γ(X, V)) : Prop :=
  g ≠ 0 → h ≠ 0 → I.ideal U = Ideal.span {g} → I.ideal V = Ideal.span {h} →
    logarithmicEquationSubmodule s q x (localEquationValue x U hxU g) =
      logarithmicEquationSubmodule s q x (localEquationValue x V hxV h)

/--
[source] Stacks01UT; Deligne1971
[locator] Lemma 29.33.5; Section 3.1
[relation] Regular differential germs recover the original actual relative differential sheaf on a smooth scheme.
[status] statement
[scope] Smoothness is explicit; torsion in singular differential modules is not ignored.
-/
def globalRegularFormsComparisonStatement (n q : ℕ) : Prop :=
  SmoothOfRelativeDimension n s →
    Nonempty (globalRegularFormsSheaf s q ≅ relativeFormsSheaf s q)

/--
[source] Przyjalkowski2018v2; Deligne1971
[locator] VI.1.1 immediately before Definition 6.5; Definition 3.1.2
[relation] The constructed logarithmic sheaf has the standard local binomial-rank frames.
[status] statement
[scope] Includes q greater than n, where the local frame has rank zero.
-/
def globalLogFormsFrameStatement (I : X.IdealSheafData) (n q : ℕ) : Prop :=
  IsNormalCrossingsBoundary s n I →
    ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty
      ((globalLogFormsSheaf s I q).restrict U.ι ≅
        SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin (n.choose q)))

/--
[source] Przyjalkowski2018v2; Deligne1971
[locator] VI.1.1 preceding Definition 6.5; Definition 3.1.2
[relation] Logarithmic zero-forms recover the actual structure module.
[status] statement
[scope] Normal crossings of the actual boundary is explicit.
-/
def globalLogFormsDegreeZeroStatement (I : X.IdealSheafData) (n : ℕ) : Prop :=
  IsNormalCrossingsBoundary s n I →
    Nonempty (globalLogFormsSheaf s I 0 ≅ SheafOfModules.unit X.ringCatSheaf)

/--
[source] Deligne1971; Mathlib401d
[locator] Definition 3.1.2; exterior powers of a module of rank n
[relation] The actual inclusion from adapted top forms to logarithmic top forms is invertible.
[status] statement
[scope] The differential wedge lands in zero rational degree n+1 on a smooth n-fold.
-/
def globalAdaptedTopDegreeStatement (I : X.IdealSheafData) (f : X.functionField) (n : ℕ) : Prop :=
  SmoothOfRelativeDimension n s → IsIso (globalAdaptedInclusion s I f n)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definition 6.5, viewing f as a meromorphic function; Scheme.fromSpecStalk
[relation] The generic point of the actual P1-valued map factors uniquely through its finite chart.
[status] statement
[scope] This named well-definedness proposition is needed to construct its rational potential.
-/
def genericPointPotentialLiftStatement (w : X ⟶ projectiveLineScheme)
    (h₁ : chartPolynomialBijectiveStatement 1) : Prop :=
  ∃! a : Spec X.functionField ⟶ affineLine ℂ,
    a ≫ finiteChartInclusion h₁ = X.fromSpecStalk (genericPoint X) ≫ w

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definition 6.5; Polynomial.X; Scheme.ΓSpecIso
[relation] Actual rational potential obtained by pulling back the affine coordinate at the generic point.
[status] definition
[scope] Requires the exact named generic-point lift target; no arbitrary rational function is substituted.
-/
def rationalPotentialOfMap (w : X ⟶ projectiveLineScheme)
    {h₁ : chartPolynomialBijectiveStatement 1}
    (h : genericPointPotentialLiftStatement w h₁) : X.functionField :=
  (Scheme.ΓSpecIso X.functionField).hom
    ((Classical.choose h.exists).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).inv Polynomial.X))

/--
[source] Stacks01U2; Stacks01NG
[locator] Section 29.26, flat morphisms; Lemma 27.13.3
[relation] A flat map from an integral scheme to P1 admits the required finite-chart generic-point lift.
[status] statement
[scope] A genuine geometric dependency, not a supplied choice of potential.
-/
def flatPotentialLiftExistsStatement (w : X ⟶ projectiveLineScheme)
    (h₁ : chartPolynomialBijectiveStatement 1) : Prop :=
  Flat w → genericPointPotentialLiftStatement w h₁

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definition 6.5; Polynomial.eval₂RingHom and Spec.map
[relation] The rational potential exactly recovers the lifted generic-point morphism.
[status] statement
[scope] The required equality over C is explicit.
-/
def rationalPotentialRecoversMorphismStatement (w : X ⟶ projectiveLineScheme)
    {h₁ : chartPolynomialBijectiveStatement 1}
    (h : genericPointPotentialLiftStatement w h₁) : Prop :=
  w ≫ projectiveLineStructureMap = s →
    Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
      (functionFieldComplexMap s) (rationalPotentialOfMap w h))) = Classical.choose h.exists

/--
[source] Przyjalkowski2018v2
[locator] Definitions 6.3 and 6.5
[relation] Named generic-point lift target specialized to a tame compactification.
[status] statement
[scope] The integrality instance is supplied by the actual tame total space.
-/
def tameRationalPotentialLiftStatement {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
    (C : TameCompactification n h₀) (h₁ : chartPolynomialBijectiveStatement 1) : Prop :=
  letI := C.integral
  genericPointPotentialLiftStatement C.extension h₁

/--
[source] Przyjalkowski2018v2
[locator] Definition 6.5
[relation] Global adapted sheaf attached directly to the actual tame compactification morphism.
[status] definition
[scope] Both the full boundary and meromorphic potential are constructed from C.
-/
def tameAdaptedLogFormsSheaf {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
    (C : TameCompactification n h₀) {h₁ : chartPolynomialBijectiveStatement 1}
    (h : tameRationalPotentialLiftStatement C h₁) (q : ℕ) : C.totalSpace.Modules :=
  letI := C.integral
  globalAdaptedLogFormsSheaf C.structureMap (totalBoundaryIdeal h₀ C.horizontal)
    (rationalPotentialOfMap C.extension h) q

/--
[source] KKP2017; Przyjalkowski2018v2
[locator] Lemma 2.12; Definition 6.5
[relation] The constructed f-adapted logarithmic sheaves are locally free for tame compactifications.
[status] statement
[scope] This is a substantive well-definedness target, not a hypothesis in the sheaf constructor.
-/
def tameAdaptedLocallyFreeStatement {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
    (C : TameCompactification n h₀) {h₁ : chartPolynomialBijectiveStatement 1}
    (h : tameRationalPotentialLiftStatement C h₁) (q : ℕ) : Prop :=
  (tameAdaptedLogFormsSheaf C h q).IsLocallyFree

end Toric.PrzyjalkowskiLogarithmicFormsStatements
