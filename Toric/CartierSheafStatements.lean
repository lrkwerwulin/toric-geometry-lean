module
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Topology.Sheaves.LocalPredicate
public import Toric.CartierDivisorStatements

/-!
# Cartier sheaves from actual rational functions

On an integral scheme X, rational sections are represented by constant
functions from an open subset U to the existing function field of X.
This representation handles the empty open subset correctly: there is only
one function from the empty type. The ambient space of all functions is
only an implementation device; the rational-section submodule requires
constancy explicitly.

Stacks tag 01X5 identifies the meromorphic sheaf of an integral scheme
with its constant function field. The general Cartier-divisor convention
is the quotient sheaf of tag 02AR, Definition 111.49.1(6)-(7). The code
constructs actual Mathlib sheaves of modules, proves their sheaf conditions,
constructs local trivializations, and proves local freeness and quasi-coherence.
The input Cartier divisors use the explicit locally represented quotient-germ
model of CartierDivisorStatements; its comparison with a literal quotient
sheaf is not silently assumed.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace Toric.CartierSheafStatements

universe u
variable (X : Scheme.{u}) [IsIntegral X]

/-- The ambient function space, before imposing the rational-section condition.

[source] Stacks01X5; Mathlib401d
[locator] Stacks Lemma 31.26.3, tag 01X5; Mathlib/AlgebraicGeometry/FunctionField.lean, Scheme.functionField.
[relation] auxiliary_implementation
[status] definition
[scope] A type synonym for U to K functions; these unrestricted functions are not themselves asserted to be rational or regular sections.
-/
def RationalValueFunctions (U : X.Opens) : Type u := U → X.functionField

/-- The ambient functions have their ordinary pointwise commutative ring structure.

[source] Mathlib401d
[locator] The existing Pi commutative-ring instance, specialized to U to X.functionField; Scheme.functionField field instance in AlgebraicGeometry/FunctionField.lean.
[relation] exact_api_specialization
[status] definition
[scope] This instance is on the explicitly named ambient type, before imposing constancy or divisor conditions.
-/
instance rationalValueFunctionsCommRing (U : X.Opens) :
    CommRing (RationalValueFunctions X U) :=
  inferInstanceAs (CommRing (U → X.functionField))

/-- Regular sections act through their actual germs embedded in the function field.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/FunctionField.lean, stalkFunctionFieldAlgebra and Scheme.algebraMap_germ_eq_germToFunctionField.
[relation] derived_implementation
[status] definition
[scope] A genuine ring map defined uniformly on all opens, including the empty open; no point is chosen.
-/
def sectionGermFunction (U : X.Opens) : Γ(X, U) →+* RationalValueFunctions X U where
  toFun r x := algebraMap (X.presheaf.stalk x.val) X.functionField
    (X.presheaf.germ U x.val x.property r)
  map_zero' := by
    funext x
    change algebraMap (X.presheaf.stalk x.val) X.functionField
      (X.presheaf.germ U x.val x.property 0) = 0
    simp
  map_one' := by
    funext x
    change algebraMap (X.presheaf.stalk x.val) X.functionField
      (X.presheaf.germ U x.val x.property 1) = 1
    simp
  map_add' r s := by
    funext x
    change algebraMap (X.presheaf.stalk x.val) X.functionField
        (X.presheaf.germ U x.val x.property (r + s)) =
      algebraMap (X.presheaf.stalk x.val) X.functionField
        (X.presheaf.germ U x.val x.property r) +
      algebraMap (X.presheaf.stalk x.val) X.functionField
        (X.presheaf.germ U x.val x.property s)
    simp
  map_mul' r s := by
    funext x
    change algebraMap (X.presheaf.stalk x.val) X.functionField
        (X.presheaf.germ U x.val x.property (r * s)) =
      algebraMap (X.presheaf.stalk x.val) X.functionField
        (X.presheaf.germ U x.val x.property r) *
      algebraMap (X.presheaf.stalk x.val) X.functionField
        (X.presheaf.germ U x.val x.property s)
    simp

/-- The actual module action of regular sections on the ambient function space.

[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Defs.lean, RingHom.toAlgebra; sectionGermFunction above.
[relation] derived_implementation
[status] definition
[scope] The algebra structure is induced by the specified germ map; arbitrary pointwise functions are not declared regular.
-/
instance rationalValueFunctionsAlgebra (U : X.Opens) :
    Algebra Γ(X, U) (RationalValueFunctions X U) :=
  (sectionGermFunction X U).toAlgebra

/-- Constant rational functions, with a zero module on the empty open subset.

[source] Stacks01X5; Mathlib401d
[locator] Stacks Lemma 31.26.3, tag 01X5; Mathlib/AlgebraicGeometry/FunctionField.lean, Scheme.algebraMap_germ_eq_germToFunctionField.
[relation] integral_scheme_implementation
[status] definition
[scope] An actual module over Γ(X,U). Constancy is proved stable under the specified scalar action; the empty-open condition is handled by the function type, not an added axiom.
-/
def rationalSections (U : X.Opens) :
    Submodule Γ(X, U) (RationalValueFunctions X U) where
  carrier := {f | ∀ x y : U, f x = f y}
  zero_mem' := by intro x y; rfl
  add_mem' := by intro f g hf hg x y; change f x + g x = f y + g y; rw [hf x y, hg x y]
  smul_mem' := by
    intro r f hf x y
    let : Nonempty U := ⟨x⟩
    change algebraMap (X.presheaf.stalk x.val) X.functionField
        (X.presheaf.germ U x.val x.property r) * f x =
      algebraMap (X.presheaf.stalk y.val) X.functionField
        (X.presheaf.germ U y.val y.property r) * f y
    rw [X.algebraMap_germ_eq_germToFunctionField, X.algebraMap_germ_eq_germToFunctionField,
      hf x y]

/-- Restriction of constant rational sections, with its actual semilinear scalar law.

[source] Stacks01X5; Mathlib401d
[locator] Stacks Lemma 31.26.3, tag 01X5; Mathlib/Topology/Sheaves/Stalks.lean, TopCat.Presheaf.germ_res_apply.
[relation] integral_scheme_implementation
[status] definition
[scope] Restricts functions along the given open inclusion. Semilinearity uses the scheme's actual restriction map, including when an open is empty.
-/
def rationalRestriction {U V : X.Opens} (i : U ⟶ V) :
    rationalSections X V →ₛₗ[(X.presheaf.map i.op).hom] rationalSections X U where
  toFun f := ⟨fun x => f.val ⟨x.val, i.le x.property⟩,
    fun x y => f.property _ _⟩
  map_add' _ _ := rfl
  map_smul' r f := by
    apply Subtype.ext
    funext x
    change algebraMap (X.presheaf.stalk x.val) X.functionField
        (X.presheaf.germ V x.val (i.le x.property) r) * f.val ⟨x.val, i.le x.property⟩ =
      algebraMap (X.presheaf.stalk x.val) X.functionField
        (X.presheaf.germ U x.val x.property (X.presheaf.map i.op r)) *
          f.val ⟨x.val, i.le x.property⟩
    rw [X.presheaf.germ_res_apply]

/-- The actual presheaf of constant rational sections as modules over the structure presheaf.

[source] Stacks01X5; Mathlib401d
[locator] Stacks Lemma 31.26.3, tag 01X5; Mathlib/Algebra/Category/ModuleCat/Presheaf.lean, PresheafOfModules.
[relation] integral_scheme_implementation
[status] definition
[scope] Constructs the functorial restriction laws; sheaf comparison will be separate from the presheaf construction.
-/
def rationalSectionsPresheaf : X.PresheafOfModules where
  obj U := ModuleCat.of Γ(X, U.unop) (rationalSections X U.unop)
  map {U V} i := ModuleCat.ofHom
    (X := ModuleCat.of Γ(X, U.unop) (rationalSections X U.unop))
    (Y := (ModuleCat.restrictScalars (X.presheaf.map i).hom).obj
      (ModuleCat.of Γ(X, V.unop) (rationalSections X V.unop))) {
    toFun := rationalRestriction X i.unop
    map_add' := (rationalRestriction X i.unop).map_add
    map_smul' := (rationalRestriction X i.unop).map_smulₛₗ }
  map_id U := by ext f; rfl
  map_comp i j := by ext f; rfl

/-- On a nonempty open set a constant rational section is exactly one function-field element.

[source] Stacks01X5; Mathlib401d
[locator] Stacks Lemma 31.26.3, tag 01X5; Mathlib/AlgebraicGeometry/FunctionField.lean, Scheme.germToFunctionField and Scheme.algebraMap_germ_eq_germToFunctionField.
[relation] integral_scheme_implementation
[status] definition
[scope] An actual linear equivalence over the actual ring of regular sections. The nonempty-open assumption is explicit and is not imposed on the presheaf itself.
-/
def rationalSectionFieldEquiv (U : X.Opens) [Nonempty U] :
    rationalSections X U ≃ₗ[Γ(X, U)] X.functionField where
  toFun f := f.val (Classical.choice ‹Nonempty U›)
  invFun a := ⟨fun _ => a, fun _ _ => rfl⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    exact f.property _ _
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r f := by
    change algebraMap (X.presheaf.stalk (Classical.choice ‹Nonempty U›).val)
        X.functionField
        (X.presheaf.germ U (Classical.choice ‹Nonempty U›).val
          (Classical.choice ‹Nonempty U›).property r) *
        f.val (Classical.choice ‹Nonempty U›) =
      algebraMap Γ(X, U) X.functionField r * f.val (Classical.choice ‹Nonempty U›)
    rw [X.algebraMap_germ_eq_germToFunctionField]
    rfl

/-- The rational-section module over the empty open has exactly one element.

[source] Stacks01X5; Mathlib401d
[locator] Stacks Lemma 31.26.3, tag 01X5, interpreted as a constant sheaf; the ordinary empty-domain function type.
[relation] derived_implementation
[status] proved
[scope] This verifies the empty-open boundary directly and does not identify that module with the nontrivial function field.
-/
instance rationalSectionsEmptySubsingleton : Subsingleton (rationalSections X ⊥) :=
  ⟨fun _ _ => Subtype.ext (funext fun x => False.elim x.property)⟩

/-- Constancy is local on an integral scheme because two nonempty open sets intersect.

[source] Stacks01X5; Mathlib401d
[locator] Stacks Lemma 31.26.3, tag 01X5; Mathlib/Topology/Sheaves/LocalPredicate.lean, TopCat.LocalPredicate; Mathlib/Topology/Irreducible.lean, nonempty_preirreducible_inter.
[relation] derived_implementation
[status] definition
[scope] The locality law is proved from irreducibility. On a general reducible space, global constancy would not define this local predicate.
-/
def rationalLocalPredicate : TopCat.LocalPredicate (fun _ : X => X.functionField) where
  pred f := ∀ x y, f x = f y
  res i f hf x y := hf (i x) (i y)
  locality f hf x y := by
    obtain ⟨V, hxV, i, hV⟩ := hf x
    obtain ⟨W, hyW, j, hW⟩ := hf y
    obtain ⟨z, hzV, hzW⟩ := nonempty_preirreducible_inter
      V.isOpen W.isOpen ⟨x.val, hxV⟩ ⟨y.val, hyW⟩
    exact (hV ⟨x.val, hxV⟩ ⟨z, hzV⟩).trans (hW ⟨z, hzW⟩ ⟨y.val, hyW⟩)

/-- The constructed rational-section presheaf satisfies the actual sheaf condition.

[source] Stacks01X5; Mathlib401d
[locator] Stacks Lemma 31.26.3, tag 01X5; Mathlib/Topology/Sheaves/LocalPredicate.lean, TopCat.subpresheafToTypes.isSheaf; TopCat.Presheaf.isSheaf_iff_isSheaf_comp'.
[relation] derived_implementation
[status] proved
[scope] Proves the sheaf condition for the explicit constant-function model; this is not only a sheafification or an assumed gluing certificate.
-/
theorem rationalSectionsIsSheaf : TopCat.Presheaf.IsSheaf
    (X := X.toTopCat) (rationalSectionsPresheaf X).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp'
    (forget AddCommGrpCat) (rationalSectionsPresheaf X).presheaf).mpr
  exact TopCat.subpresheafToTypes.isSheaf (rationalLocalPredicate X)

/-- The actual sheaf of rational sections as a Mathlib sheaf of structure modules.

[source] Stacks01X5; Mathlib401d
[locator] Stacks Lemma 31.26.3, tag 01X5; Mathlib/AlgebraicGeometry/Modules/Sheaf.lean, Scheme.Modules; rationalSectionsIsSheaf above.
[relation] integral_scheme_implementation
[status] definition
[scope] Its underlying modules and restriction maps are the explicit constructions above, and the sheaf condition has been proved.
-/
def rationalSectionsSheaf : X.Modules where
  val := rationalSectionsPresheaf X
  isSheaf := rationalSectionsIsSheaf X

open Toric.CartierDivisorStatements

/-- The local regularity condition for a section of the Cartier module O(D).

[source] Stacks02AR; Stacks01X5; CLS2011
[locator] Stacks Definition 111.49.1(6)-(7), tag 02AR, and Lemma 31.26.3, tag 01X5; CLS Theorem 6.0.18, p. 253, local equation construction of O(D).
[relation] derived
[status] definition
[scope] On an integral scheme, every representing local equation times the rational section must lie in the actual embedded local ring. The definition does not assume normality or that D is a difference of effective divisors.
-/
def CartierRegular (D : CartierDivisor X) {U : X.Opens}
    (s : RationalValueFunctions X U) : Prop :=
  ∀ x : U, ∀ f : X.functionFieldˣ,
    quotientGerm X x.val f = cartierGerm X D x.val →
      (f : X.functionField) * s x ∈ regularGermRange X x.val

/-- Actual Γ(U)-modules of rational sections satisfying the Cartier divisor condition.

[source] Stacks02AR; Stacks01X5; CLS2011
[locator] Stacks Definition 111.49.1(6)-(7), tag 02AR, and Lemma 31.26.3, tag 01X5; CLS Theorem 6.0.18, p. 253.
[relation] derived
[status] definition
[scope] This is a genuine submodule of constant rational-value functions, with zero, addition, and scalar closure proved. It is defined for arbitrary integral schemes and actual locally represented Cartier data.
-/
def cartierSections (D : CartierDivisor X) (U : X.Opens) :
    Submodule Γ(X, U) (RationalValueFunctions X U) where
  carrier := {s | (∀ x y : U, s x = s y) ∧ CartierRegular X D s}
  zero_mem' := ⟨fun _ _ => rfl, by intro x f hf; change (f : X.functionField) * 0 ∈ _; simp⟩
  add_mem' := by
    intro s t hs ht
    refine ⟨(rationalSections X U).add_mem hs.1 ht.1, ?_⟩
    intro x f hf
    change (f : X.functionField) * (s x + t x) ∈ regularGermRange X x.val
    rw [mul_add]
    exact (regularGermRange X x.val).add_mem (hs.2 x f hf) (ht.2 x f hf)
  smul_mem' := by
    intro r s hs
    refine ⟨(rationalSections X U).smul_mem r hs.1, ?_⟩
    intro x f hf
    change (f : X.functionField) *
      (algebraMap (X.presheaf.stalk x.val) X.functionField
        (X.presheaf.germ U x.val x.property r) * s x) ∈ regularGermRange X x.val
    rw [mul_left_comm]
    apply (regularGermRange X x.val).mul_mem _ (hs.2 x f hf)
    exact ⟨X.presheaf.germ U x.val x.property r, rfl⟩

/-- The actual semilinear restriction maps of Cartier sections.

[source] Stacks02AR; Stacks01X5; Mathlib401d
[locator] Stacks Definition 111.49.1(6)-(7), tag 02AR, and Lemma 31.26.3, tag 01X5; Mathlib/Topology/Sheaves/Stalks.lean, TopCat.Presheaf.germ_res_apply.
[relation] derived_implementation
[status] definition
[scope] Restriction retains the same rational values and checks the actual local-ring condition at every retained point.
-/
def cartierRestriction (D : CartierDivisor X) {U V : X.Opens} (i : U ⟶ V) :
    cartierSections X D V →ₛₗ[(X.presheaf.map i.op).hom] cartierSections X D U where
  toFun s := ⟨fun x => s.val ⟨x.val, i.le x.property⟩,
    ⟨fun x y => s.property.1 ⟨x.val, i.le x.property⟩ ⟨y.val, i.le y.property⟩,
      fun x f hf => s.property.2 ⟨x.val, i.le x.property⟩ f hf⟩⟩
  map_add' _ _ := rfl
  map_smul' r s := by
    apply Subtype.ext
    funext x
    change algebraMap (X.presheaf.stalk x.val) X.functionField
        (X.presheaf.germ V x.val (i.le x.property) r) * s.val ⟨x.val, i.le x.property⟩ =
      algebraMap (X.presheaf.stalk x.val) X.functionField
        (X.presheaf.germ U x.val x.property (X.presheaf.map i.op r)) *
          s.val ⟨x.val, i.le x.property⟩
    rw [X.presheaf.germ_res_apply]

/-- The actual presheaf of Cartier modules, prior to packaging its sheaf proof.

[source] Stacks02AR; Stacks01X5; Mathlib401d
[locator] Stacks Definition 111.49.1(6)-(7), tag 02AR, and Lemma 31.26.3, tag 01X5; Mathlib/Algebra/Category/ModuleCat/Presheaf.lean, PresheafOfModules.
[relation] derived_implementation
[status] definition
[scope] The functorial restriction laws are proved for the explicit submodules. No abstract line-bundle predicate supplies these objects or maps.
-/
def cartierSectionsPresheaf (D : CartierDivisor X) : X.PresheafOfModules where
  obj U := ModuleCat.of Γ(X, U.unop) (cartierSections X D U.unop)
  map {U V} i := ModuleCat.ofHom
    (X := ModuleCat.of Γ(X, U.unop) (cartierSections X D U.unop))
    (Y := (ModuleCat.restrictScalars (X.presheaf.map i).hom).obj
      (ModuleCat.of Γ(X, V.unop) (cartierSections X D V.unop))) {
    toFun := cartierRestriction X D i.unop
    map_add' := (cartierRestriction X D i.unop).map_add
    map_smul' := (cartierRestriction X D i.unop).map_smulₛₗ }
  map_id U := by ext s; rfl
  map_comp i j := by ext s; rfl

/-- The Cartier regularity condition is local, since it is checked at each point.

[source] Stacks02AR; Stacks01X5; Mathlib401d
[locator] Stacks Definition 111.49.1(6)-(7), tag 02AR, and Lemma 31.26.3, tag 01X5; Mathlib/Topology/Sheaves/LocalPredicate.lean, TopCat.LocalPredicate.
[relation] derived_implementation
[status] definition
[scope] This predicate only handles local-ring membership. It will be conjoined with rational constancy before forming the sheaf.
-/
def cartierRegularLocalPredicate (D : CartierDivisor X) :
    TopCat.LocalPredicate (fun _ : X => X.functionField) where
  pred s := CartierRegular X D s
  res i s hs x f hf := hs (i x) f hf
  locality s hs x f hf := by
    obtain ⟨V, hxV, i, hV⟩ := hs x
    exact hV ⟨x.val, hxV⟩ f hf

/-- The combined local predicate of being a rational Cartier section.

[source] Stacks02AR; Stacks01X5; Mathlib401d
[locator] Stacks Definition 111.49.1(6)-(7), tag 02AR, and Lemma 31.26.3, tag 01X5; Mathlib/Topology/Sheaves/LocalPredicate.lean, TopCat.LocalPredicate.and.
[relation] derived_implementation
[status] definition
[scope] Both global constancy on opens of the integral scheme and Cartier regularity are retained explicitly.
-/
def cartierLocalPredicate (D : CartierDivisor X) :
    TopCat.LocalPredicate (fun _ : X => X.functionField) :=
  (rationalLocalPredicate X).and (cartierRegularLocalPredicate X D)

/-- The explicit Cartier-section presheaf satisfies the sheaf condition.

[source] Stacks02AR; Stacks01X5; Mathlib401d
[locator] Stacks Definition 111.49.1(6)-(7), tag 02AR, and Lemma 31.26.3, tag 01X5; Mathlib/Topology/Sheaves/LocalPredicate.lean, TopCat.subpresheafToTypes.isSheaf.
[relation] derived_implementation
[status] proved
[scope] This proves actual gluing for the displayed rational-section modules. Sheafification is not used to hide a missing presheaf comparison.
-/
theorem cartierSectionsIsSheaf (D : CartierDivisor X) : TopCat.Presheaf.IsSheaf
    (X := X.toTopCat) (cartierSectionsPresheaf X D).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp'
    (forget AddCommGrpCat) (cartierSectionsPresheaf X D).presheaf).mpr
  exact TopCat.subpresheafToTypes.isSheaf (cartierLocalPredicate X D)

/-- O(D), constructed as an actual sheaf of modules on the given scheme.

[source] Stacks02AR; Stacks01X5; CLS2011; Mathlib401d
[locator] Stacks Definition 111.49.1(6)-(7), tag 02AR, and Lemma 31.26.3, tag 01X5; CLS Theorem 6.0.18, p. 253; Mathlib/AlgebraicGeometry/Modules/Sheaf.lean, Scheme.Modules.
[relation] derived
[status] definition
[scope] The sheaf condition is proved on the actual Cartier-section presheaf. Identification with local f inverse times O, local freeness, and toric affine comparisons are separate assertions or constructions below.
-/
def cartierSheaf (D : CartierDivisor X) : X.Modules where
  val := cartierSectionsPresheaf X D
  isSheaf := cartierSectionsIsSheaf X D

/-- The concrete inclusion O(D) into the sheaf of rational functions.

[source] Stacks02AR; Stacks01X5; CLS2011
[locator] Stacks Definition 111.49.1(6)-(7), tag 02AR, and Lemma 31.26.3, tag 01X5; CLS Equation (4.0.6), p. 167, in the normal-variety setting.
[relation] integral_scheme_implementation
[status] definition
[scope] A morphism of actual Mathlib sheaves of modules, defined by the underlying inclusion of rational-value functions. The integral-scheme definition uses local equations and does not presuppose the normal-variety valuation description.
-/
def cartierSheafInclusion (D : CartierDivisor X) :
    cartierSheaf X D ⟶ rationalSectionsSheaf X where
  val := {
    app U := ModuleCat.ofHom {
      toFun s := ⟨s.val, s.property.1⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    naturality i := by ext s; rfl }

/-- Multiplication by an actual local-ring unit preserves and reflects local regularity.

[source] Stacks02AR; Mathlib401d
[locator] Stacks Definition 111.49.1(7), tag 02AR, quotient by local units; Mathlib RingHom range and Units inverse laws.
[relation] elementary_derived
[status] proved
[scope] This is an explicit local-ring image calculation, not a theorem attributed verbatim to the cited definition.
-/
theorem localUnit_mul_mem_iff (x : X) (v : (X.presheaf.stalk x)ˣ)
    (s : X.functionField) :
    algebraMap (X.presheaf.stalk x) X.functionField (v : X.presheaf.stalk x) * s ∈
        regularGermRange X x ↔ s ∈ regularGermRange X x := by
  constructor
  · intro h
    have hmul := (regularGermRange X x).mul_mem
      (show algebraMap (X.presheaf.stalk x) X.functionField
        ((v⁻¹ : (X.presheaf.stalk x)ˣ) : X.presheaf.stalk x) ∈ regularGermRange X x from
          ⟨_, rfl⟩) h
    simpa only [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] using hmul
  · intro h
    exact (regularGermRange X x).mul_mem ⟨_, rfl⟩ h

/-- Equivalent Cartier equations impose the same regularity condition on rational sections.

[source] Stacks02AR; Stacks01X5
[locator] Stacks Definition 111.49.1(6)-(7), tag 02AR, with Lemma 31.26.3, tag 01X5.
[relation] derived
[status] proved
[scope] Equality in the actual quotient group yields an actual local unit witnessing independence of the chosen representative; no representative-independence assumption is added.
-/
theorem sameCartierGermRegularIff (x : X) (f g : X.functionFieldˣ)
    (hfg : quotientGerm X x f = quotientGerm X x g) (s : X.functionField) :
    (f : X.functionField) * s ∈ regularGermRange X x ↔
      (g : X.functionField) * s ∈ regularGermRange X x := by
  have hmem : f / g ∈ stalkUnitSubgroup X x :=
    (QuotientGroup.eq_iff_div_mem).mp hfg
  obtain ⟨v, hv⟩ := hmem
  have heq : f = stalkUnitMap X x v * g := by
    rw [hv]
    exact (div_mul_cancel f g).symm
  rw [heq]
  change (algebraMap (X.presheaf.stalk x) X.functionField
    (v : X.presheaf.stalk x) * (g : X.functionField)) * s ∈ regularGermRange X x ↔ _
  rw [mul_assoc]
  exact localUnit_mul_mem_iff X x v ((g : X.functionField) * s)

/-- One equation representing D on U suffices to check the universal representative condition.

[source] Stacks02AR; Stacks01X5; CLS2011
[locator] Stacks Definition 111.49.1(7), tag 02AR, and Lemma 31.26.3, tag 01X5; CLS Theorem 6.0.18, p. 253, construction from local equations.
[relation] derived
[status] proved
[scope] This proves the intended reciprocal-local-equation condition on any integral scheme, including empty opens, with no normality or effective-difference hypothesis.
-/
theorem cartierRegular_iff_of_represents (D : CartierDivisor X) (U : X.Opens)
    (f : X.functionFieldˣ) (hf : RepresentsOn X D U f)
    (s : RationalValueFunctions X U) :
    CartierRegular X D s ↔
      ∀ x : U, (f : X.functionField) * s x ∈ regularGermRange X x.val := by
  constructor
  · intro hs x
    exact hs x f (hf x.val x.property)
  · intro hs x g hg
    exact (sameCartierGermRegularIff X x.val g f
      (hg.trans (hf x.val x.property).symm) (s x)).mpr (hs x)

/-- The zero Cartier condition is precisely membership in each actual local ring.

[source] Stacks02AR; Stacks01X5
[locator] Stacks Definition 111.49.1(7), tag 02AR, neutral Cartier class; Lemma 31.26.3, tag 01X5.
[relation] derived
[status] proved
[scope] This lemma identifies the explicit predicate, before constructing the global structure-sheaf comparison.
-/
theorem cartierRegular_zero_iff (U : X.Opens) (s : RationalValueFunctions X U) :
    CartierRegular X 0 s ↔ ∀ x : U, s x ∈ regularGermRange X x.val := by
  have hrep : RepresentsOn X 0 U 1 := by
    intro x hx
    exact (quotientGerm X x).map_one
  simpa only [Units.val_one, one_mul] using
    cartierRegular_iff_of_represents X 0 U 1 hrep s

/-- The actual linear map from regular sections to zero-Cartier sections.

[source] Stacks02AR; Stacks01X5; Mathlib401d
[locator] Stacks Definition 111.49.1(7), tag 02AR, and Lemma 31.26.3, tag 01X5; Mathlib/AlgebraicGeometry/FunctionField.lean, Scheme.algebraMap_germ_eq_germToFunctionField.
[relation] derived_implementation
[status] definition
[scope] Regular sections are sent to their actual rational germs on the specified open set. Linearity is proved over the actual ring Γ(X,U).
-/
def structureSectionToZero (U : X.Opens) :
    Γ(X, U) →ₗ[Γ(X, U)] cartierSections X 0 U where
  toFun r := ⟨sectionGermFunction X U r, by
    refine ⟨?_, (cartierRegular_zero_iff X U _).mpr ?_⟩
    · intro x y
      let : Nonempty U := ⟨x⟩
      change algebraMap (X.presheaf.stalk x.val) X.functionField
          (X.presheaf.germ U x.val x.property r) =
        algebraMap (X.presheaf.stalk y.val) X.functionField
          (X.presheaf.germ U y.val y.property r)
      rw [X.algebraMap_germ_eq_germToFunctionField,
        X.algebraMap_germ_eq_germToFunctionField]
    · intro x
      exact ⟨X.presheaf.germ U x.val x.property r, rfl⟩⟩
  map_add' r s := by
    apply Subtype.ext
    exact (sectionGermFunction X U).map_add r s
  map_smul' r s := by
    apply Subtype.ext
    exact (sectionGermFunction X U).map_mul r s

/-- The regular-section maps assemble to a morphism from the structure sheaf to O(0).

[source] Stacks02AR; Stacks01X5; Mathlib401d
[locator] Stacks Definition 111.49.1(7), tag 02AR, and Lemma 31.26.3, tag 01X5; Mathlib/Topology/Sheaves/Stalks.lean, TopCat.Presheaf.germ_res_apply.
[relation] derived_implementation
[status] definition
[scope] Naturality is checked against the actual restriction maps of the scheme and the constructed Cartier sheaf.
-/
def structureToZeroCartierSheaf : SheafOfModules.unit X.ringCatSheaf ⟶ cartierSheaf X 0 where
  val := {
    app U := ModuleCat.ofHom
      (X := (SheafOfModules.unit X.ringCatSheaf).val.obj U)
      (Y := (cartierSheaf X 0).val.obj U) (structureSectionToZero X U.unop)
    naturality {U V} i := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      apply Subtype.ext
      funext x
      exact congrArg (algebraMap (X.presheaf.stalk x.val) X.functionField)
        (X.presheaf.germ_res_apply i.unop x.val x.property r) }

/-- The structure-sheaf comparison is injective on every open set.

[source] Stacks01X5; Mathlib401d
[locator] Stacks Lemma 31.26.3, tag 01X5; Mathlib/AlgebraicGeometry/FunctionField.lean, IsFractionRing instance for stalks; Mathlib/Topology/Sheaves/Stalks.lean, TopCat.Presheaf.section_ext.
[relation] derived_implementation
[status] proved
[scope] The proof works on empty opens as well, by sheaf section extensionality, and uses actual local-ring embeddings into the function field.
-/
theorem structureToZeroCartierSheaf_injective (U : X.Opens) :
    Function.Injective ((structureToZeroCartierSheaf X).val.app (op U)) := by
  intro r s hrs
  apply TopCat.Presheaf.section_ext X.sheaf U r s
  intro x hx
  apply IsFractionRing.injective (X.presheaf.stalk x) X.functionField
  exact congrArg (fun t : cartierSections X 0 U => t.val ⟨x, hx⟩) hrs

/-- Every zero-Cartier rational section is an actual regular section on the same open set.

[source] Stacks01X5; Mathlib401d
[locator] Stacks Lemma 31.26.3, tag 01X5; Mathlib/Topology/Sheaves/Stalks.lean, TopCat.Presheaf.exists_le_germ_eq and app_surjective_of_injective_of_locally_surjective.
[relation] derived_implementation
[status] proved
[scope] Local-ring preimages are represented by actual neighborhood sections and glued using the existing structure sheaf. This proves the global comparison without assuming affine opens or normality.
-/
theorem structureToZeroCartierSheaf_surjective (U : X.Opens) :
    Function.Surjective ((structureToZeroCartierSheaf X).val.app (op U)) := by
  let φ := (SheafOfModules.toSheaf X.ringCatSheaf).map (structureToZeroCartierSheaf X)
  change Function.Surjective (φ.hom.app (op U))
  apply TopCat.Presheaf.app_surjective_of_injective_of_locally_surjective φ U
  · intro x hx
    exact TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective
      (fun V => structureToZeroCartierSheaf_injective X V) x
  · intro t x hx
    change cartierSections X 0 U at t
    have ht : t.val ⟨x, hx⟩ ∈ regularGermRange X x :=
      (cartierRegular_zero_iff X U t.val).mp t.property.2 ⟨x, hx⟩
    obtain ⟨a, ha⟩ := ht
    obtain ⟨V, hVU, hxV, r, hr⟩ := X.presheaf.exists_le_germ_eq a hx
    refine ⟨V, hxV, homOfLE hVU, r, ?_⟩
    apply Subtype.ext
    funext y
    let : Nonempty V := ⟨⟨x, hxV⟩⟩
    change algebraMap (X.presheaf.stalk y.val) X.functionField
        (X.presheaf.germ V y.val y.property r) = t.val ⟨y.val, hVU y.property⟩
    calc
      _ = X.germToFunctionField V r := X.algebraMap_germ_eq_germToFunctionField y.property r
      _ = t.val ⟨x, hx⟩ := by
        rw [← X.algebraMap_germ_eq_germToFunctionField hxV r, hr, ha]
      _ = t.val ⟨y.val, hVU y.property⟩ := t.property.1 _ _

/-- The structure-sheaf comparison is an actual isomorphism of sheaves of modules.

[source] Stacks02AR; Stacks01X5; Mathlib401d
[locator] Stacks Definition 111.49.1(7), tag 02AR, and Lemma 31.26.3, tag 01X5; Mathlib/AlgebraicGeometry/Modules/Sheaf.lean, Scheme.Modules.Hom.isIso_iff_isIso_app.
[relation] derived_implementation
[status] proved
[scope] The isomorphism is proved from the previously checked injectivity and surjectivity on every open, including the empty open.
-/
instance structureToZeroCartierSheaf_isIso : IsIso (structureToZeroCartierSheaf X) := by
  apply (Scheme.Modules.Hom.isIso_iff_isIso_app).mpr
  intro U
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨structureToZeroCartierSheaf_injective X U, structureToZeroCartierSheaf_surjective X U⟩

/-- The checked identification of O(0) with the actual structure module sheaf.

[source] Stacks02AR; Stacks01X5
[locator] Stacks Definition 111.49.1(7), tag 02AR, and Lemma 31.26.3, tag 01X5.
[relation] derived
[status] definition
[scope] An actual categorical isomorphism with inverse supplied by the proved comparison, not an existential target or an arbitrary chosen isomorphism hypothesis.
-/
def zeroCartierSheafIso : SheafOfModules.unit X.ringCatSheaf ≅ cartierSheaf X 0 :=
  asIso (structureToZeroCartierSheaf X)

/-- A rational function regular in all local rings on a nonempty open is a global regular section.

[source] Stacks01X5; Mathlib401d
[locator] Stacks Lemma 31.26.3, tag 01X5; structureToZeroCartierSheaf_surjective above, proved using Mathlib sheaf gluing.
[relation] derived
[status] proved
[scope] This discharges the earlier regularOnSectionComparisonStatement for every integral scheme and nonempty open; it makes no affine or normality assumption.
-/
theorem regularOnSectionComparison (U : X.Opens) [Nonempty U] (f : X.functionField) :
    regularOnSectionComparisonStatement X U f := by
  constructor
  · intro hf
    let s : cartierSections X 0 U := ⟨fun _ => f,
      ⟨fun _ _ => rfl, (cartierRegular_zero_iff X U _).mpr (fun x => hf x.val x.property)⟩⟩
    obtain ⟨r, hr⟩ := structureToZeroCartierSheaf_surjective X U s
    refine ⟨r, ?_⟩
    let x : U := Classical.choice ‹Nonempty U›
    have hx := congrArg (fun t : cartierSections X 0 U => t.val x) hr
    change algebraMap (X.presheaf.stalk x.val) X.functionField
      (X.presheaf.germ U x.val x.property r) = f at hx
    exact (X.algebraMap_germ_eq_germToFunctionField x.property r).symm.trans hx
  · rintro ⟨r, rfl⟩ x hx
    refine ⟨X.presheaf.germ U x hx r, ?_⟩
    exact X.algebraMap_germ_eq_germToFunctionField hx r

/-- Multiplication by a local equation identifies Cartier sections with zero-Cartier sections.

[source] Stacks02AR; Stacks01X5; CLS2011
[locator] Stacks Definition 111.49.1(7), tag 02AR, and Lemma 31.26.3, tag 01X5; CLS Theorem 6.0.18, p. 253, construction of O(D) from local equations.
[relation] derived
[status] definition
[scope] An actual Γ(X,U)-linear equivalence s ↦ f*s, with inverse t ↦ f inverse*t. The only local hypothesis is that f represents D on U, not any freeness or bijectivity conclusion.
-/
def cartierLocalZeroEquiv (D : CartierDivisor X) (U : X.Opens)
    (f : X.functionFieldˣ) (hf : RepresentsOn X D U f) :
    cartierSections X D U ≃ₗ[Γ(X, U)] cartierSections X 0 U where
  toFun s := ⟨fun x => (f : X.functionField) * s.val x, by
    refine ⟨fun x y => congrArg ((f : X.functionField) * ·) (s.property.1 x y), ?_⟩
    exact (cartierRegular_zero_iff X U _).mpr
      ((cartierRegular_iff_of_represents X D U f hf s.val).mp s.property.2)⟩
  invFun s := ⟨fun x => ((f⁻¹ : X.functionFieldˣ) : X.functionField) * s.val x, by
    refine ⟨fun x y => congrArg (((f⁻¹ : X.functionFieldˣ) : X.functionField) * ·)
      (s.property.1 x y), ?_⟩
    apply (cartierRegular_iff_of_represents X D U f hf _).mpr
    intro x
    simpa only [← mul_assoc, Units.mul_inv, one_mul] using
      (cartierRegular_zero_iff X U s.val).mp s.property.2 x⟩
  left_inv s := by
    apply Subtype.ext
    funext x
    change ((f⁻¹ : X.functionFieldˣ) : X.functionField) * ((f : X.functionField) * s.val x) = _
    simp only [← mul_assoc, Units.inv_mul, one_mul]
  right_inv s := by
    apply Subtype.ext
    funext x
    change (f : X.functionField) * (((f⁻¹ : X.functionFieldˣ) : X.functionField) * s.val x) = _
    simp only [← mul_assoc, Units.mul_inv, one_mul]
  map_add' s t := by
    apply Subtype.ext
    funext x
    exact mul_add (f : X.functionField) (s.val x) (t.val x)
  map_smul' r s := by
    apply Subtype.ext
    funext x
    exact mul_left_comm (f : X.functionField)
      (algebraMap (X.presheaf.stalk x.val) X.functionField
        (X.presheaf.germ U x.val x.property r)) (s.val x)

/-- The local-equation linear equivalences form an actual isomorphism on the open site.

[source] Stacks02AR; Stacks01X5; CLS2011; Mathlib401d
[locator] Stacks Definition 111.49.1(7), tag 02AR, and Lemma 31.26.3, tag 01X5; CLS Theorem 6.0.18, p. 253; Mathlib PresheafOfModules.isoMk and SheafOfModules.overFunctor.
[relation] derived_implementation
[status] definition
[scope] This is an isomorphism of actual sheaves on the site of opens over U. The multiplication formulas are checked to commute with every restriction.
-/
def cartierLocalZeroSheafIso (D : CartierDivisor X) (U : X.Opens)
    (f : X.functionFieldˣ) (hf : RepresentsOn X D U f) :
    (cartierSheaf X D).over U ≅ (cartierSheaf X 0).over U :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    PresheafOfModules.isoMk
      (fun V => (cartierLocalZeroEquiv X D V.unop.left f
        (fun x hx => hf x (V.unop.hom.le hx))).toModuleIso)
      (by intro V W i; ext s; rfl)

/-- An actual local trivialization of O(D) as the structure module on the open site.

[source] Stacks02AR; Stacks01X5; CLS2011
[locator] Stacks Definition 111.49.1(7), tag 02AR, and Lemma 31.26.3, tag 01X5; CLS Theorem 6.0.18, p. 253.
[relation] derived
[status] definition
[scope] Composes multiplication by the local equation with the proved O(0) comparison. It proves local rank one directly for integral schemes, extending the cited CLS normal-variety setting.
-/
def cartierLocalSheafIso (D : CartierDivisor X) (U : X.Opens)
    (f : X.functionFieldˣ) (hf : RepresentsOn X D U f) :
    (cartierSheaf X D).over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U :=
  cartierLocalZeroSheafIso X D U f hf ≪≫
    (SheafOfModules.overFunctor X.ringCatSheaf U).mapIso (zeroCartierSheafIso X).symm

/-- The local trivialization on the actual open subscheme U.

[source] Stacks02AR; Stacks01X5; CLS2011; Mathlib401d
[locator] Stacks Definition 111.49.1(7), tag 02AR, and Lemma 31.26.3, tag 01X5; CLS Theorem 6.0.18, p. 253; Mathlib/AlgebraicGeometry/Modules/Sheaf.lean, Scheme.Modules.overFunctorEquiv and restrictUnitIso.
[relation] derived_implementation
[status] definition
[scope] An actual isomorphism in U.toScheme.Modules. It is transported from the checked open-site isomorphism through Mathlib's existing equivalence of module-sheaf categories.
-/
def cartierRestrictTrivialization (D : CartierDivisor X) (U : X.Opens)
    (f : X.functionFieldˣ) (hf : RepresentsOn X D U f) :
    (cartierSheaf X D).restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf :=
  ((Scheme.Modules.overFunctorEquiv U).app (cartierSheaf X D)).symm ≪≫
    (Scheme.Modules.overEquiv U).functor.mapIso (cartierLocalSheafIso X D U f hf) ≪≫
    (Scheme.Modules.overFunctorEquiv U).app (SheafOfModules.unit X.ringCatSheaf) ≪≫
    Scheme.Modules.restrictUnitIso U.ι

/-- Every point has a neighborhood on which the actual Cartier sheaf is free of rank one.

[source] Stacks02AR; Stacks01X5; Stacks0B8M; CLS2011
[locator] Stacks Definition 111.49.1(7), tag 02AR; Lemma 31.26.3, tag 01X5; Lemma 17.25.4, tag 0B8M; CLS Theorem 6.0.18, p. 253.
[relation] derived
[status] proved
[scope] The theorem supplies actual open subschemes and actual isomorphisms to their structure module. It does not claim that Mathlib already has a global Picard group of sheaves or a Cartier-to-Picard equivalence.
-/
theorem cartierSheafLocallyRankOne (D : CartierDivisor X) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧
      Nonempty ((cartierSheaf X D).restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) := by
  let e := localEquationAt X D x
  exact ⟨e.neighborhood, e.mem,
    ⟨cartierRestrictTrivialization X D e.neighborhood e.equation e.represents⟩⟩

/-- A single local equation gives an actual isomorphism from a free sheaf on one generator.

[source] Stacks0B8M; Stacks02AR; Mathlib401d
[locator] Stacks Lemma 17.25.4, tag 0B8M; Definition 111.49.1(7), tag 02AR; Mathlib/Algebra/Category/ModuleCat/Sheaf/Free.lean, SheafOfModules.free; CategoryTheory.Limits.coproductUniqueIso.
[relation] derived_implementation
[status] definition
[scope] The index type is the actual singleton PUnit. This provides the precise free object used by Mathlib's local-generator API rather than an unspecified rank predicate.
-/
def cartierSingletonFreeIso (D : CartierDivisor X) (U : X.Opens)
    (f : X.functionFieldˣ) (hf : RepresentsOn X D U f) :
    SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit.{u + 1} ≅
      (cartierSheaf X D).over U :=
  CategoryTheory.Limits.coproductUniqueIso
    (fun _ : PUnit.{u + 1} => SheafOfModules.unit (X.ringCatSheaf.over U)) ≪≫
    (cartierLocalSheafIso X D U f hf).symm

/-- Actual local generating sections of O(D), one on each chosen Cartier neighborhood.

[source] Stacks02AR; Stacks0B8M; Mathlib401d
[locator] Stacks Definition 111.49.1(7), tag 02AR, and Lemma 17.25.4, tag 0B8M; Mathlib/Algebra/Category/ModuleCat/Sheaf/Generators.lean, LocalGeneratorsData and GeneratingSections.ofEpi.
[relation] derived_implementation
[status] definition
[scope] The cover is proved to cover every point using the actual Cartier local-equation witnesses, and every generating family has singleton index type. No local-freeness premise is stored in this data.
-/
def cartierLocalGenerators (D : CartierDivisor X) :
    (cartierSheaf X D).LocalGeneratorsData where
  I := X
  X x := (localEquationAt X D x).neighborhood
  coversTop := by
    rw [Opens.coversTop_iff, IsOpenCover]
    apply top_unique
    intro x hx
    exact Opens.mem_iSup.mpr ⟨x, (localEquationAt X D x).mem⟩
  generators x :=
    (SheafOfModules.free.generatingSections PUnit.{u + 1}).ofEpi
      (cartierSingletonFreeIso X D (localEquationAt X D x).neighborhood
        (localEquationAt X D x).equation (localEquationAt X D x).represents).hom

/-- The actual local generators are free generators, verified from their explicit isomorphisms.

[source] Stacks0B8M; Mathlib401d
[locator] Stacks Lemma 17.25.4, tag 0B8M; Mathlib/Algebra/Category/ModuleCat/Sheaf/LocallyFree.lean, LocalGeneratorsData.IsLocallyFreeData; GeneratingSections.ofEpi_π and free.generatingSections_π.
[relation] derived_implementation
[status] proved
[scope] The class instance is proved, rather than inserted as an assumption in the generator structure. The proof uses the previously constructed isomorphism from the singleton free sheaf.
-/
instance cartierLocalGeneratorsIsLocallyFreeData (D : CartierDivisor X) :
    (cartierLocalGenerators X D).IsLocallyFreeData where
  isIso x := by
    change X at x
    let R := X.ringCatSheaf.over (localEquationAt X D x).neighborhood
    let e := cartierSingletonFreeIso X D (localEquationAt X D x).neighborhood
      (localEquationAt X D x).equation (localEquationAt X D x).represents
    change IsIso ((SheafOfModules.free.generatingSections (R := R)
      PUnit.{u + 1}).ofEpi e.hom).π
    have heq : ((SheafOfModules.free.generatingSections (R := R)
        PUnit.{u + 1}).ofEpi e.hom).π = e.hom := by
      rw [SheafOfModules.GeneratingSections.ofEpi_π,
        SheafOfModules.free.generatingSections_π]
      exact Category.id_comp e.hom
    exact heq.symm ▸ e.isIso_hom

/-- The actual Cartier sheaf is locally free in Mathlib's existing sense.

[source] Stacks0B8M; Mathlib401d
[locator] Stacks Lemma 17.25.4, tag 0B8M; Mathlib/Algebra/Category/ModuleCat/Sheaf/LocallyFree.lean, SheafOfModules.IsLocallyFree and LocalGeneratorsData.isLocallyFree (tag 01C6).
[relation] derived_implementation
[status] proved
[scope] A genuine instance for cartierSheaf in the existing category. Rank one is additionally witnessed by the explicit singleton generators and cartierSheafLocallyRankOne.
-/
instance cartierSheafIsLocallyFree (D : CartierDivisor X) :
    (cartierSheaf X D).IsLocallyFree :=
  (cartierLocalGenerators X D).isLocallyFree

/-- The constructed Cartier sheaf is quasi-coherent, through the proved local-freeness instance.

[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Sheaf/LocallyFree.lean, the IsLocallyFree-to-IsQuasicoherent instance via LocalGeneratorsData.quasiCoherentData.
[relation] exact_api_specialization
[status] proved
[scope] This uses Mathlib's actual quasi-coherence predicate on the constructed sheaf; no separate abstract certificate is introduced.
-/
theorem cartierSheafIsQuasicoherent (D : CartierDivisor X) :
    (cartierSheaf X D).IsQuasicoherent :=
  (cartierLocalGenerators X D).quasiCoherentData.isQuasicoherent

/-- A principal Cartier divisor gives a globally trivial actual module sheaf.

[source] Stacks02AR; Stacks01X5; CLS2011
[locator] Stacks Definition 111.49.1(7), tag 02AR, and Lemma 31.26.3, tag 01X5; CLS Proposition 4.0.29, p. 168, and Theorem 6.0.18, p. 253.
[relation] derived
[status] definition
[scope] The isomorphism is explicitly multiplication by f on O(div(f)), followed by the checked O(0) comparison. The CLS normal-variety result is extended here by a proved integral-scheme construction.
-/
def principalCartierSheafIso (f : X.functionFieldˣ) :
    cartierSheaf X (principalCartier X f) ≅ SheafOfModules.unit X.ringCatSheaf := by
  let e : cartierSheaf X (principalCartier X f) ≅ cartierSheaf X 0 :=
    (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk
      (fun U => (cartierLocalZeroEquiv X (principalCartier X f) U.unop f
        (fun _ _ => rfl)).toModuleIso)
      (by intro U V i; ext s; rfl))
  exact e ≪≫ (zeroCartierSheafIso X).symm

/-- The actual affine Cartier sheaf is the tilde sheaf of its actual global section module.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Modules/Tilde.lean, Scheme.Modules.fromTildeΓ, Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent, and moduleSpecΓFunctor.
[relation] exact_api_specialization
[status] definition
[scope] Uses the existing affine module-sheaf comparison and the quasi-coherence proved above. Identification of this actual section module with a prescribed toric Laurent module is deliberately a separate bridge.
-/
def cartierAffineTildeIso (A : CommRingCat.{u}) [IsDomain A]
    (D : CartierDivisor (Spec A)) :
    AlgebraicGeometry.tilde ((moduleSpecΓFunctor (R := A)).obj (cartierSheaf (Spec A) D)) ≅
      cartierSheaf (Spec A) D := by
  let : (cartierSheaf (Spec A) D).IsQuasicoherent := cartierSheafIsQuasicoherent (Spec A) D
  let : IsIso (cartierSheaf (Spec A) D).fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (cartierSheaf (Spec A) D)
  exact @asIso _ _ _ _ (cartierSheaf (Spec A) D).fromTildeΓ this

end Toric.CartierSheafStatements
