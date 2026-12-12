module

public import Toric.FullBook.WeilDivisors
public import Toric.FullBook.CoherentSheaves
public import Toric.CartierSheafStatements
public import Mathlib.Basic.Complex.Basic

/-!
# CLS equation (4.0.6): the sheaf of a Weil divisor

Sections are actual constant rational-value functions satisfying the order
inequalities at all codimension-one points of their domain. The empty open has
one function, hence the zero module. The sheaf axiom is proved for these exact
sections; it is not introduced through a replacement sheafification.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open Toric.CartierSheafStatements
open Toric.FullBook.WeilDivisors Toric.PrincipalDivisorStatements

namespace Toric.FullBook.DivisorialSheaves

universe u
variable (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]

/-- [source] CLS2011 [locator] equation (4.0.6).
[relation] the literal order inequality for a rational function, with zero admitted separately.
[status] definition [scope] Mathlib's arbitrary order value at zero is never used to reject a zero section. -/
def SatisfiesBound (D : Divisor X) {U : X.Opens} (f : RationalValueFunctions X U) : Prop :=
  ∀ (x : U) (_ : Order.coheight x.val = 1),
    f x = 0 ∨ -D.val x.val ≤ Scheme.ord (f x) x.val

/-- [source] CLS2011 [locator] equation (4.0.6) and Proposition 4.0.27.
[relation] the actual submodule of constant rational functions with the required divisor inequalities.
[status] construction [scope] the DVR hypothesis at prime divisors is explicit and independently stated in WeilDivisors. -/
def sections (hDVR : ∀ p : PrimeDivisor X, IsDiscreteValuationRing (primeLocalRing X p))
    (D : Divisor X) (U : X.Opens) : Submodule Γ(X, U) (RationalValueFunctions X U) where
  carrier := {f | (∀ x y : U, f x = f y) ∧ SatisfiesBound X D f}
  zero_mem' := ⟨fun _ _ => rfl,fun _ _ => Or.inl rfl⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨(rationalSections X U).add_mem hf.1 hg.1,?_⟩
    intro x hx
    change f x + g x = 0 ∨ -D.val x.val ≤ Scheme.ord (f x+g x) x.val
    rcases hf.2 x hx with hf0 | hfb
    · simpa [hf0] using hg.2 x hx
    rcases hg.2 x hx with hg0 | hgb
    · simpa [hg0] using hf.2 x hx
    by_cases hfg : f x + g x = 0
    · exact Or.inl hfg
    letI := hDVR ⟨x.val,hx⟩
    exact Or.inr ((le_min hfb hgb).trans (Scheme.ord_add hfg))
  smul_mem' := by
    intro r f hf
    refine ⟨(rationalSections X U).smul_mem r hf.1,?_⟩
    intro x hx
    letI : Nonempty U := ⟨x⟩
    by_cases hr : r = 0
    · subst r
      exact Or.inl (by rw [zero_smul]; rfl)
    rcases hf.2 x hx with hf0 | hfb
    · exact Or.inl (by change _ * f x = 0; rw [hf0,mul_zero])
    apply Or.inr
    have hb := Scheme.ord_le_smul (X := X) x.property hr (f x)
    change -D.val x.val ≤ Scheme.ord
      (algebraMap (X.presheaf.stalk x.val) X.functionField
        (X.presheaf.germ U x.val x.property r) * f x) x.val
    rw [X.algebraMap_germ_eq_germToFunctionField]
    exact hfb.trans hb

/-- [source] CLS2011 [locator] restrictions in equation (4.0.6).
[relation] restriction of the same rational function is semilinear over the actual restriction of regular sections.
[status] construction [scope] no points or coordinates are chosen. -/
def restrict (hDVR : ∀ p : PrimeDivisor X, IsDiscreteValuationRing (primeLocalRing X p))
    (D : Divisor X) {U V : X.Opens} (i : U ⟶ V) :
    sections X hDVR D V →ₛₗ[(X.presheaf.map i.op).hom] sections X hDVR D U where
  toFun f := ⟨fun x => f.val ⟨x.val,i.le x.property⟩,
    ⟨fun x y => f.property.1 _ _,fun x hx => f.property.2 ⟨x.val,i.le x.property⟩ hx⟩⟩
  map_add' _ _ := rfl
  map_smul' r f := by
    apply Subtype.ext
    funext x
    change algebraMap (X.presheaf.stalk x.val) X.functionField
        (X.presheaf.germ V x.val (i.le x.property) r) * f.val ⟨x.val,i.le x.property⟩ =
      algebraMap (X.presheaf.stalk x.val) X.functionField
        (X.presheaf.germ U x.val x.property (X.presheaf.map i.op r)) *
          f.val ⟨x.val,i.le x.property⟩
    rw [X.presheaf.germ_res_apply]

/-- [source] CLS2011 [locator] equation (4.0.6).
[relation] the actual presheaf of modules with the constructed order-bounded sections and restrictions.
[status] construction [scope] identity and composition hold for the original functions. -/
def presheaf (hDVR : ∀ p : PrimeDivisor X, IsDiscreteValuationRing (primeLocalRing X p))
    (D : Divisor X) : X.PresheafOfModules where
  obj U := ModuleCat.of Γ(X,U.unop) (sections X hDVR D U.unop)
  map {U V} i := ModuleCat.ofHom
    (X := ModuleCat.of Γ(X,U.unop) (sections X hDVR D U.unop))
    (Y := (ModuleCat.restrictScalars (X.presheaf.map i).hom).obj
      (ModuleCat.of Γ(X,V.unop) (sections X hDVR D V.unop))) {
    toFun := restrict X hDVR D i.unop
    map_add' := (restrict X hDVR D i.unop).map_add
    map_smul' := (restrict X hDVR D i.unop).map_smulₛₗ }
  map_id _ := by ext f x; rfl
  map_comp _ _ := by ext f x; rfl

/-- [source] CLS2011 [locator] the local divisor inequalities in equation (4.0.6).
[relation] order bounds are a local predicate on rational-value functions.
[status] proved construction [scope] constancy is combined separately below. -/
def boundPredicate (D : Divisor X) : TopCat.LocalPredicate (fun _ : X => X.functionField) where
  pred f := SatisfiesBound X D f
  res i f hf x hx := hf (i x) hx
  locality f h x hx := by
    obtain ⟨V,hxV,i,hi⟩ := h x
    exact hi ⟨x.val,hxV⟩ hx

/-- [source] CLS2011 [locator] equation (4.0.6).
[relation] the conjunction of actual rational constancy and all local order bounds.
[status] construction [scope] the constant-rational predicate uses integrality of X. -/
def localPredicate (D : Divisor X) : TopCat.LocalPredicate (fun _ : X => X.functionField) :=
  (rationalLocalPredicate X).and (boundPredicate X D)

/-- [source] CLS2011 [locator] sheaf assertion in Proposition 4.0.27.
[relation] the exact constructed presheaf satisfies the actual sheaf axiom.
[status] proved construction [scope] coherence remains a separate statement. -/
theorem isSheaf (hDVR : ∀ p : PrimeDivisor X, IsDiscreteValuationRing (primeLocalRing X p))
    (D : Divisor X) : TopCat.Presheaf.IsSheaf (X := X.toTopCat) (presheaf X hDVR D).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp'
    (forget AddCommGrpCat) (presheaf X hDVR D).presheaf).mpr
  exact TopCat.subpresheafToTypes.isSheaf (localPredicate X D)

/-- [source] CLS2011 [locator] O_X(D), equation (4.0.6).
[relation] the actual sheaf of modules associated with a Weil divisor.
[status] construction [scope] all sections, module operations and restrictions were constructed before the sheaf was packaged. -/
def sheaf (hDVR : ∀ p : PrimeDivisor X, IsDiscreteValuationRing (primeLocalRing X p))
    (D : Divisor X) : X.Modules where
  val := presheaf X hDVR D
  isSheaf := isSheaf X hDVR D

/-- [source] CLS2011 [locator] rational-function interpretation of equation (4.0.6).
[relation] the actual inclusion into the sheaf of rational functions.
[status] construction [scope] the empty open has its unique zero section. -/
def inclusion (hDVR : ∀ p : PrimeDivisor X, IsDiscreteValuationRing (primeLocalRing X p))
    (D : Divisor X) : sheaf X hDVR D ⟶ rationalSectionsSheaf X where
  val := {
    app U := ModuleCat.ofHom {
      toFun f := ⟨f.val,f.property.1⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    naturality _ := by ext f x; rfl }

/-- [source] CLS2011 [locator] Definition 4.0.26(b).
[relation] the actual quasicoherent-module predicate.
[status] definition [scope] interpreted on scheme module sheaves; no unrelated local models are supplied. -/
abbrev IsQuasicoherent (F : X.Modules) : Prop := F.IsQuasicoherent

/-- [source] CLS2011 [locator] Definition 4.0.26(c).
[relation] coherent means finite type and quasicoherent on the locally Noetherian scheme.
[status] definition [scope] reuses the explicit coherence predicate already used by later chapters. -/
abbrev IsCoherent (F : X.Modules) : Prop := CoherentSheaves.IsCoherent X F

/-- [source] CLS2011 [locator] Proposition 4.0.27.
[relation] the constructed Weil-divisor sheaf is coherent on a normal variety.
[status] statement; unproved [scope] existence of the codimension-one DVR witnesses is the separate Proposition 4.0.7 target. -/
def coherenceStatement
    (hDVR : ∀ p : PrimeDivisor X, IsDiscreteValuationRing (primeLocalRing X p)) (D : Divisor X) : Prop :=
  WeilDivisors.IsNormal X → IsCoherent X (sheaf X hDVR D)

/-- [source] CLS2011 [locator] Proposition 4.0.16 and equation (4.0.6).
[relation] the zero-divisor sheaf is the actual structure module on a normal variety.
[status] statement; unproved [scope] the order criterion is not assumed as part of the sheaf definition. -/
def zeroSheafStatement
    (hDVR : ∀ p : PrimeDivisor X, IsDiscreteValuationRing (primeLocalRing X p)) : Prop :=
  WeilDivisors.IsNormal X → Nonempty (sheaf X hDVR 0 ≅ SheafOfModules.unit X.ringCatSheaf)

/-- [source] CLS2011 [locator] Proposition 4.0.28.
[relation] a reduced effective divisor has only coefficients zero or one.
[status] definition [scope] it is the sum of its distinct prime components. -/
def IsReducedEffective (D : Divisor X) : Prop := ∀ x : X, D.val x = 0 ∨ D.val x = 1

/-- [source] CLS2011 [locator] the vanishing condition in Proposition 4.0.28.
[relation] a regular section vanishes on the actual closed support if its residues there are zero.
[status] definition [scope] includes nonclosed scheme points and hence in particular the classical closed points. -/
def VanishesOn (D : Divisor X) (U : X.Opens) (r : Γ(X,U)) : Prop :=
  ∀ x : U, x.val ∈ WeilDivisors.support X D →
    IsLocalRing.residue (X.presheaf.stalk x.val) (X.presheaf.germ U x.val x.property r) = 0

/-- [source] CLS2011 [locator] Proposition 4.0.28.
[relation] sections of O(-D) are exactly the regular functions vanishing on the reduced divisor support.
[status] statement; unproved [scope] equality is in the actual rational-value function space, including the empty open. -/
def idealSheafStatement
    (hDVR : ∀ p : PrimeDivisor X, IsDiscreteValuationRing (primeLocalRing X p)) (D : Divisor X) : Prop :=
  WeilDivisors.IsNormal X → IsReducedEffective X D →
    ∀ (U : X.Opens) (f : RationalValueFunctions X U),
      f ∈ sections X hDVR (-D) U ↔
        ∃ r : Γ(X,U), sectionGermFunction X U r = f ∧ VanishesOn X D U r

/-- [source] CLS2011 [locator] Proposition 4.0.29.
[relation] multiplication by the same rational function identifying D-E with div(f) gives an isomorphism O(D) to O(E).
[status] statement; unproved [scope] compatibility is required on every open section, not merely existence of an unrelated isomorphism. -/
def linearEquivalenceStatement
    (hDVR : ∀ p : PrimeDivisor X, IsDiscreteValuationRing (primeLocalRing X p))
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (D E : Divisor X) (f : X.functionFieldˣ) : Prop :=
  D-E = WeilDivisors.principal X hLF f →
    ∃ e : sheaf X hDVR D ≅ sheaf X hDVR E,
      ∀ (U : X.Opens) (s : sections X hDVR D U) (x : U),
        (e.hom.val.app (op U) s).val x = (f : X.functionField) * s.val x

/-- [source] CLS2011 [locator] Theorem 4.0.22(b).
[relation] smooth complex varieties have locally principal Weil divisors.
[status] statement; unproved [scope] smoothness is for the actual structure morphism to Spec C. -/
def smoothCartierStatement (Y : Scheme.{0}) [IsIntegral Y] [IsLocallyNoetherian Y]
    (s : Y ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  Smooth s → ∀ D : Divisor Y, WeilDivisors.IsCartier Y D

end Toric.FullBook.DivisorialSheaves
