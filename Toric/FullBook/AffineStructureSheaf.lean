module

public import Toric.CLS.Chapter01.Background
public import Mathlib.Topology.Sheaves.LocalPredicate
public import Mathlib.Topology.Sheaves.CommRingCat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# CLS §3.0: regular functions on an affine variety

The underlying space consists of actual complex points with the polynomial
Zariski topology. Sections are actual functions, locally quotients of actual
coordinate-ring elements. The sheaf condition and pointwise algebra laws are
constructed. The comparison with the book's principal-neighborhood formula
and with scheme stalks are separate proposition targets.

The source allows reducible and nonseparated abstract varieties; no separated
or integral scheme convention is imposed on these affine section objects.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Opposite TopologicalSpace

namespace Toric.FullBook.AffineStructureSheaf

open Toric.CLS.Chapter01

variable {n : ℕ}

/-- [source] CLS2011 [locator] §3.0, pp.93--94.
[relation] actual classical point space with its polynomial Zariski topology.
[status] construction [scope] no irreducibility hypothesis. -/
def space (V : Set (Fin n → ℂ)) : TopCat :=
  @TopCat.of V (zariskiTopologyOn V)

/-- [source] CLS2011 [locator] Definition 3.0.1, p.93.
[relation] evaluation of a coordinate-ring element at an actual complex point.
[status] construction [scope] quotient evaluation is inherited from Chapter 1. -/
abbrev evaluate (V : Set (Fin n → ℂ)) (p : space V) := coordinateEvaluation V p

/-- [source] CLS2011 [locator] Definition 3.0.1, pp.93--94.
[relation] one quotient of coordinate functions on an open set with nonvanishing denominator.
[status] definition [scope] this is a local expression, not a claim that every section is one global fraction. -/
def IsFraction (V : Set (Fin n → ℂ)) {U : Opens (space V)} (f : U → ℂ) : Prop :=
  ∃ a b : CoordinateRing V, (∀ x : U, evaluate V x.val b ≠ 0) ∧
    ∀ x : U, f x = evaluate V x.val a / evaluate V x.val b

/-- [source] CLS2011 [locator] Definition 3.0.1 and restriction maps, pp.93--95.
[relation] restriction of a displayed quotient keeps the same numerator and denominator.
[status] proved construction [scope] arbitrary open inclusions. -/
def fractionPredicate (V : Set (Fin n → ℂ)) :
    TopCat.PrelocalPredicate (fun _ : space V => ℂ) where
  pred := IsFraction V
  res i f h := by
    obtain ⟨a,b,hb,hf⟩ := h
    exact ⟨a,b,fun x => hb (i x),fun x => hf (i x)⟩

/-- [source] CLS2011 [locator] Definition 3.0.1, pp.93--94.
[relation] actual local quotient condition formed from the explicit fraction predicate.
[status] construction [scope] the neighborhood is Zariski open. The exact principal-neighborhood form is stated below as a comparison target. -/
def regularPredicate (V : Set (Fin n → ℂ)) :
    TopCat.LocalPredicate (fun _ : space V => ℂ) :=
  (fractionPredicate V).sheafify

/-- [source] CLS2011 [locator] Definition 3.0.1, p.94.
[relation] literal source formula, using a principal neighborhood contained in U and a power denominator.
[status] definition [scope] all tests and equalities refer to actual coordinate-ring evaluations. -/
def SourceRegular (V : Set (Fin n → ℂ)) {U : Opens (space V)} (f : U → ℂ) : Prop :=
  ∀ x : U, ∃ a b : CoordinateRing V, ∃ k : ℕ,
    evaluate V x.val b ≠ 0 ∧
    (∀ p : space V, evaluate V p b ≠ 0 → p ∈ U) ∧
    ∀ y : U, evaluate V y.val b ≠ 0 →
      f y = evaluate V y.val a / evaluate V y.val b ^ k

/-- [source] CLS2011 [locator] Definition 3.0.1; principal opens form a basis, p.93.
[relation] equality of the explicit local-quotient model and the literal principal-neighborhood model.
[status] statement; unproved [scope] affine algebraic sets, including reducible and empty ones. -/
def sourceRegularComparisonStatement (V : Set (Fin n → ℂ)) : Prop :=
  IsAffineVariety V → ∀ (U : Opens (space V)) (f : U → ℂ),
    (regularPredicate V).pred f ↔ SourceRegular V f

/-- [source] CLS2011 [locator] structure sheaf of C-algebras, p.95.
[relation] every constant is an actual quotient with denominator one.
[status] proved construction [scope] any open set, including the empty set. -/
theorem constant_fraction (V : Set (Fin n → ℂ)) (U : Opens (space V)) (c : ℂ) :
    IsFraction V (fun _ : U => c) := by
  refine ⟨algebraMap ℂ (CoordinateRing V) c,1,?_,?_⟩ <;> simp

/-- [source] CLS2011 [locator] structure sheaf of C-algebras, p.95.
[relation] the sum uses the actual common denominator bd.
[status] proved construction [scope] denominators are required nonzero on the whole local domain. -/
theorem add_fraction (V : Set (Fin n → ℂ)) {U : Opens (space V)}
    {f g : U → ℂ} (hf : IsFraction V f) (hg : IsFraction V g) :
    IsFraction V (f + g) := by
  obtain ⟨a,b,hb,hf⟩ := hf
  obtain ⟨c,d,hd,hg⟩ := hg
  refine ⟨a*d+c*b,b*d,?_,?_⟩
  · intro x
    simpa using mul_ne_zero (hb x) (hd x)
  · intro x
    simp only [Pi.add_apply,hf,hg,map_add,map_mul]
    field_simp [hb x,hd x] <;> ring

/-- [source] CLS2011 [locator] structure sheaf of C-algebras, p.95.
[relation] multiplication uses the actual product numerator and denominator.
[status] proved construction [scope] valid without an integral-domain hypothesis on the coordinate ring. -/
theorem mul_fraction (V : Set (Fin n → ℂ)) {U : Opens (space V)}
    {f g : U → ℂ} (hf : IsFraction V f) (hg : IsFraction V g) :
    IsFraction V (f * g) := by
  obtain ⟨a,b,hb,hf⟩ := hf
  obtain ⟨c,d,hd,hg⟩ := hg
  refine ⟨a*c,b*d,?_,?_⟩
  · intro x
    simpa using mul_ne_zero (hb x) (hd x)
  · intro x
    simpa only [Pi.mul_apply,hf,hg,map_mul] using
      (div_mul_div_comm (evaluate V x.val a) (evaluate V x.val b)
        (evaluate V x.val c) (evaluate V x.val d))

/-- [source] CLS2011 [locator] O_V(U), pp.94--95.
[relation] actual subalgebra of functions satisfying the local quotient condition.
[status] construction [scope] closure laws follow from quotient algebra, not supplied certificates. -/
def sections (V : Set (Fin n → ℂ)) (U : Opens (space V)) : Subalgebra ℂ (U → ℂ) where
  carrier := {f | (regularPredicate V).pred f}
  algebraMap_mem' c := TopCat.PrelocalPredicate.sheafifyOf (constant_fraction V U c)
  zero_mem' := TopCat.PrelocalPredicate.sheafifyOf (constant_fraction V U 0)
  one_mem' := TopCat.PrelocalPredicate.sheafifyOf (constant_fraction V U 1)
  add_mem' hf hg := (fractionPredicate V).sheafify_inductionOn₂' (fractionPredicate V)
    (fractionPredicate V) (fun a b => a+b)
    (fun ha hb => add_fraction V
      ((fractionPredicate V).res (Opens.infLELeft _ _) _ ha)
      ((fractionPredicate V).res (Opens.infLERight _ _) _ hb)) hf hg
  mul_mem' hf hg := (fractionPredicate V).sheafify_inductionOn₂' (fractionPredicate V)
    (fractionPredicate V) (fun a b => a*b)
    (fun ha hb => mul_fraction V
      ((fractionPredicate V).res (Opens.infLELeft _ _) _ ha)
      ((fractionPredicate V).res (Opens.infLERight _ _) _ hb)) hf hg

/-- [source] CLS2011 [locator] restriction homomorphisms, p.95.
[relation] the actual restriction of functions is a complex-algebra homomorphism.
[status] construction [scope] the direction is contravariant in open inclusions. -/
def restrict (V : Set (Fin n → ℂ)) {U W : Opens (space V)} (i : U ⟶ W) :
    sections V W →ₐ[ℂ] sections V U where
  toFun f := ⟨fun x => f.val (i x),(regularPredicate V).res i f.val f.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- [source] CLS2011 [locator] structure sheaf, p.95.
[relation] actual presheaf of commutative rings with the displayed restriction maps.
[status] construction [scope] algebra structure is retained on each section ring. -/
def presheaf (V : Set (Fin n → ℂ)) : (space V).Presheaf CommRingCat where
  obj U := CommRingCat.of (sections V U.unop)
  map i := CommRingCat.ofHom (restrict V i.unop).toRingHom
  map_id U := by ext f x; rfl
  map_comp i j := by ext f x; rfl

/-- [source] CLS2011 [locator] the two sheaf axioms, p.95; Stacks, sheaves on spaces.
[relation] the actual ring presheaf satisfies the sheaf condition via the proven local-predicate construction.
[status] proved construction [scope] no gluing axiom is postulated. -/
theorem presheaf_isSheaf (V : Set (Fin n → ℂ)) : (presheaf V).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat) _).mpr
  change (TopCat.subpresheafToTypes (regularPredicate V).toPrelocalPredicate).IsSheaf
  exact TopCat.subpresheafToTypes.isSheaf (regularPredicate V)

/-- [source] CLS2011 [locator] structure sheaf O_V, p.95.
[relation] actual sheaf of commutative rings on the classical Zariski point space.
[status] construction [scope] comparison with the exact principal-neighborhood definition is tracked separately. -/
def sheaf (V : Set (Fin n → ℂ)) : (space V).Sheaf CommRingCat :=
  ⟨presheaf V,presheaf_isSheaf V⟩

/-- [source] CLS2011 [locator] Proposition 3.0.2(a), p.94.
[relation] polynomial coordinate evaluation is itself a regular section.
[status] proved construction [scope] the construction does not yet claim surjectivity. -/
def coordinateSection (V : Set (Fin n → ℂ)) (U : Opens (space V)) :
    CoordinateRing V →ₐ[ℂ] sections V U where
  toFun a := ⟨fun x => evaluate V x.val a,
    TopCat.PrelocalPredicate.sheafifyOf (P := fractionPredicate V)
      (show IsFraction V (fun x : U => evaluate V x.val a) from
        ⟨a,1,by simp,by simp⟩)⟩
  map_zero' := by ext x; simp
  map_one' := by ext x; simp
  map_add' _ _ := by ext x; simp
  map_mul' _ _ := by ext x; simp
  commutes' _ := by ext x; simp

/-- [source] CLS2011 [locator] Proposition 3.0.2(a), p.94.
[relation] the canonical evaluation homomorphism is bijective, rather than some unrelated ring isomorphism.
[status] statement; unproved [scope] no irreducibility condition is imposed. -/
def globalSectionsStatement (V : Set (Fin n → ℂ)) : Prop :=
  IsAffineVariety V → Function.Bijective (coordinateSection V ⊤)

/-- [source] CLS2011 [locator] principal open subsets V_b, pp.93--94.
[relation] the actual coordinate nonvanishing locus is Zariski open.
[status] statement; unproved [scope] quotient-ring evaluations are independent of polynomial representatives. -/
def principalOpenIsOpenStatement (V : Set (Fin n → ℂ)) (b : CoordinateRing V) : Prop :=
  @IsOpen (space V) (space V).str (principalOpen V b)

/-- [source] CLS2011 [locator] Proposition 3.0.2(b), p.94.
[relation] actual sections on an actual principal open are the indicated localization, compatibly with evaluation.
[status] statement; unproved [scope] openness is an explicit witness until its separate target is proved; it is not used to assume the localization conclusion. -/
def principalSectionsStatement (V : Set (Fin n → ℂ)) (b : CoordinateRing V)
    (hb : @IsOpen (space V) (space V).str (principalOpen V b)) : Prop :=
  IsAffineVariety V →
    ∃ e : Localization.Away b ≃ₐ[ℂ] sections V ⟨principalOpen V b,hb⟩,
      e.toAlgHom.comp (IsScalarTower.toAlgHom ℂ (CoordinateRing V) (Localization.Away b)) =
        coordinateSection V ⟨principalOpen V b,hb⟩

/-- [source] CLS2011 [locator] Definition 3.0.3, p.95.
[relation] literal preservation of all global regular functions under composition.
[status] definition [scope] source and target are specified open sets of affine varieties. -/
def IsMorphism {m : ℕ} (V : Set (Fin n → ℂ)) (W : Set (Fin m → ℂ))
    (U : Opens (space V)) (T : Opens (space W)) (f : U → T) : Prop :=
  ∀ g : sections W T, (regularPredicate V).pred (fun x => g.val (f x))

/-- [source] CLS2011 [locator] Definition 3.0.3, p.95, pullback.
[relation] the actual composition map on section algebras.
[status] construction [scope] its algebra laws are pointwise, with regularity supplied by the stated morphism condition. -/
def pullback {m : ℕ} (V : Set (Fin n → ℂ)) (W : Set (Fin m → ℂ))
    (U : Opens (space V)) (T : Opens (space W)) (f : U → T)
    (hf : IsMorphism V W U T f) : sections W T →ₐ[ℂ] sections V U where
  toFun g := ⟨fun x => g.val (f x),hf g⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- [source] CLS2011 [locator] Example 3.0.4, pp.95--96.
[relation] between affine varieties the section-pullback definition agrees with polynomial coordinate maps.
[status] statement; unproved [scope] the function on top opens is identified with the same classical point map. -/
def affineMorphismComparisonStatement {m : ℕ} (V : Set (Fin n → ℂ))
    (W : Set (Fin m → ℂ)) (f : V → W) : Prop :=
  IsAffineVariety V → IsAffineVariety W →
    (IsMorphism V W ⊤ ⊤ (fun x => ⟨f x.val,Set.mem_univ _⟩) ↔ PolynomialMapOn V W f)

end Toric.FullBook.AffineStructureSheaf
