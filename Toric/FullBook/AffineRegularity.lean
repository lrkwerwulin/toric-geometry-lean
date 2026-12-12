module

public import Toric.FullBook.AffineStructureSheaf
public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.Topology.Bases

/-!
# CLS §3.0: the classical affine structure sheaf and its germs

This module keeps the classical point space. A scheme has additional generic
points, so an isomorphism of the two underlying spaces is never assumed.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace Toric.FullBook.AffineRegularity

open Toric.CLS.Chapter01 AffineStructureSheaf
variable {n : ℕ}

/-- [source] CLS2011 [locator] §3.0, p.93, polynomial principal opens.
[relation] actual nonvanishing set of a polynomial on the classical affine point space.
[status] definition [scope] the ring-class comparison is proved below. -/
def polynomialOpen (V : Set (Fin n → ℂ)) (g : MvPolynomial (Fin n) ℂ) : Set (space V) :=
  {p | MvPolynomial.aeval p.val g ≠ 0}

/-- [source] CLS2011 [locator] §3.0, p.93, the polynomial-to-coordinate-ring quotient.
[relation] evaluation after taking the coordinate class is polynomial evaluation.
[status] proved construction [scope] no affine-closedness is needed. -/
theorem evaluate_class (V : Set (Fin n → ℂ)) (p : space V) (g : MvPolynomial (Fin n) ℂ) :
    evaluate V p (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ V) g) =
      MvPolynomial.aeval p.val g := rfl

/-- [source] CLS2011 [locator] §3.0, p.93, principal opens are a basis.
[relation] actual topological basis, with finite intersections represented by polynomial products.
[status] proved construction [scope] includes the unit polynomial and empty affine variety. -/
theorem polynomialOpen_basis (V : Set (Fin n → ℂ)) :
    IsTopologicalBasis {U : Set (space V) | ∃ g, U = polynomialOpen V g} := by
  apply isTopologicalBasis_of_subbasis_of_finiteInter (by rfl)
  constructor
  · refine ⟨1,?_⟩
    ext p
    simp [polynomialOpen]
  · rintro U ⟨f,rfl⟩ W ⟨g,rfl⟩
    refine ⟨f*g,?_⟩
    ext p
    simp [polynomialOpen,map_mul,mul_ne_zero_iff]

/-- [source] CLS2011 [locator] §3.0, p.93.
[relation] a coordinate-ring principal open is genuinely Zariski open.
[status] proved construction [scope] the quotient representative is eliminated, not retained as arbitrary data. -/
theorem principalOpen_isOpen (V : Set (Fin n → ℂ)) (b : CoordinateRing V) :
    @IsOpen (space V) (space V).str (principalOpen V b) := by
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective b
  change IsOpen (polynomialOpen V g)
  exact (polynomialOpen_basis V).isOpen ⟨g,rfl⟩

/-- [source] CLS2011 [locator] Proposition 3.0.2(b), p.94.
[relation] canonical open-set object of the coordinate principal open.
[status] construction [scope] its topology proof is now supplied. -/
def principal (V : Set (Fin n → ℂ)) (b : CoordinateRing V) : Opens (space V) :=
  ⟨principalOpen V b,principalOpen_isOpen V b⟩

/-- [source] CLS2011 [locator] Definition 3.0.1, pp.93--94.
[relation] the constructed local-quotient sheaf uses exactly the book's principal-neighborhood condition.
[status] proved [scope] proved from the polynomial principal-open basis; no affine normality is required. -/
theorem sourceRegular_iff (V : Set (Fin n → ℂ)) (U : Opens (space V)) (f : U → ℂ) :
    (regularPredicate V).pred f ↔ SourceRegular V f := by
  constructor
  · intro h x
    obtain ⟨W,hxW,i,a,b,hb,hf⟩ := h x
    obtain ⟨B,⟨g,rfl⟩,hxB,hBW⟩ := (polynomialOpen_basis V).exists_subset_of_mem_open hxW W.isOpen
    let c : CoordinateRing V := Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ V) g
    have hc (p : space V) : evaluate V p c = MvPolynomial.aeval p.val g := rfl
    have hcx : evaluate V x.val c ≠ 0 := hxB
    refine ⟨a*c,b*c,1,?_,?_,?_⟩
    · simpa using mul_ne_zero (hb ⟨x.val,hxW⟩) hcx
    · intro p hp
      have hcp : evaluate V p c ≠ 0 := (mul_ne_zero_iff.mp (by simpa using hp)).2
      exact i.le (hBW hcp)
    · intro y hy
      have hcy : evaluate V y.val c ≠ 0 := (mul_ne_zero_iff.mp (by simpa using hy)).2
      let yw : W := ⟨y.val,hBW hcy⟩
      have hfy : f y = evaluate V y.val a / evaluate V y.val b := hf yw
      rw [hfy]
      simp only [map_mul,pow_one]
      field_simp [hb yw,hcy]
  · intro h x
    obtain ⟨a,b,k,hbx,hsub,hf⟩ := h x
    let i : principal V b ⟶ U := homOfLE (show principal V b ≤ U from hsub)
    refine ⟨principal V b,hbx,i,a,b^k,?_,?_⟩
    · intro y
      simpa using pow_ne_zero k y.property
    · intro y
      simpa using hf (i y) y.property

/-- [source] CLS2011 [locator] Definition 3.0.1, pp.93--94.
[relation] discharge the previously stated model-comparison proposition.
[status] proved [scope] in fact the basis argument works for every affine subset. -/
theorem sourceRegularComparison (V : Set (Fin n → ℂ)) : sourceRegularComparisonStatement V :=
  fun _ U f => sourceRegular_iff V U f

/-- [source] CLS2011 [locator] structure sheaf, p.95; Stacks, ringed spaces.
[relation] actual Mathlib ringed space of classical points and the constructed sheaf of regular functions.
[status] construction [scope] it is not identified with the full scheme spectrum. -/
def ringedSpace (V : Set (Fin n → ℂ)) : AlgebraicGeometry.RingedSpace where
  carrier := space V
  presheaf := presheaf V
  IsSheaf := presheaf_isSheaf V

/-- [source] CLS2011 [locator] Definition 3.0.9, pp.99--100.
[relation] actual filtered-colimit ring of germs of the constructed regular-function sheaf.
[status] construction [scope] all Zariski neighborhoods of the specified classical point are used. -/
abbrev stalk (V : Set (Fin n → ℂ)) (p : space V) := (presheaf V).stalk p

/-- [source] CLS2011 [locator] Definition 3.0.9, p.99.
[relation] canonical germ homomorphism from regular functions on a neighborhood.
[status] construction [scope] the neighborhood membership proof is explicit. -/
def germ (V : Set (Fin n → ℂ)) (U : Opens (space V)) (p : space V) (hp : p ∈ U) :
    sections V U →+* stalk V p := ((presheaf V).germ U p hp).hom

/-- [source] CLS2011 [locator] Definition 3.0.9, p.100, evaluation at the center of a germ.
[relation] pointwise evaluation is an actual ring homomorphism on each section ring.
[status] construction [scope] the point belongs to the domain of the section. -/
def sectionValue (V : Set (Fin n → ℂ)) (U : Opens (space V)) (p : space V) (hp : p ∈ U) :
    sections V U →+* ℂ where
  toFun f := f.val ⟨p,hp⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- [source] CLS2011 [locator] Definition 3.0.9, p.100.
[relation] the compatible values on neighborhoods form a cocone over the actual stalk diagram.
[status] construction [scope] restriction compatibility is proved by evaluation. -/
def valueCocone (V : Set (Fin n → ℂ)) (p : space V) :
    Cocone ((OpenNhds.inclusion p).op ⋙ presheaf V) where
  pt := CommRingCat.of ℂ
  ι.app U := CommRingCat.ofHom (sectionValue V U.unop.val p U.unop.property)
  ι.naturality {U W} i := by ext f; rfl

/-- [source] CLS2011 [locator] Definition 3.0.9, p.100, well-defined value of a germ.
[relation] actual ring map induced by the colimit universal property.
[status] construction [scope] no representative or germ equality is chosen arbitrarily. -/
def stalkValue (V : Set (Fin n → ℂ)) (p : space V) : stalk V p →+* ℂ :=
  (colimit.desc _ (valueCocone V p)).hom

/-- [source] CLS2011 [locator] Definition 3.0.9, p.100.
[relation] a germ evaluates to the value of its representing function.
[status] proved construction [scope] compatibility with the specified germ map. -/
theorem stalkValue_germ (V : Set (Fin n → ℂ)) (U : Opens (space V)) (p : space V)
    (hp : p ∈ U) (f : sections V U) :
    stalkValue V p (germ V U p hp f) = f.val ⟨p,hp⟩ := by
  exact congrArg (fun q : CommRingCat.of (sections V U) ⟶ CommRingCat.of ℂ => q f)
    (colimit.ι_desc (valueCocone V p) (op (⟨U,hp⟩ : OpenNhds p)))

/-- [source] CLS2011 [locator] Definition 3.0.9, p.100, maximal ideal.
[relation] actual kernel of evaluation on the germ ring.
[status] definition [scope] equality with the unique maximal ideal is a separate theorem target. -/
def vanishingGerms (V : Set (Fin n → ℂ)) (p : space V) : Ideal (stalk V p) :=
  RingHom.ker (stalkValue V p)

/-- [source] CLS2011 [locator] Definition 3.0.9, p.100.
[relation] the germ ring is local with maximal ideal exactly the functions vanishing at its center.
[status] statement; unproved [scope] the local-ring structure is an existential conclusion. -/
def stalkLocalStatement (V : Set (Fin n → ℂ)) (p : space V) : Prop :=
  ∃ h : IsLocalRing (stalk V p),
    letI := h
    IsLocalRing.maximalIdeal (stalk V p) = vanishingGerms V p

/-- [source] CLS2011 [locator] Definition 3.0.9 and preceding local-ring comparison, pp.99--100.
[relation] the actual germ ring is the localization at the evaluation prime, compatibly with coordinate functions.
[status] statement; unproved [scope] this compares two independently constructed rings at the same classical point. -/
def stalkLocalizationStatement (V : Set (Fin n → ℂ)) (p : space V) : Prop :=
  IsAffineVariety V → ∃ e : stalk V p ≃+* localRingAt V p,
    ∀ a : CoordinateRing V,
      e (germ V ⊤ p (by trivial) (coordinateSection V ⊤ a)) =
        algebraMap (CoordinateRing V) (localRingAt V p) a

/-- [source] CLS2011 [locator] Proposition 3.0.11, p.100.
[relation] the affine global and point-local definitions of normality agree.
[status] statement; unproved [scope] irreducibility is explicit as in the source. -/
def affineNormalLocalStatement (V : Set (Fin n → ℂ)) : Prop :=
  IsIrreducibleAffineVariety V →
    (IsNormalAffineVariety V ↔ ∀ p : space V, IsIntegrallyClosed (stalk V p))

end Toric.FullBook.AffineRegularity
