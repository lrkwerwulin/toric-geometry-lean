module

public import Toric.FullBook.ConeLinealityQuotient
public import Toric.ConeMorphismStatements
public import Mathlib.Basic.Complex.Basic

/-! # Integral characters of the cone modulo lineality -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric AlgebraicGeometry CategoryTheory

namespace Toric.FullBook.ConeQuotientCharacters

open ConeLinealityQuotient ConeMorphismStatements

variable {n : ℕ} (C : Cone n)

/-- [source] CLS2011 [locator] M_P inside M after Theorem 7.1.13.
[relation] the integral dot pairing as an actual additive functional.
[status] construction [scope] the second argument is the character, the first is the cocharacter. -/
def pairingHom (m : Lattice n) : Lattice n →+ ℤ where
  toFun u := pairing u m
  map_zero' := by simp [pairing]
  map_add' u v := by simp [pairing, add_mul, Finset.sum_add_distrib]

/-- [source] CLS2011 [locator] the dual inclusion M_P inside M.
[relation] all integral characters annihilating the full integral lineality subgroup.
[status] construction [scope] the ambient character lattice remains the original coordinate lattice. -/
def annihilator : AddSubgroup (Lattice n) where
  carrier := {m | ∀ u ∈ linealityLattice C, pairing u m = 0}
  zero_mem' := by intro u hu; simp [pairing]
  add_mem' := by
    intro a b ha hb u hu
    calc
      pairing u (a + b) = pairing u a + pairing u b := by
        simp [pairing, mul_add, Finset.sum_add_distrib]
      _ = 0 := by rw [ha u hu, hb u hu]; simp
  neg_mem' := by
    intro a ha u hu
    simpa [pairing, Finset.sum_neg_distrib] using congrArg Neg.neg (ha u hu)

/-- [source] CLS2011 [locator] characters of N_P=N/(W intersect N).
[relation] an annihilating character descends by the actual quotient universal property.
[status] construction [scope] its value on every quotient class is fixed by the original integer pairing. -/
def descended (m : annihilator C) : LatticeQuotient C →+ ℤ :=
  QuotientAddGroup.lift (linealityLattice C) (pairingHom m.val) m.property

/-- [source] CLS2011 [locator] pairing on M_P times N_P.
[relation] evaluate a descended character on the class of an original vector.
[status] proved [scope] exact quotient pairing formula. -/
@[simp] theorem descended_projection (m : annihilator C) (u : Lattice n) :
    descended C m (latticeProjection C u) = pairing u m.val := rfl

/-- [source] CLS2011 [locator] M_P=Hom(N_P,Z).
[relation] the actual additive map from annihilating coordinate characters to quotient characters.
[status] construction [scope] no choice of a basis for N_P is used. -/
def characterMap : annihilator C →+ (LatticeQuotient C →+ ℤ) where
  toFun := descended C
  map_zero' := by
    apply AddMonoidHom.ext
    intro q
    induction q using Quotient.inductionOn with
    | h u => simp [descended, pairingHom, pairing]
  map_add' a b := by
    apply AddMonoidHom.ext
    intro q
    induction q using Quotient.inductionOn with
    | h u => simp [descended, pairingHom, pairing, mul_add, Finset.sum_add_distrib]

/-- [source] CLS2011 [locator] the dual lattice identification after Theorem 7.1.13.
[relation] every quotient character comes uniquely from an annihilating original lattice character.
[status] statement; unproved [scope] concerns this specified additive map, not an arbitrary isomorphism. -/
def dualityStatement : Prop := Function.Bijective (characterMap C)

/-- [source] CLS2011 [locator] integral dual of sigma_P or sigma_Sigma.
[relation] quotient characters nonnegative on every integral vector of the original cone.
[status] construction [scope] for a rational polyhedral cone this is the integral dual of the quotient cone; the comparison is stated separately. -/
def nonnegativeCharacters : AddSubmonoid (LatticeQuotient C →+ ℤ) where
  carrier := {m | ∀ u : Lattice n, realize u ∈ C → 0 ≤ m (latticeProjection C u)}
  zero_mem' := by intro u hu; exact le_rfl
  add_mem' := by
    intro a b ha hb u hu
    exact add_nonneg (ha u hu) (hb u hu)

/-- [source] CLS2011 [locator] a dual-cone character kills lineality before (7.2.1).
[relation] nonnegativity on C and its negative lineality forces zero on the entire real lineality span.
[status] proved [scope] works for every actual convex cone, even without rationality. -/
theorem dual_annihilates (m : dualSemigroup C) : m.val ∈ annihilator C := by
  have hw : ∀ x ∈ lineality C, realPairing x (realize m.val) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      have h₁ := m.property hy.1
      have h₂ := m.property hy.2
      change 0 ≤ realPairing y (realize m.val) at h₁
      change 0 ≤ realPairing (-y) (realize m.val) at h₂
      simp only [map_neg, LinearMap.neg_apply] at h₂
      linarith
    | zero => simp
    | add x y hx hy hx' hy' => simp [map_add, LinearMap.add_apply, hx', hy']
    | smul a x hx hx' => simp [map_smul, LinearMap.smul_apply, hx']
  intro u hu
  have hzero := hw (realize u) ((mem_linealityLattice C u).mp hu)
  have hz : (pairing u m.val : ℝ) = 0 := by
    simpa [pairing, realPairing, realize] using hzero
  exact_mod_cast hz

/-- [source] CLS2011 [locator] inclusion of dual-cone characters into M_P.
[relation] the original dual-semigroup exponent with its proved annihilation condition.
[status] construction [scope] no new exponent vector is chosen. -/
def dualToAnnihilator : dualSemigroup C →+ annihilator C where
  toFun m := ⟨m.val, dual_annihilates C m⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- [source] CLS2011 [locator] sigma_P dual identified with the original dual-cone semigroup.
[relation] descend each nonnegative original character to the quotient lattice.
[status] construction [scope] its nonnegative values are proved from dual-cone membership. -/
def nonnegativeMap : dualSemigroup C →+ nonnegativeCharacters C where
  toFun m := ⟨characterMap C (dualToAnnihilator C m), by
    intro u hu
    change 0 ≤ pairing u m.val
    have h := m.property hu
    change 0 ≤ realPairing (realize u) (realize m.val) at h
    have h' : (0 : ℝ) ≤ (pairing u m.val : ℝ) := by
      simpa [pairing, realPairing, realize] using h
    exact_mod_cast h'⟩
  map_zero' := by apply Subtype.ext; exact map_zero ((characterMap C).comp (dualToAnnihilator C))
  map_add' a b := by apply Subtype.ext; exact map_add ((characterMap C).comp (dualToAnnihilator C)) a b

/-- [source] CLS2011 [locator] equality of the two dual semigroups after Theorem 7.1.13.
[relation] the specified descent map is a bijection for a rational polyhedral cone.
[status] statement; unproved [scope] rationality is essential to test positivity on integral cone points. -/
def nonnegativeComparisonStatement : Prop := RationalPolyhedral C → Function.Bijective (nonnegativeMap C)

/-- [source] CLS2011 [locator] U_P and U_Sigma, affine toric variety of the quotient cone.
[relation] the actual complex algebra of nonnegative quotient-lattice characters.
[status] construction [scope] its identification with the original dual-cone algebra is a separate target. -/
abbrev QuotientAlgebra := AddMonoidAlgebra ℂ (nonnegativeCharacters C)

/-- [source] CLS2011 [locator] U_P and U_Sigma.
[relation] spectrum of the actual quotient-character algebra.
[status] construction [scope] no arbitrary coordinate-space realization of N_P is required. -/
def affineBase : Scheme := Spec (CommRingCat.of (QuotientAlgebra C))

/-- [source] CLS2011 [locator] the character comparison after Theorem 7.1.13.
[relation] actual algebra map induced by descent of nonnegative characters.
[status] construction [scope] the direction is fixed before passing contravariantly to spectra. -/
def algebraMap : AddMonoidAlgebra ℂ (dualSemigroup C) →ₐ[ℂ] QuotientAlgebra C :=
  algebraMapOf (nonnegativeMap C)

/-- [source] CLS2011 [locator] identification of the affine quotient-cone models.
[relation] the actual spectrum map induced by the specified character descent.
[status] construction [scope] its isomorphism property is a theorem target. -/
def spectrumMap : affineBase C ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ (dualSemigroup C))) :=
  Spec.map (CommRingCat.ofHom (algebraMap C).toRingHom)

/-- [source] CLS2011 [locator] U_P and U_Sigma represented by their quotient cones.
[relation] the fixed character-descent map induces an affine scheme isomorphism.
[status] statement; unproved [scope] retains rationality and does not redefine the two spectra to be equal. -/
def spectrumComparisonStatement : Prop := RationalPolyhedral C → IsIso (spectrumMap C)

end Toric.FullBook.ConeQuotientCharacters
