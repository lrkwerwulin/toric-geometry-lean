module

public import Toric.FullBook.QuarticLattices

/-! # The mod-four presentation of the quartic lattice quotient -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric Toric.FullBook.QuarticLattices

namespace Toric.FullBook.QuarticResidues

/-- [source] CLS2011 [locator] the analogue of (5.4.9) requested in Exercise 5.4.10.
[relation] the actual sum of four coordinates modulo four.
[status] construction [scope] the target is ZMod 4, not a field. -/
def sumMap : (Fin 4 → ZMod 4) →+ ZMod 4 where
  toFun a := ∑ i, a i
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

/-- [source] CLS2011 [locator] sum-zero numerator in the quartic analogue of (5.4.9).
[relation] the actual kernel of sumMap.
[status] construction [scope] no vector-space assumption on ZMod 4 is used. -/
abbrev ZeroSum := sumMap.ker

/-- [source] CLS2011 [locator] diagonal Z/4Z in the quartic residue presentation.
[relation] the actual constant-coordinate homomorphism into the sum-zero group.
[status] construction [scope] four copies of a sum to zero modulo four. -/
def diagonal : ZMod 4 →+ ZeroSum where
  toFun a := ⟨fun _ => a, by
    change (∑ _ : Fin 4, a) = 0
    fin_cases a <;> decide⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- [source] CLS2011 [locator] quotient on the right of the quartic analogue of (5.4.9).
[relation] the actual additive quotient by the diagonal image.
[status] construction [scope] the image is a subgroup, without a field-linear quotient interpretation. -/
abbrev Quotient := ZeroSum ⧸ diagonal.range

/-- [source] CLS2011 [locator] pairing coordinates in the quartic analogue of (5.4.9).
[relation] the exact integer vector (-sum m_i,m_0,m_1,m_2).
[status] construction [scope] the separate additive map makes reduction modulo four explicit. -/
def pairingMap : Lattice 3 →+ (Fin 4 → ℤ) where
  toFun m := ![-(∑ i, m i), m 0, m 1, m 2]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' a b := by ext i; fin_cases i <;> simp [Finset.sum_add_distrib, add_comm]

/-- [source] CLS2011 [locator] pairing reduction inducing the quartic residue presentation.
[relation] the explicit coordinates (-sum m_i,m_0,m_1,m_2) modulo four.
[status] construction [scope] this is the reduction of the pairings with the standard projective rays. -/
def reduction : Lattice 3 →+ ZeroSum where
  toFun m := ⟨fun i => (pairingMap m i : ZMod 4), by
    change (∑ i : Fin 4, (pairingMap m i : ZMod 4)) = 0
    simp [pairingMap, Fin.sum_univ_succ]⟩
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp

/-- [source] CLS2011 [locator] the map inducing the quartic analogue of (5.4.9).
[relation] reduction followed by the actual diagonal quotient map.
[status] construction [scope] the kernel is not defined to be the desired vertex sublattice. -/
def quotientMap : Lattice 3 →+ Quotient := (QuotientAddGroup.mk' diagonal.range).comp reduction

/-- [source] CLS2011 [locator] Exercise 5.4.10, residue analogue of (5.4.9).
[relation] the actual vertex-lattice quotient is isomorphic via the specified reduction map.
[status] statement; unproved [scope] fixes the map on every lattice quotient class. -/
def comparisonStatement : Prop :=
  ∃ e : LatticeQuotient ≃+ Quotient,
    ∀ m : Lattice 3, e (QuotientAddGroup.mk' sublattice m) = quotientMap m

end Toric.FullBook.QuarticResidues
