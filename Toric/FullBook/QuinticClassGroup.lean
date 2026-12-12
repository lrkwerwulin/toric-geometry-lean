module

public import Toric.FullBook.QuinticLattices

/-! # The actual coefficient cokernel and dual-lattice sequence for the quintic -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric Toric.FullBook.QuinticLattices

namespace Toric.FullBook.QuinticClassGroup

/-- [source] CLS2011 [locator] N_1=Hom_Z(M_1,Z), Example 5.4.10.
[relation] the actual group of additive maps from the generated sublattice to Z.
[status] construction [scope] additive maps of Z-modules are precisely Z-linear maps. -/
abbrev DualLattice := sublattice →+ ℤ

/-- [source] CLS2011 [locator] N to N_1 in the dual-lattice diagram.
[relation] restriction of the integral pairing to the actual sublattice M_1.
[status] construction [scope] fixes the embedding rather than an abstract subgroup of index 125. -/
def dualRestriction : Lattice 4 →+ DualLattice where
  toFun m := {
    toFun p := pairing p.val m
    map_zero' := by simp [pairing]
    map_add' a b := by simp [pairing, add_mul, Finset.sum_add_distrib] }
  map_zero' := by ext p; simp [pairing]
  map_add' a b := by ext p; simp [pairing, mul_add, Finset.sum_add_distrib]

/-- [source] CLS2011 [locator] the five generators v_i in M_1.
[relation] the literal vertices as elements of their generated subgroup.
[status] construction [scope] subgroup membership follows from generation. -/
def vertexPoint (i : Fin 5) : sublattice :=
  ⟨v i, AddSubgroup.subset_closure (Set.mem_range_self i)⟩

/-- [source] CLS2011 [locator] N_1 to Z^5 in the middle exact row of Example 5.4.10.
[relation] evaluate each dual-lattice functional on the five actual generators.
[status] construction [scope] the map is fixed on every coordinate. -/
def dualCoefficients : DualLattice →+ (Fin 5 → ℤ) where
  toFun f i := f (vertexPoint i)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- [source] CLS2011 [locator] N to Z^5 in (5.1.1), specialized in Example 5.4.10.
[relation] the coefficient map obtained by restricting the pairing and evaluating on v_i.
[status] construction [scope] this is the specified map whose cokernel grades C[y_0,...,y_4]. -/
def coefficients : Lattice 4 →+ (Fin 5 → ℤ) := dualCoefficients.comp dualRestriction

/-- [source] CLS2011 [locator] displayed formula for N to Z^5 in Example 5.4.10.
[relation] each coefficient is exactly the required lattice pairing.
[status] proved [scope] no change of basis is hidden in the map. -/
theorem coefficients_apply (m : Lattice 4) (i : Fin 5) : coefficients m i = pairing (v i) m := rfl

/-- [source] CLS2011 [locator] coefficient class group in Example 5.4.10.
[relation] the actual cokernel of the displayed coefficient map.
[status] construction [scope] the geometric class-group comparison belongs to the Cox presentation. -/
abbrev ClassGroup := (Fin 5 → ℤ) ⧸ coefficients.range

/-- [source] CLS2011 [locator] divisor-coefficient class map in Example 5.4.10.
[relation] the canonical quotient homomorphism into the actual coefficient cokernel.
[status] construction [scope] all five variable degrees use this map. -/
def classMap : (Fin 5 → ℤ) →+ ClassGroup := QuotientAddGroup.mk' coefficients.range

/-- [source] CLS2011 [locator] Z^5 to Z in the middle row of the dual-lattice diagram.
[relation] ordinary total coefficient sum.
[status] construction [scope] this descends because the five v_i sum to zero. -/
def totalSum : (Fin 5 → ℤ) →+ ℤ where
  toFun a := ∑ i, a i
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

/-- [source] CLS2011 [locator] zero composite in the middle exact row of Example 5.4.10.
[relation] evaluation of a functional on the sum of all five vertices is zero.
[status] proved [scope] uses the actual integral relation among the v_i. -/
theorem totalSum_dualCoefficients (f : DualLattice) : totalSum (dualCoefficients f) = 0 := by
  have hv : (∑ i : Fin 5, vertexPoint i) = 0 := by
    apply Subtype.ext
    simpa [vertexPoint] using sum_vertices
  change (∑ i : Fin 5, f (vertexPoint i)) = 0
  rw [← map_sum, hv, map_zero]

/-- [source] CLS2011 [locator] the class-group map to Z in Example 5.4.10.
[relation] the total-sum map on the actual coefficient quotient.
[status] construction [scope] well-definedness is proved from the displayed ray relation. -/
def degree : ClassGroup →+ ℤ :=
  QuotientAddGroup.lift coefficients.range totalSum (by
    rintro x ⟨m, rfl⟩
    exact totalSum_dualCoefficients (dualRestriction m))

/-- [source] CLS2011 [locator] N_1/N in the corrected Example 5.4.10.
[relation] the actual cokernel of the restriction embedding N to Hom_Z(M_1,Z).
[status] construction [scope] uses the author correction N_1/N, not the reversed expression N/N_1. -/
abbrev DualQuotient := DualLattice ⧸ dualRestriction.range

/-- [source] CLS2011 [locator] the first map in 0 to N_1/N to Cl to Z to 0.
[relation] the quotient map induced by evaluation on the actual five vertices.
[status] construction [scope] well-definedness follows from the commuting coefficient diagram. -/
def torsionInclusion : DualQuotient →+ ClassGroup :=
  QuotientAddGroup.lift dualRestriction.range (classMap.comp dualCoefficients) (by
    rintro f ⟨m, rfl⟩
    change classMap (coefficients m) = 0
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨m, rfl⟩)

/-- [source] CLS2011 [locator] exact rows and columns in the diagram of Example 5.4.10.
[relation] the actual restriction and evaluation maps give the stated kernels and surjections.
[status] statement; unproved [scope] exactness is not encoded as a premise of the class-group definition. -/
def exactDiagramStatement : Prop :=
  Function.Injective dualRestriction ∧ Function.Injective coefficients ∧
  Function.Injective dualCoefficients ∧ dualCoefficients.range = totalSum.ker ∧
  Function.Surjective totalSum ∧ Function.Injective torsionInclusion ∧
  torsionInclusion.range = degree.ker ∧ Function.Surjective degree

/-- [source] CLS2011 [locator] index of N in N_1 in Example 5.4.10.
[relation] the actual dual-lattice quotient has order 125.
[status] statement; unproved [scope] the dual index is not inferred merely by naming the group. -/
def dualIndexStatement : Prop := Nat.card DualQuotient = 125

/-- [source] CLS2011 [locator] corrected class-group splitting on printed page 242.
[relation] the splitting preserves the specified degree projection and specified torsion inclusion.
[status] statement; unproved [scope] the finite factor is N_1/N as in the visually verified author erratum. -/
def splittingStatement : Prop :=
  ∃ e : ClassGroup ≃+ (ℤ × DualQuotient),
    (∀ c, (e c).1 = degree c) ∧ ∀ t, e (torsionInclusion t) = (0, t)

/-- [source] CLS2011 [locator] class group has torsion in Example 5.4.10.
[relation] the actual coefficient cokernel contains a nonzero element annihilated by five.
[status] statement; unproved [scope] excludes a vacuous claim about the zero element. -/
def nonzeroTorsionStatement : Prop := ∃ c : ClassGroup, c ≠ 0 ∧ 5 • c = 0

end Toric.FullBook.QuinticClassGroup
