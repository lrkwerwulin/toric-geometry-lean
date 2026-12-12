module

public import Toric.RayCoefficientDefs
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Canonical definitions relocated from `Toric/ToricClassStatements.lean`.
Original public names and definition bodies are preserved. -/

@[expose] public noncomputable section
open Toric.FanoMirrorStatements Toric.PolytopeSupportStatements

namespace Toric.ToricClassStatements

variable {n : ℕ}

/-- The actual character-to-ray-coefficient homomorphism.

[source] CLS2011
[locator] Proposition 4.1.2, p.171; Theorem 4.1.3, p.172; matrix description, p.173.
[relation] coordinate implementation of the first map
[status] definition; actual constructed object or map.
[scope] The map uses the existing integral pairing and all enumerated primitive rays. Additivity is proved directly.
-/
def principalCoefficientHom {fan : FiniteRationalFan n} (R : RayEnumeration fan) :
    Lattice n →+ DivisorCoefficients R where
  toFun := principalCoefficients R
  map_zero' := by
    funext i
    simp [principalCoefficients, pairing]
  map_add' m l := by
    funext i
    simp [principalCoefficients, pairing, add_mul, Finset.sum_add_distrib]

/-- The homomorphism has the original prescribed character coefficients.

[source] CLS2011
[locator] Proposition 4.1.2, p.171.
[relation] supporting coordinate compatibility
[status] proved; supporting construction or quotient law.
[scope] This verifies notation only; no geometric character-divisor theorem is assumed here.
-/
@[simp] theorem principalCoefficientHom_apply {fan : FiniteRationalFan n}
    (R : RayEnumeration fan) (m : Lattice n) :
    principalCoefficientHom R m = principalCoefficients R m := rfl

/-- The primitive ray vectors span the actual ambient real lattice space.

[source] CLS2011
[locator] Corollary 3.3.10(c), p.129; Theorem 4.1.3, p.172.
[relation] exact combinatorial condition used for absence of torus factors
[status] definition; actual constructed object or map.
[scope] This is a concrete real-span equality. No scheme product decomposition or torus-factor equivalence has been built into the definition.
-/
def RaysSpanAmbient {fan : FiniteRationalFan n} (R : RayEnumeration fan) : Prop :=
  Submodule.span ℝ (Set.range (fun i => realize (R.vector i))) = ⊤

/-- The character coefficient map is injective exactly under the ray-span condition.

[source] CLS2011
[locator] Theorem 4.1.3, final paragraph of proof, p.172; Corollary 3.3.10(c), p.129.
[relation] coordinate restatement of the left-injectivity criterion
[status] statement; target proposition defined, no proof supplied.
[scope] Rational integral ray coordinates make failure of real spanning equivalent to a nonzero integral annihilator. Completeness and projectivity are not assumed.
-/
def principalCoefficientInjectiveIffSpanStatement {fan : FiniteRationalFan n}
    (R : RayEnumeration fan) : Prop :=
  Function.Injective (principalCoefficientHom R) ↔ RaysSpanAmbient R

/-- The actual combinatorial cokernel of the character coefficient map.

[source] CLS2011
[locator] Theorem 4.1.3, p.172; matrix-cokernel discussion, p.173.
[relation] combinatorial quotient construction
[status] definition; actual constructed object or map.
[scope] This quotient is deliberately distinct from the actual scheme Weil class group until a comparison is made.
-/
abbrev CoefficientClassGroup {fan : FiniteRationalFan n} (R : RayEnumeration fan) :=
  DivisorCoefficients R ⧸ (principalCoefficientHom R).range

/-- The actual quotient homomorphism to the character cokernel.

[source] CLS2011
[locator] Matrix-cokernel discussion following Theorem 4.1.3, p.173.
[relation] supporting quotient construction
[source] Mathlib401d
[locator] Mathlib/GroupTheory/QuotientGroup/Defs.lean, QuotientAddGroup.mk'.
[relation] existing API specialization
[status] definition; actual constructed object or map.
[scope] The subgroup is the range of the constructed lattice homomorphism.
-/
def coefficientClassMap {fan : FiniteRationalFan n} (R : RayEnumeration fan) :
    DivisorCoefficients R →+ CoefficientClassGroup R :=
  QuotientAddGroup.mk' (principalCoefficientHom R).range

/-- Equality in the coefficient cokernel is exactly an integral character difference.

[source] CLS2011
[locator] Theorem 4.1.3 and matrix-cokernel discussion, pp.172-173.
[relation] supporting quotient equality criterion
[source] Mathlib401d
[locator] Mathlib/GroupTheory/QuotientGroup/Defs.lean, QuotientAddGroup.eq_iff_sub_mem.
[relation] existing API specialization
[status] proved; supporting construction or quotient law.
[scope] This criterion is proved for the combinatorial quotient, independently of its comparison with the geometric class group.
-/
theorem coefficientClassMap_eq_iff {fan : FiniteRationalFan n}
    (R : RayEnumeration fan) (a b : DivisorCoefficients R) :
    coefficientClassMap R a = coefficientClassMap R b ↔
      ∃ m : Lattice n, a - b = principalCoefficients R m := by
  change (a : CoefficientClassGroup R) = b ↔ _
  rw [QuotientAddGroup.eq_iff_sub_mem]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, hm.symm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, hm.symm⟩

end Toric.ToricClassStatements
