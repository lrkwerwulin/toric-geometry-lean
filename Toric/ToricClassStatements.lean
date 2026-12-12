module
public import Toric.CoefficientClassDefs
public import Toric.ToricBoundaryStatements
public import Toric.DivisorClassStatements
public import Mathlib.GroupTheory.Finiteness

/-!
# Invariant ray coefficients and actual toric Weil divisor classes

The geometric codomain in this module is the actual Weil class group of the
glued fan scheme. Ray coefficients first give actual Weil divisors, using
the explicitly named ray-codimension theorem, and then give Weil classes.
Surjectivity and the character-kernel description remain separate targets.

The purely combinatorial character cokernel is also constructed. Its map to
the geometric class group requires only the previously stated character
divisor formula to prove well-definedness; it does not assume the class-group
exactness or bijectivity target. Colimit existence, ray codimension, principal
local finiteness, and the character formula remain visible inputs where used.

Primary source: CLS2011, Theorem 4.1.3, p.172, with its matrix-cokernel
description on p.173. Coefficient fields other than the complex numbers are
explicit generalizations. The no-torus-factor condition is the concrete real
span of the primitive ray vectors, as in Corollary 3.3.10(c), p.129.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Toric.FanoMirrorStatements Toric.PolytopeSupportStatements
open Toric.FanSchemeStatements Toric.ToricBoundaryStatements
open Toric.PrincipalDivisorStatements Toric.DivisorClassStatements

namespace Toric.ToricClassStatements

universe u
variable {n : ℕ}

section SchemeClasses

variable (k : Type u) [Field k] (fan : FiniteRationalFan n)
variable (h : HasColimit (chartDiagram k fan)) (R : RayEnumeration fan)
variable (hρ : rayCodimensionStatement k fan h R)
local notation "XΣ" => gluedFanScheme k fan h

/-- The actual homomorphism from ray coefficients to scheme Weil divisors.

[source] CLS2011
[locator] Section 4.1, invariant Weil divisor group, p.172; Exercise 4.1.1, p.175.
[relation] field-generalized scheme construction
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/AlgebraicCycle/Basic.lean, AlgebraicCycle.weilDivisors.
[relation] existing cycle subgroup specialization
[status] definition; actual constructed object or map.
[scope] The missing ray-codimension theorem is explicit; the cycle itself is already a finite sum of the actual ray points. Additivity is proved.
-/
def coefficientWeilHom : DivisorCoefficients R →+ AlgebraicCycle.weilDivisors XΣ ℤ where
  toFun := coefficientWeilDivisor k fan h R hρ
  map_zero' := by
    apply Subtype.ext
    exact (coefficientCycleHom k fan h R).map_zero
  map_add' a b := by
    apply Subtype.ext
    exact (coefficientCycleHom k fan h R).map_add a b

/-- The bundled homomorphism retains the already constructed coefficient cycle.

[source] CLS2011
[locator] Section 4.1, invariant Weil divisor group, p.172.
[relation] supporting construction compatibility
[status] proved; supporting construction or quotient law.
[scope] This equality identifies actual cycle objects, not only coefficient notation.
-/
@[simp] theorem coefficientWeilHom_apply (a : DivisorCoefficients R) :
    coefficientWeilHom k fan h R hρ a = coefficientWeilDivisor k fan h R hρ a := rfl

variable [IsIntegral (gluedFanScheme k fan h)] [IsLocallyNoetherian (gluedFanScheme k fan h)]
variable (hLF : ∀ f : (gluedFanScheme k fan h).functionFieldˣ,
  LocallyFiniteSupport (orderFunction f))

/-- The actual map from invariant ray coefficients to the scheme Weil class group.

[source] CLS2011
[locator] Theorem 4.1.3, p.172, second map.
[relation] field-generalized scheme class construction
[source] Stacks0BE4
[locator] Definition 31.27.7, tag 0BE4.
[relation] actual Weil-class quotient codomain
[status] definition; actual constructed object or map.
[scope] Colimit existence, actual ray codimension, integrality, local Noetherianity, and principal local finiteness remain explicit inputs. Neither surjectivity nor the kernel theorem is assumed.
-/
def invariantWeilClassMap : DivisorCoefficients R →+ WeilClassGroup XΣ hLF :=
  (weilClassMap XΣ hLF).comp (coefficientWeilHom k fan h R hρ)

/-- The invariant class map is the quotient class of the actual ray Weil divisor.

[source] CLS2011
[locator] Theorem 4.1.3, p.172, definition of the second map.
[relation] supporting construction compatibility
[status] proved; supporting construction or quotient law.
[scope] Evaluation of the constructed composite map.
-/
@[simp] theorem invariantWeilClassMap_apply (a : DivisorCoefficients R) :
    invariantWeilClassMap k fan h R hρ hLF a =
      weilClassMap XΣ hLF (coefficientWeilDivisor k fan h R hρ a) := rfl

/-- Every actual Weil class has an invariant ray-divisor representative.

[source] CLS2011
[locator] Theorem 4.1.3 and its surjectivity proof, p.172.
[relation] field-generalized scheme target
[status] statement; target proposition defined, no proof supplied.
[scope] This is surjectivity onto the actual WeilClassGroup. No completeness, projectivity, smoothness, or no-torus-factor hypothesis is needed.
-/
def invariantWeilClassSurjectiveStatement : Prop :=
  Function.Surjective (invariantWeilClassMap k fan h R hρ hLF)

/-- The invariant class map has exactly the integral character coefficient relations.

[source] CLS2011
[locator] Theorem 4.1.3, p.172, exactness at the invariant divisor group.
[relation] field-generalized scheme target
[status] statement; target proposition defined, no proof supplied.
[scope] The kernel equality is a target between actual additive subgroups. It is not provided as data to define either map.
-/
def invariantWeilClassKernelStatement : Prop :=
  (principalCoefficientHom R).range = (invariantWeilClassMap k fan h R hρ hLF).ker

/-- Two invariant Weil cycles have the same geometric class exactly for a character difference.

[source] CLS2011
[locator] Theorem 4.1.3, p.172.
[relation] derived field-generalized class equality criterion
[status] statement; target proposition defined, no proof supplied.
[scope] This is a geometric class comparison, distinct from the already proved equality criterion in the purely combinatorial cokernel.
-/
def invariantWeilClassEqualityStatement (a b : DivisorCoefficients R) : Prop :=
  invariantWeilClassMap k fan h R hρ hLF a = invariantWeilClassMap k fan h R hρ hLF b ↔
    ∃ m : Lattice n, a - b = principalCoefficients R m

/-- The actual toric Weil class group is finitely generated.

[source] CLS2011
[locator] Final sentence following the proof of Theorem 4.1.3, p.172.
[relation] field-generalized scheme target
[source] Mathlib401d
[locator] Mathlib/GroupTheory/Finiteness.lean, AddGroup.FG.
[relation] existing finite-generation predicate
[status] statement; target proposition defined, no proof supplied.
[scope] This uses the actual scheme Weil class quotient. A finite ray set plus the still separate geometric surjectivity theorem supplies the mathematical argument.
-/
def toricWeilClassFiniteGenerationStatement : Prop :=
  AddGroup.FG (WeilClassGroup XΣ hLF)

variable [IsOpenImmersion (fanTorusInclusion k fan h)]
variable (hχ : ∀ m : Lattice n, characterDivisorFormulaStatement k fan h R m)
include hχ

/-- The named character-divisor formula identifies the two actual principal Weil constructions.

[source] CLS2011
[locator] Proposition 4.1.2, p.171.
[relation] supporting bridge from the explicit geometric target
[status] proved; supporting construction or quotient law.
[scope] The prior pointwise character formula is an explicit input. This bridge proves equality of bundled Weil divisors from it; it does not assume class-group exactness.
-/
theorem coefficientWeil_principal_of_characterFormula (m : Lattice n) :
    coefficientWeilHom k fan h R hρ (principalCoefficientHom R m) =
      principalWeilDivisor (rationalCharacterUnit k (fanTorusInclusion k fan h) m)
        (hLF (rationalCharacterUnit k (fanTorusInclusion k fan h) m)) := by
  apply Subtype.ext
  apply Function.locallyFinsuppWithin.ext
  intro x
  exact (hχ m x).symm

/-- Character coefficient relations map to zero geometric class once the named divisor formula is supplied.

[source] CLS2011
[locator] Theorem 4.1.3, p.172, zero-composite step; Proposition 4.1.2, p.171.
[relation] supporting field-generalized quotient well-definedness
[status] proved; supporting construction or quotient law.
[scope] Uses the prior character formula and the actual principal Weil quotient. The reverse kernel inclusion remains a separate target.
-/
theorem invariantWeilClass_principal_of_characterFormula (m : Lattice n) :
    invariantWeilClassMap k fan h R hρ hLF (principalCoefficientHom R m) = 0 := by
  change weilClassMap XΣ hLF
    (coefficientWeilHom k fan h R hρ (principalCoefficientHom R m)) = 0
  rw [coefficientWeil_principal_of_characterFormula k fan h R hρ hLF hχ m]
  exact weilClassMap_principal XΣ hLF _

/-- The actual character range is killed by the invariant Weil-class map.

[source] CLS2011
[locator] Theorem 4.1.3, p.172, zero-composite step.
[relation] supporting quotient-lift proof
[status] proved; supporting construction or quotient law.
[scope] This is one inclusion only; it is sufficient for descent and is proved from the already named character-divisor formula.
-/
theorem principalCoefficientRange_le_classKer :
    (principalCoefficientHom R).range ≤ (invariantWeilClassMap k fan h R hρ hLF).ker := by
  rintro a ⟨m, rfl⟩
  exact invariantWeilClass_principal_of_characterFormula k fan h R hρ hLF hχ m

/-- The actual induced homomorphism from the character cokernel to the geometric Weil class group.

[source] CLS2011
[locator] Theorem 4.1.3 and matrix-cokernel description, pp.172-173.
[relation] field-generalized quotient comparison construction
[source] Mathlib401d
[locator] Mathlib/GroupTheory/QuotientGroup/Defs.lean, QuotientAddGroup.lift.
[relation] existing quotient API specialization
[status] definition; actual constructed object or map.
[scope] The character formula supplies only the proved kernel inclusion needed for this construction. Surjectivity and reverse kernel equality are not input assumptions.
-/
def coefficientClassToWeilClass : CoefficientClassGroup R →+ WeilClassGroup XΣ hLF :=
  QuotientAddGroup.lift (principalCoefficientHom R).range
    (invariantWeilClassMap k fan h R hρ hLF)
    (principalCoefficientRange_le_classKer k fan h R hρ hLF hχ)

/-- The quotient comparison takes every coefficient representative to its prescribed geometric class.

[source] CLS2011
[locator] Matrix-cokernel description following Theorem 4.1.3, p.173.
[relation] supporting quotient-lift evaluation
[source] Mathlib401d
[locator] Mathlib/GroupTheory/QuotientGroup/Defs.lean, QuotientAddGroup.lift_mk.
[relation] existing quotient API specialization
[status] proved; supporting construction or quotient law.
[scope] Equality holds for the actual quotient map and actual induced homomorphism.
-/
@[simp] theorem coefficientClassToWeilClass_apply (a : DivisorCoefficients R) :
    coefficientClassToWeilClass k fan h R hρ hLF hχ (coefficientClassMap R a) =
      invariantWeilClassMap k fan h R hρ hLF a := rfl

/-- The actual character-cokernel comparison is an isomorphism on underlying groups.

[source] CLS2011
[locator] Theorem 4.1.3, p.172; matrix-cokernel description, p.173.
[relation] field-generalized scheme comparison target
[status] statement; target proposition defined, no proof supplied.
[scope] The target is bijectivity of the previously constructed map, not the existence of an unspecified group with a desired name. No no-torus-factor assumption is needed for this cokernel comparison.
-/
def coefficientClassToWeilClassBijectiveStatement : Prop :=
  Function.Bijective (coefficientClassToWeilClass k fan h R hρ hLF hχ)

end SchemeClasses

end Toric.ToricClassStatements
