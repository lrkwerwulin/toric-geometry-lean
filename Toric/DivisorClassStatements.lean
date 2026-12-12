module
public import Toric.CartierWeilStatements
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

/-!
# Actual Weil divisor classes and the Cartier class comparison

The Weil class group is the quotient of Mathlib's existing Weil-divisor
group by the range of the constructed principal-divisor homomorphism.
The actual Cartier-to-Weil homomorphism descends to this quotient, with
its well-definedness proved from compatibility of principal divisors.

The missing principal local-finiteness theorem is an explicit argument
throughout. No Picard-group identification is assumed. Normality and local
factoriality occur in separate mathematical targets, using the actual stalk
rings. These targets are derived divisor formulations of the cited Stacks
arguments, rather than literal restatements of its Picard-group theorems.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Toric.CartierDivisorStatements Toric.PrincipalDivisorStatements
open Toric.CartierWeilStatements

namespace Toric.DivisorClassStatements

universe u
variable (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]

/-- The principal Weil homomorphism expressed entirely in additive notation.

[source] Stacks0BE3
[locator] Definition 31.27.5, tag 0BE3.
[relation] constructed additive form of the principal-divisor map
[status] definition; actual constructed object or map.
[scope] Local finiteness of every principal order is supplied explicitly; no existence theorem is assumed silently.
-/
def principalWeilHom
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) :
    Additive X.functionFieldˣ →+ AlgebraicCycle.weilDivisors X ℤ :=
  (principalDivisorHom hLF).toAdditive

/-- Evaluation of the additive principal homomorphism is the actual principal Weil divisor.

[source] Stacks0BE3
[locator] Definition 31.27.5, tag 0BE3.
[relation] supporting notation compatibility
[status] proved; supporting construction or quotient law.
[scope] This is a definitional evaluation, not an independent existence claim.
-/
@[simp] theorem principalWeilHom_apply
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (f : X.functionFieldˣ) :
    principalWeilHom X hLF (Additive.ofMul f) = principalWeilDivisor f (hLF f) := rfl

/-- The principal Weil subgroup is normal in the actual abelian Weil group.

[source] Stacks0BE4
[locator] Definition 31.27.7, tag 0BE4.
[relation] supporting quotient construction
[status] proved; supporting construction or quotient law.
[scope] Normality here is a group property and has no relation to normality of the scheme.
-/
instance principalWeilSubgroupNormal
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) :
    (principalWeilHom X hLF).range.Normal where
  conj_mem a ha b := by
    simpa only [add_comm b a, add_assoc, add_neg_cancel, add_zero] using ha

/-- The actual quotient of Weil divisors by principal Weil divisors.

[source] Stacks0BE4
[locator] Definition 31.27.7, tag 0BE4.
[relation] restatement using the existing cycle subgroup and an actual range
[status] definition; actual constructed object or map.
[scope] The type retains the proof family needed to construct principal cycles. No Picard group is used.
-/
abbrev WeilClassGroup
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) :=
  AlgebraicCycle.weilDivisors X ℤ ⧸ (principalWeilHom X hLF).range

/-- The actual quotient homomorphism from Weil divisors to Weil classes.

[source] Stacks0BE4
[locator] Definition 31.27.7, tag 0BE4.
[relation] supporting quotient construction
[source] Mathlib401d
[locator] Mathlib/GroupTheory/QuotientGroup/Defs.lean, QuotientAddGroup.mk'.
[relation] existing API specialization
[status] definition; actual constructed object or map.
[scope] Uses the constructed principal range rather than a supplied equivalence relation.
-/
def weilClassMap
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) :
    AlgebraicCycle.weilDivisors X ℤ →+ WeilClassGroup X hLF :=
  QuotientAddGroup.mk' (principalWeilHom X hLF).range

/-- Every actual Weil class has a Weil-divisor representative.

[source] Stacks0BE4
[locator] Definition 31.27.7, tag 0BE4.
[relation] supporting quotient construction
[source] Mathlib401d
[locator] Mathlib/GroupTheory/QuotientGroup/Defs.lean, QuotientAddGroup.mk'_surjective.
[relation] existing API specialization
[status] proved; supporting construction or quotient law.
[scope] Surjectivity concerns only the quotient map, not Cartier-to-Weil surjectivity.
-/
theorem weilClassMap_surjective
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) :
    Function.Surjective (weilClassMap X hLF) :=
  QuotientAddGroup.mk'_surjective _

/-- A principal Weil divisor has zero class.

[source] Stacks0BE4
[locator] Definition 31.27.7, tag 0BE4.
[relation] supporting quotient construction
[status] proved; supporting construction or quotient law.
[scope] The proof is actual membership in the principal range.
-/
@[simp] theorem weilClassMap_principal
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (f : X.functionFieldˣ) :
    weilClassMap X hLF (principalWeilDivisor f (hLF f)) = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact ⟨Additive.ofMul f, rfl⟩

/-- Equality of Weil classes is exactly a principal difference.

[source] Stacks0BE4
[locator] Definition 31.27.7, tag 0BE4.
[relation] quotient equality criterion
[source] Mathlib401d
[locator] Mathlib/GroupTheory/QuotientGroup/Defs.lean, QuotientAddGroup.eq_iff_sub_mem.
[relation] existing API specialization
[status] proved; supporting construction or quotient law.
[scope] The principal witness is a nonzero rational function, represented by a unit of the actual function field.
-/
theorem weilClassMap_eq_iff
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (D E : AlgebraicCycle.weilDivisors X ℤ) :
    weilClassMap X hLF D = weilClassMap X hLF E ↔
      ∃ f : X.functionFieldˣ, D - E = principalWeilDivisor f (hLF f) := by
  change (D : WeilClassGroup X hLF) = E ↔ _
  rw [QuotientAddGroup.eq_iff_sub_mem]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨Additive.toMul f, hf.symm⟩
  · rintro ⟨f, hf⟩
    exact ⟨Additive.ofMul f, hf.symm⟩

/-- The map from Cartier divisors to Weil classes before quotienting Cartier divisors.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] composition of Cartier-to-Weil with the Weil-class quotient
[source] Stacks0BE4
[locator] Definition 31.27.7, tag 0BE4.
[relation] actual quotient codomain
[status] definition; actual constructed object or map.
[scope] Cartier local finiteness is obtained by the proved locality bridge from the supplied principal local-finiteness family.
-/
def cartierToWeilClass
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) :
    CartierDivisor X →+ WeilClassGroup X hLF :=
  (weilClassMap X hLF).comp
    (cartierWeilHom X (cartierCoefficient_locallyFinite_of_principal X hLF))

/-- Principal Cartier divisors map to zero Weil class.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] principal compatibility followed by the class quotient
[source] Stacks0BE4
[locator] Definition 31.27.7, tag 0BE4.
[relation] supporting quotient construction
[status] proved; supporting construction or quotient law.
[scope] Uses the proved equality of principal Cartier and principal Weil coefficients.
-/
@[simp] theorem cartierToWeilClass_principal
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (f : X.functionFieldˣ) :
    cartierToWeilClass X hLF (principalCartier X f) = 0 := by
  change weilClassMap X hLF
    (cartierWeilDivisor X (principalCartier X f) _) = 0
  rw [cartierWeil_principal X f _ (hLF f)]
  exact weilClassMap_principal X hLF f

/-- The principal Cartier subgroup lies in the kernel of the Weil-class map.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] supporting descent of the actual homomorphism
[source] Stacks0BE4
[locator] Definition 31.27.7, tag 0BE4.
[relation] principal-class compatibility
[status] proved; supporting construction or quotient law.
[scope] This supplies the quotient-lift proof rather than assuming that the map descends.
-/
theorem principalCartier_le_classKer
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) :
    (principalCartierHom X).range ≤ (cartierToWeilClass X hLF).ker := by
  rintro D ⟨f, rfl⟩
  exact cartierToWeilClass_principal X hLF (Additive.toMul f)

/-- The actual induced homomorphism from Cartier divisor classes to Weil divisor classes.

[source] Stacks02AR
[locator] Definition 111.49.1(7)-(8), tag 02AR.
[relation] derived Cartier-class quotient construction
[source] Stacks0BE4
[locator] Definition 31.27.7, tag 0BE4.
[relation] actual Weil-class quotient
[source] Mathlib401d
[locator] Mathlib/GroupTheory/QuotientGroup/Defs.lean, QuotientAddGroup.lift.
[relation] existing API specialization
[status] definition; actual constructed object or map.
[scope] This is a map from CartierClassGroup, not a claim that CartierClassGroup has already been identified with a sheaf Picard group.
-/
def cartierWeilClassHom
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) :
    CartierClassGroup X →+ WeilClassGroup X hLF :=
  QuotientAddGroup.lift (principalCartierHom X).range
    (cartierToWeilClass X hLF) (principalCartier_le_classKer X hLF)

/-- The descended class map agrees with the original map on every Cartier representative.

[source] Stacks02AR
[locator] Definition 111.49.1(7)-(8), tag 02AR.
[relation] quotient-lift evaluation
[source] Mathlib401d
[locator] Mathlib/GroupTheory/QuotientGroup/Defs.lean, QuotientAddGroup.lift_mk.
[relation] existing API specialization
[status] proved; supporting construction or quotient law.
[scope] This is the well-defined induced map on actual quotient classes.
-/
@[simp] theorem cartierWeilClassHom_apply
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (D : CartierDivisor X) :
    cartierWeilClassHom X hLF (cartierClassMap X D) = cartierToWeilClass X hLF D := rfl

/-- The class comparison commutes with the Cartier quotient map.

[source] Stacks02AR
[locator] Definition 111.49.1(7)-(8), tag 02AR.
[relation] quotient-lift compatibility
[source] Mathlib401d
[locator] Mathlib/GroupTheory/QuotientGroup/Defs.lean, QuotientAddGroup.lift_comp_mk'.
[relation] existing API specialization
[status] proved; supporting construction or quotient law.
[scope] Equality is between actual additive homomorphisms.
-/
theorem cartierWeilClassHom_comp
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) :
    (cartierWeilClassHom X hLF).comp (cartierClassMap X) = cartierToWeilClass X hLF := rfl

/-- Injectivity of Cartier-to-Weil descends to the actual divisor-class comparison.

[source] Stacks0BE8
[locator] Lemma 31.28.6, tag 0BE8, cancellation of a principal divisor in its proof.
[relation] supporting algebraic implication in the Cartier-class formulation
[source] Stacks0BE4
[locator] Definition 31.27.7, tag 0BE4.
[relation] quotient equality criterion
[status] proved; supporting construction or quotient law.
[scope] Divisor-level injectivity remains an explicit hypothesis here; the normal-scheme theorem is separately stated below.
-/
theorem cartierWeilClassHom_injective_of_injective
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (hI : Function.Injective
      (cartierWeilHom X (cartierCoefficient_locallyFinite_of_principal X hLF))) :
    Function.Injective (cartierWeilClassHom X hLF) := by
  intro A B h
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk'_surjective (principalCartierHom X).range A
  obtain ⟨E, rfl⟩ := QuotientAddGroup.mk'_surjective (principalCartierHom X).range B
  change weilClassMap X hLF
      (cartierWeilHom X (cartierCoefficient_locallyFinite_of_principal X hLF) D) =
    weilClassMap X hLF
      (cartierWeilHom X (cartierCoefficient_locallyFinite_of_principal X hLF) E) at h
  obtain ⟨f, hf⟩ := (weilClassMap_eq_iff X hLF _ _).mp h
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨Additive.ofMul f, ?_⟩
  change principalCartier X f = D - E
  apply hI
  rw [map_sub]
  exact (cartierWeil_principal X f _ (hLF f)).trans hf.symm

/-- Surjectivity of Cartier-to-Weil descends to the actual divisor-class comparison.

[source] Stacks0BE9
[locator] Lemma 31.28.7, tag 0BE9, proof of (1) implies (2).
[relation] supporting quotient implication of divisor-level surjectivity
[source] Stacks0BE4
[locator] Definition 31.27.7, tag 0BE4.
[relation] quotient construction
[status] proved; supporting construction or quotient law.
[scope] Divisor-level surjectivity is an explicit hypothesis; no local factorial theorem is proved by this group-theoretic step.
-/
theorem cartierWeilClassHom_surjective_of_surjective
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (hS : Function.Surjective
      (cartierWeilHom X (cartierCoefficient_locallyFinite_of_principal X hLF))) :
    Function.Surjective (cartierWeilClassHom X hLF) := by
  intro c
  obtain ⟨D, rfl⟩ := weilClassMap_surjective X hLF c
  obtain ⟨E, hE⟩ := hS D
  refine ⟨cartierClassMap X E, ?_⟩
  change weilClassMap X hLF
    (cartierWeilHom X (cartierCoefficient_locallyFinite_of_principal X hLF) E) =
      weilClassMap X hLF D
  exact congrArg (weilClassMap X hLF) hE

/-- A Cartier representative has zero Weil class exactly when its Weil divisor is principal.

[source] Stacks0BE4
[locator] Definition 31.27.7, tag 0BE4.
[relation] kernel description for the constructed comparison
[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] actual Cartier-to-Weil compatibility
[status] statement; target proposition defined, no proof supplied.
[scope] No normality is needed for this quotient-kernel characterization; no converse to Cartier-to-Weil injectivity is assumed.
-/
def cartierWeilClassKernelStatement
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (D : CartierDivisor X) : Prop :=
  cartierWeilClassHom X hLF (cartierClassMap X D) = 0 ↔
    ∃ f : X.functionFieldˣ,
      cartierWeilDivisor X D (cartierCoefficient_locallyFinite_of_principal X hLF D) =
        principalWeilDivisor f (hLF f)

/-- A Weil divisor is locally given by the orders of one nonzero rational function.

[source] Stacks02AR
[locator] Definition 111.49.1(7)-(8), tag 02AR.
[relation] derived local principal Weil predicate
[status] definition; actual constructed object or map.
[scope] Equality is required on an actual neighborhood and uses the existing order function. This does not package the desired global Cartier lift as an assumption.
-/
def IsLocallyPrincipalWeil (D : AlgebraicCycle.weilDivisors X ℤ) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ f : X.functionFieldˣ,
    ∀ y : X, y ∈ U → (D : AlgebraicCycle X ℤ) y = orderFunction f y

/-- Cartier Weil divisors satisfy the actual local principal condition.

[source] Stacks02AR
[locator] Definition 111.49.1(7)-(8), tag 02AR.
[relation] local-equation computation of the constructed Cartier-to-Weil map
[status] proved; supporting construction or quotient law.
[scope] Uses localEquationAt and its proved coefficient computation; neither normality nor local factoriality is imposed.
-/
theorem cartierWeil_isLocallyPrincipal
    (D : CartierDivisor X) (hLF : LocallyFiniteSupport (cartierCoefficient X D)) :
    IsLocallyPrincipalWeil X (cartierWeilDivisor X D hLF) := by
  intro x
  obtain ⟨U, hxU, f, hf⟩ := localEquationAt X D x
  exact ⟨U, hxU, f, fun y hy => cartierCoefficient_eq_order X D y f (hf y hy)⟩

/-- On a normal scheme the Cartier image consists exactly of the locally principal Weil divisors.

[source] Stacks02AR
[locator] Definition 111.49.1(7)-(8), tag 02AR.
[relation] assembly of local rational equations
[source] Stacks0BE8
[locator] Lemma 31.28.6, tag 0BE8, local unit argument in its proof.
[relation] derived divisor formulation
[source] Stacks031T
[locator] Lemma 10.157.6(2), tag 031T.
[relation] normal-domain codimension-one intersection criterion
[status] statement; target proposition defined, no proof supplied.
[scope] The converse needs normal stalks to turn zero local orders of a ratio into a local unit. Normality is explicit, and no Picard-group identification is used.
-/
def cartierWeilImageNormalStatement
    (_hNormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (D : AlgebraicCycle.weilDivisors X ℤ) : Prop :=
  IsLocallyPrincipalWeil X D ↔
    ∃ E : CartierDivisor X,
      cartierWeilDivisor X E (cartierCoefficient_locallyFinite_of_principal X hLF E) = D

/-- Cartier divisor classes inject into Weil divisor classes on a normal scheme.

[source] Stacks0BE8
[locator] Lemma 31.28.6, tag 0BE8, and its local proof.
[relation] derived Cartier-class formulation, not the literal Picard-group theorem
[source] Stacks031T
[locator] Lemma 10.157.6(2), tag 031T.
[relation] normal-domain codimension-one intersection criterion
[status] statement; target proposition defined, no proof supplied.
[scope] Normality means that every actual integral stalk is integrally closed. The locally Noetherian and integral assumptions remain in the module context.
-/
def cartierWeilClassInjectiveNormalStatement
    (_hNormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) : Prop :=
  Function.Injective (cartierWeilClassHom X hLF)

/-- Locally factorial schemes have a Cartier lift for every actual Weil divisor.

[source] Stacks0AGA
[locator] Lemma 31.16.7, tag 0AGA.
[relation] prime-divisor Cartier construction followed by locally finite assembly
[source] Stacks0BE9
[locator] Lemma 31.28.7, tag 0BE9, proof of (1) implies (2).
[relation] derived divisor-level surjectivity, not a literal Picard-group restatement
[status] statement; target proposition defined, no proof supplied.
[scope] UniqueFactorizationMonoid is imposed on every actual stalk. Integrality already supplies the domain condition. Locally finite Weil support allows local finite sums without a global quasicompactness assumption.
-/
def cartierWeilSurjectiveLocallyFactorialStatement
    (_hFactorial : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) : Prop :=
  Function.Surjective
    (cartierWeilHom X (cartierCoefficient_locallyFinite_of_principal X hLF))

/-- Cartier and Weil divisor classes agree on a locally factorial scheme.

[source] Stacks0BE9
[locator] Lemma 31.28.7, tag 0BE9, together with its proof and tag 0BE8.
[relation] derived Cartier-class formulation
[source] Stacks0AGA
[locator] Lemma 31.16.7, tag 0AGA.
[relation] local prime-divisor Cartier criterion
[status] statement; target proposition defined, no proof supplied.
[scope] The target is bijectivity of the already constructed class homomorphism. It neither introduces a fake Picard type nor assumes a Cartier-Picard equivalence.
-/
def cartierWeilClassBijectiveLocallyFactorialStatement
    (_hFactorial : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) : Prop :=
  Function.Bijective (cartierWeilClassHom X hLF)

/-- On a normal scheme, zero principal Weil divisor is equivalent to a global regular unit.

[source] Stacks0BE8
[locator] Lemma 31.28.6, tag 0BE8, local unit argument in the proof.
[relation] derived principal-divisor kernel criterion
[source] Stacks031T
[locator] Lemma 10.157.6(2), tag 031T.
[relation] normal-domain codimension-one intersection criterion
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme meromorphic-function specialization
[status] statement; target proposition defined, no proof supplied.
[scope] Normality is retained; on a general nonnormal scheme zero orders need not imply local invertibility.
-/
def principalWeilKernelNormalStatement
    (_hNormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (f : X.functionFieldˣ) : Prop :=
  principalWeilDivisor f (hLF f) = 0 ↔
    ∃ s : Γ(X, ⊤)ˣ, globalUnitMap X s = f

end Toric.DivisorClassStatements
