module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# External algebra for reflexive sheaves and Cohen--Macaulay geometry

The definitions of depth and Cohen--Macaulayness are adapted from the
downloaded AxiomMath/Stacks sources at f56a316ddf7a930906d88b78d6f9a2668cffd0cf:
`StacksFrontier/RingTheory/Depth/Defs/Defs.lean` and
`StacksFrontier/RingTheory/CohenMacaulay/Defs.lean` (Apache-2.0).
Only the definitions are ported to the present pinned Mathlib. Their old
Lean 4.35 binaries are not imported. The finite and Noetherian hypotheses
are kept explicitly in the finite-module predicates.
-/

@[expose] public noncomputable section
namespace Toric.FullBook.ExternalAlgebra

open scoped TensorProduct Classical

universe u v
variable (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]

/-- [source] Stacks0AV4; CLS2011 [locator] §8.0, dual and double dual.
[status] definition [scope] actual module dual, with its natural R-module structure. -/
abbrev Dual := Module.Dual R M

/-- [source] Stacks0AV4; CLS2011 [locator] §8.0, reflexive hull.
[status] definition [scope] actual double dual, not a supplied replacement module. -/
abbrev ReflexiveHull := Module.Dual R (Module.Dual R M)

/-- [source] Stacks0AV4; CLS2011 [locator] §8.0, natural double-dual map.
[status] definition [scope] evaluation m ↦ (f ↦ f(m)). -/
def evaluation : M →ₗ[R] ReflexiveHull R M := Module.Dual.eval R M

/-- [source] Stacks0AUY; CLS2011 [locator] §8.0, reflexive module condition.
[status] definition [scope] Mathlib's bijectivity condition for that same evaluation map. -/
abbrev IsReflexive : Prop := Module.IsReflexive R M

/-- [source] Stacks00LI [locator] depth along an ideal.
[status] definition [scope] depth is infinity when I M=M, including M=0;
otherwise it is the supremum of lengths of actual M-regular sequences in I. -/
def depth (I : Ideal R) : ℕ∞ :=
  if I • (⊤ : Submodule R M) = ⊤ then ⊤
  else
    ⨆ rs ∈ {rs : List R | (∀ r ∈ rs, r ∈ I) ∧
      RingTheory.Sequence.IsRegular M rs}, (rs.length : ℕ∞)

/-- [source] Stacks00N3 [locator] dimension of the support of a finite module.
[status] definition [scope] actual Krull dimension of Module.support; the empty
support has value bottom, so the zero module is not assigned a false dimension zero. -/
abbrev supportDimension : WithBot ℕ∞ := Module.supportDim R M

/-- [source] Stacks00NF [locator] maximal Cohen--Macaulay module over a local ring.
[status] definition [scope] finite module over a Noetherian local ring; equality
uses depth at its actual maximal ideal and the ring's actual Krull dimension. -/
def IsMaximalCohenMacaulay [IsLocalRing R] : Prop :=
  IsNoetherianRing R ∧ Module.Finite R M ∧
    (depth R M (IsLocalRing.maximalIdeal R) : WithBot ℕ∞) = ringKrullDim R

/-- [source] Stacks00N3 [locator] Cohen--Macaulay module over a local ring.
[status] definition [scope] the nonzero finite-module convention is explicit.
General Cohen--Macaulay modules below test only primes in the actual support. -/
def IsCohenMacaulayAtMaximal [IsLocalRing R] : Prop :=
  IsNoetherianRing R ∧ Module.Finite R M ∧ Nontrivial M ∧
    (depth R M (IsLocalRing.maximalIdeal R) : WithBot ℕ∞) = supportDimension R M

/-- [source] Stacks0AAH [locator] Cohen--Macaulay modules by localization on support.
[status] definition [scope] uses actual prime localizations and localized modules.
The zero module is allowed since its support is empty. -/
def IsCohenMacaulayModule : Prop :=
  IsNoetherianRing R ∧ Module.Finite R M ∧
    ∀ p ∈ Module.support R M,
      (depth (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl M)
        (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)) : WithBot ℕ∞) =
        Module.supportDim (Localization.AtPrime p.asIdeal)
          (LocalizedModule p.asIdeal.primeCompl M)

/-- [source] Stacks00NC [locator] Cohen--Macaulay rings.
[status] definition [scope] a Noetherian ring whose actual prime local rings
have depth equal to their Krull dimension. -/
def IsCohenMacaulayRing : Prop :=
  IsNoetherianRing R ∧ ∀ p : PrimeSpectrum R,
    (depth (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)
      (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)) : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime p.asIdeal)

/-- [source] Stacks00LI [locator] invariance of depth under linear isomorphisms.
[status] statement [scope] equality for the same ideal of the same coefficient ring. -/
def depthLinearEquivStatement {N : Type v} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (I : Ideal R) : Prop := depth R M I = depth R N I

/-- [source] Stacks0AV4 [locator] the reflexivity condition.
[status] statement [scope] the canonical evaluation map, rather than existence
of some unrelated isomorphism with the double dual. -/
def reflexiveEvaluationStatement : Prop :=
  IsReflexive R M ↔ Function.Bijective (evaluation R M)

end Toric.FullBook.ExternalAlgebra
