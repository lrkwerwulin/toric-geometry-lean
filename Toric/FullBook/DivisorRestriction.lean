module

public import Toric.FullBook.WeilDivisors
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# CLS 4.0.18--4.0.20: factoriality and divisor-class restriction

Restriction is constructed on the actual Weil cycles by restricting their
coefficient functions to an open subscheme. The class map is the induced
quotient map, conditional only on the separately stated principal compatibility.
The boundary map uses actual prime divisors contained in the complement.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Toric.PrincipalDivisorStatements Toric.FullBook.WeilDivisors

namespace Toric.FullBook.DivisorRestriction

universe u

/-- [source] CLS2011 [locator] Theorem 4.0.18(a).
[relation] a UFD is integrally closed and its height-one prime ideals are principal.
[status] proved statement [scope] no Noetherian hypothesis is needed for this algebraic part. -/
theorem ufdNormalAndHeightOne (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] :
    IsIntegrallyClosed R ∧ ∀ P : Ideal R, P.IsPrime → P.height = 1 → P.IsPrincipal := by
  refine ⟨inferInstance,?_⟩
  intro P hP h1
  letI := hP
  exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one h1

/-- [source] CLS2011 [locator] Theorem 4.0.18(b).
[relation] the actual Weil class group of the spectrum of a Noetherian UFD is trivial.
[status] statement; unproved [scope] principal local finiteness remains the explicit prerequisite for the class-group construction. -/
def ufdClassGroupStatement (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    (h : ∀ f : (Spec (CommRingCat.of R)).functionFieldˣ,
      LocallyFiniteSupport (orderFunction f)) : Prop :=
  Subsingleton (ClassGroup (Spec (CommRingCat.of R)) h)

/-- [source] CLS2011 [locator] the stronger converse after Theorem 4.0.18; Exercise 4.0.8.
[relation] a Noetherian domain is factorial exactly when every height-one prime ideal is principal.
[status] proved statement [scope] Mathlib proves the converse without an additional normality hypothesis. -/
theorem factorialCriterion (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] :
    UniqueFactorizationMonoid R ↔
      ∀ (P : Ideal R) [P.IsPrime], P.height = 1 → P.IsPrincipal :=
  UniqueFactorizationMonoid.iff_forall_isPrincipal_of_height_eq_one

variable (X : Scheme.{u}) (U : X.Opens)

/-- [source] CLS2011 [locator] Definition 4.0.26(a).
[relation] the actual module-sheaf restriction to the given open subscheme.
[status] construction [scope] the restriction uses the canonical open immersion and the original structure sheaf. -/
def restrictModule (F : X.Modules) : U.toScheme.Modules := F.restrict U.ι

/-- [source] CLS2011 [locator] restriction of divisors preceding Theorem 4.0.20.
[relation] the actual cycle on the open subscheme has the same coefficients at its points.
[status] construction [scope] local finiteness is proved by pulling back neighborhoods along the open inclusion. -/
def restrictCycle (D : AlgebraicCycle X ℤ) : AlgebraicCycle U.toScheme ℤ where
  toFun x := D x.val
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' x _ := by
    obtain ⟨V,hV,hfin⟩ := D.supportLocallyFiniteWithinDomain' x.val (by trivial)
    refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.tendsto x hV, ?_⟩
    have hp := hfin.preimage (f := fun x : U.toScheme => x.val)
      (fun _ _ _ _ h => Subtype.ext h)
    exact hp

/-- [source] CLS2011 [locator] restriction of Weil divisors, Theorem 4.0.20.
[relation] restriction preserves the actual codimension-one support.
[status] proved construction [scope] uses codimension invariance for open immersions. -/
theorem restrictCycle_isWeil (D : Divisor X) :
    AlgebraicCycle.IsWeilDivisor (restrictCycle X U D.val) := by
  intro x hx
  have h := D.property hx
  exact (coheight_eq_of_isOpenImmersion U.ι).symm.trans h

/-- [source] CLS2011 [locator] restriction map in Theorem 4.0.20.
[relation] the actual additive restriction homomorphism on Weil divisors.
[status] construction [scope] additivity is equality of the original coefficients. -/
def restrictDivisor : Divisor X →+ Divisor U.toScheme where
  toFun D := ⟨restrictCycle X U D.val,restrictCycle_isWeil X U D⟩
  map_zero' := by apply Subtype.ext; ext x; rfl
  map_add' D E := by apply Subtype.ext; ext x; rfl

/-- [source] CLS2011 [locator] restriction in Theorem 4.0.20.
[relation] the restricted divisor retains exactly the coefficient at the original point.
[status] proved construction [scope] this fixes the intended restriction map uniquely. -/
theorem restrictDivisor_apply (D : Divisor X) (x : U.toScheme) :
    (restrictDivisor X U D).val x = D.val x.val := rfl

/-- [source] CLS2011 [locator] the boundary prime divisors in Theorem 4.0.20.
[relation] actual prime divisors whose generic point is outside U.
[status] definition [scope] their closed supports are contained in the complement, since U is open. -/
abbrev BoundaryPrime := {p : PrimeDivisor X // p.val ∉ U}

/-- [source] CLS2011 [locator] the first map of Theorem 4.0.20.
[relation] a finite integer sum of actual boundary primes defines its actual Weil divisor.
[status] construction [scope] no arbitrary choice of boundary divisor representatives is made. -/
def boundaryDivisorMap : (BoundaryPrime X U →₀ ℤ) →ₗ[ℤ] Divisor X :=
  Finsupp.linearCombination ℤ (fun p => primeCycle X p.val)

variable [IsIntegral X] [IsLocallyNoetherian X] [Nonempty U]

/-- [source] CLS2011 [locator] principal restriction in the proof of Theorem 4.0.20.
[relation] restricting an actual principal divisor gives an actual principal divisor on the open subscheme.
[status] statement; unproved [scope] this is the precise compatibility needed to descend the already constructed restriction map. -/
def principalCompatibility
    (hX : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (hU : ∀ f : U.toScheme.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) : Prop :=
  ∀ f : X.functionFieldˣ, ∃ g : U.toScheme.functionFieldˣ,
    restrictDivisor X U (principal X hX f) = principal U.toScheme hU g

/-- [source] CLS2011 [locator] Cl(X) to Cl(U), Theorem 4.0.20.
[relation] the actual quotient map induced by restriction of divisor coefficients.
[status] conditional construction [scope] only the stated principal compatibility is supplied, not surjectivity or the kernel formula. -/
def classRestriction
    (hX : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (hU : ∀ f : U.toScheme.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (hc : principalCompatibility X U hX hU) :
    ClassGroup X hX →+ ClassGroup U.toScheme hU :=
  QuotientAddGroup.lift _ ((classMap U.toScheme hU).comp (restrictDivisor X U)) (by
    rintro D ⟨f,rfl⟩
    obtain ⟨g,hg⟩ := hc (Additive.toMul f)
    change classMap U.toScheme hU (restrictDivisor X U (principal X hX (Additive.toMul f))) = 0
    rw [hg]
    exact Toric.DivisorClassStatements.weilClassMap_principal U.toScheme hU g)

/-- [source] CLS2011 [locator] the first map of Theorem 4.0.20.
[relation] the actual class of the given finite sum of boundary primes.
[status] construction [scope] the domain is the free abelian group on the boundary primes. -/
def boundaryClassMap
    (hX : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) :
    (BoundaryPrime X U →₀ ℤ) →+ ClassGroup X hX :=
  (classMap X hX).comp (boundaryDivisorMap X U).toAddMonoidHom

/-- [source] CLS2011 [locator] Theorem 4.0.20.
[relation] the canonical class restriction is onto and its kernel is exactly the boundary-prime span.
[status] statement; unproved [scope] principal compatibility and finiteness of the boundary are conclusions; neither exactness nor an arbitrary class map is input. -/
def exactSequenceStatement [CompactSpace X]
    (hX : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (hU : ∀ f : U.toScheme.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) : Prop :=
  WeilDivisors.IsNormal X →
    ∃ hc : principalCompatibility X U hX hU,
      Finite (BoundaryPrime X U) ∧
      Function.Surjective (classRestriction X U hX hU hc) ∧
      (boundaryClassMap X U hX).range = (classRestriction X U hX hU hc).ker

end Toric.FullBook.DivisorRestriction
