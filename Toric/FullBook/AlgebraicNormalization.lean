module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Normalization inside the actual fraction field -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Toric.FullBook.AlgebraicNormalization

universe u v

/-- [source] Stacks, algebra.tex; CLS2011 [locator] definition-integral-closure; normalization in Proposition 1.3.8 and Theorem 5.4.8.
[relation] the normalization of a domain is the actual integral closure in its actual fraction field.
[status] construction [scope] the ambient field is specified, not chosen by an abstract isomorphism. -/
abbrev Ring (A : Type u) [CommRing A] [IsDomain A] := integralClosure A (FractionRing A)

/-- [source] Stacks, algebra.tex; CLS2011 [locator] the canonical normalization inclusion.
[relation] the actual ring map into the integral closure in the fraction field.
[status] construction [scope] it is the inherited algebra map of the integral-closure subalgebra. -/
def map (A : Type u) [CommRing A] [IsDomain A] : A →+* Ring A := algebraMap A (Ring A)

/-- [source] Stacks, algebra.tex [locator] integral closure consists of integral elements.
[relation] every element of the constructed normalization is integral over the original domain.
[status] proved [scope] uses the actual membership proof in the integral-closure subalgebra. -/
theorem integral (A : Type u) [CommRing A] [IsDomain A] (x : Ring A) :
    IsIntegral A (x.val : FractionRing A) := x.property

/-- [source] Stacks, algebra.tex; CLS2011 [locator] natural normalization map.
[relation] a specified ring map realizes normalization when its source is a domain and it identifies its target with the actual integral closure, compatibly with the source map.
[status] definition [scope] domain and comparison witnesses belong to the conclusion of this predicate. -/
def IsNormalizationMap {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B) : Prop :=
  ∃ hA : IsDomain A, letI := hA
    ∃ e : B ≃+* Ring A, e.toRingHom.comp f = map A

/-- [source] Stacks, algebra.tex [locator] the normalization's canonical defining map.
[relation] the constructed map satisfies the exact normalization predicate.
[status] proved [scope] the comparison is the identity on the actual integral closure. -/
theorem map_isNormalization (A : Type u) [CommRing A] [IsDomain A] :
    IsNormalizationMap (map A) := by
  refine ⟨inferInstance, RingEquiv.refl _, ?_⟩
  rfl

/-- [source] Stacks, algebra.tex [locator] characterization of a normal domain by its normalization.
[relation] the identity map is a normalization precisely when the domain is integrally closed.
[status] statement; unproved [scope] preserves the actual identity map and canonical fraction-field inclusion. -/
def identityCriterionStatement (A : Type u) [CommRing A] [IsDomain A] : Prop :=
  IsNormalizationMap (RingHom.id A) ↔ IsIntegrallyClosed A

/-- [source] CLS2011; Stacks integral-closure theory [locator] integral birational characterization of normalization.
[relation] a normalization map is exactly an injective integral map to a normal domain with the same fraction field.
[status] statement; unproved [scope] all algebra structures are induced by the specified map, and fraction-field agreement is IsFractionRing for that induced map. -/
def integralBirationalCriterionStatement {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] (f : A →+* B) : Prop :=
  letI : Algebra A B := f.toAlgebra
  letI : Algebra A (FractionRing B) := ((algebraMap B (FractionRing B)).comp f).toAlgebra
  IsNormalizationMap f ↔
    Function.Injective f ∧ IsIntegrallyClosed B ∧ Algebra.IsIntegral A B ∧
      IsFractionRing A (FractionRing B)

end Toric.FullBook.AlgebraicNormalization
