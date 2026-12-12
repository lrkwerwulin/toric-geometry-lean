module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# External algebraic definitions for CLS §5.0

The action is by actual algebra automorphisms. Its fixed algebra, inclusion,
and factorization maps are constructed, not supplied as uninterpreted objects.
The two geometric normality assertions are expressed on coordinate rings.
Names ending in `Statement` are propositions awaiting proofs, not axioms.
-/

@[expose] public noncomputable section

namespace Toric.FullBook.InvariantAlgebra

universe u v w
variable {k : Type u} [CommRing k]
variable {A : Type v} [CommRing A] [Algebra k A]
variable {G : Type w} [Group G]

/-- [source] CLS2011 [locator] §5.0, induced action on the coordinate ring.
[status] definition [scope] k-algebra automorphisms, including multiplicative action laws. -/
abbrev AlgebraAction := G →* (A ≃ₐ[k] A)

/-- [source] CLS2011 [locator] §5.0, R^G; Lemma 5.0.4.
[status] definition [scope] actual fixed subalgebra, with inherited ring operations. -/
def fixedAlgebra (ρ : AlgebraAction (k := k) (A := A) (G := G)) : Subalgebra k A where
  carrier := {a | ∀ g, ρ g a = a}
  zero_mem' := by intro g; exact map_zero (ρ g)
  one_mem' := by intro g; exact map_one (ρ g)
  add_mem' := by
    intro a b ha hb g
    rw [map_add, ha g, hb g]
  mul_mem' := by
    intro a b ha hb g
    rw [map_mul, ha g, hb g]
  algebraMap_mem' := by intro r g; exact AlgEquiv.commutes (ρ g) r

/-- [source] CLS2011 [locator] §5.0, inclusion R^G ⊆ R.
[status] definition [scope] the canonical algebra inclusion. -/
def fixedInclusion (ρ : AlgebraAction (k := k) (A := A) (G := G)) :
    fixedAlgebra ρ →ₐ[k] A := (fixedAlgebra ρ).val

/-- [source] CLS2011 [locator] Lemma 5.0.4(a), image of the pullback.
[status] definition [scope] invariance is checked for every group element and every input. -/
def IsInvariantMap {B : Type*} [CommRing B] [Algebra k B]
    (ρ : AlgebraAction (k := k) (A := A) (G := G)) (f : B →ₐ[k] A) : Prop :=
  ∀ g b, ρ g (f b) = f b

/-- [source] CLS2011 [locator] Lemma 5.0.4(a).
[status] definition [scope] actual corestriction to the fixed algebra. -/
def invariantLift {B : Type*} [CommRing B] [Algebra k B]
    (ρ : AlgebraAction (k := k) (A := A) (G := G)) (f : B →ₐ[k] A)
    (hf : IsInvariantMap ρ f) : B →ₐ[k] fixedAlgebra ρ where
  toFun b := ⟨f b, fun g => hf g b⟩
  map_zero' := by apply Subtype.ext; exact map_zero f
  map_one' := by apply Subtype.ext; exact map_one f
  map_add' a b := by apply Subtype.ext; exact map_add f a b
  map_mul' a b := by apply Subtype.ext; exact map_mul f a b
  commutes' r := by apply Subtype.ext; exact f.commutes r

/-- [source] CLS2011 [locator] Lemma 5.0.4(a).
[status] proved [scope] the canonical factorization has exactly the prescribed composite. -/
theorem invariantLift_comp {B : Type*} [CommRing B] [Algebra k B]
    (ρ : AlgebraAction (k := k) (A := A) (G := G)) (f : B →ₐ[k] A)
    (hf : IsInvariantMap ρ f) :
    (fixedInclusion ρ).comp (invariantLift ρ f hf) = f := by
  ext b
  rfl

/-- [source] CLS2011 [locator] Lemma 5.0.4(a).
[status] proved [scope] uniqueness in the category of actual k-algebras. -/
theorem invariantLift_unique {B : Type*} [CommRing B] [Algebra k B]
    (ρ : AlgebraAction (k := k) (A := A) (G := G)) (f : B →ₐ[k] A)
    (hf : IsInvariantMap ρ f) (l : B →ₐ[k] fixedAlgebra ρ)
    (hl : (fixedInclusion ρ).comp l = f) : l = invariantLift ρ f hf := by
  ext b
  exact DFunLike.congr_fun hl b

/-- [source] CLS2011 [locator] Lemma 5.0.4(a).
[status] proved [scope] coordinate-ring universal property; its geometric translation is separate. -/
theorem invariantUniversalProperty {B : Type*} [CommRing B] [Algebra k B]
    (ρ : AlgebraAction (k := k) (A := A) (G := G)) (f : B →ₐ[k] A)
    (hf : IsInvariantMap ρ f) :
    ∃! l : B →ₐ[k] fixedAlgebra ρ, (fixedInclusion ρ).comp l = f :=
  ⟨invariantLift ρ f hf, invariantLift_comp ρ f hf,
    fun l hl => invariantLift_unique ρ f hf l hl⟩

/-- [source] CLS2011 [locator] Lemma 5.0.4(b).
[status] statement [scope] irreducible affine varieties over an algebraically closed field
have domain coordinate rings. This algebraic statement allows any coefficient ring. -/
def fixedAlgebraDomainStatement (ρ : AlgebraAction (k := k) (A := A) (G := G)) : Prop :=
  IsDomain A → IsDomain (fixedAlgebra ρ)

/-- [source] CLS2011 [locator] Lemma 5.0.4(c).
[status] statement [scope] integral closure is in the respective fraction fields;
finite generation of the invariant algebra is not asserted. -/
def fixedAlgebraNormalStatement (ρ : AlgebraAction (k := k) (A := A) (G := G)) : Prop :=
  IsDomain A → IsIntegrallyClosed A → IsIntegrallyClosed (fixedAlgebra ρ)

/-- [source] CLS2011 [locator] §5.0, discussion of finite generation of R^G.
[status] definition [scope] the ring-theoretic conclusion for this action, without
assuming that arbitrary abstract groups are reductive algebraic groups. -/
def HasFiniteGenerationProperty (ρ : AlgebraAction (k := k) (A := A) (G := G)) : Prop :=
  Algebra.FiniteType k A → Algebra.FiniteType k (fixedAlgebra ρ)

end Toric.FullBook.InvariantAlgebra
