module

public import Toric.DivisorClassStatements
public import Toric.FullBook.DiscreteValuations

/-!
# CLS §4.0: finite Weil divisors, locally principal divisors and divisor classes

Prime divisors are represented by their actual codimension-one generic points.
The finite free abelian group in the book is kept distinct from Mathlib's
locally finite cycle group; their compact-space comparison is an explicit target.
Cartier divisors here are the locally principal subgroup of Weil divisors, as
in the book, rather than an unexplained copy of a Picard group.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Toric.PrincipalDivisorStatements

namespace Toric.FullBook.WeilDivisors

universe u
variable (X : Scheme.{u})

/-- [source] CLS2011 [locator] prime divisors preceding Definition 4.0.2; Stacks 0BE2.
[relation] a prime divisor is represented by its actual codimension-one generic point.
[status] definition [scope] the irreducible closed subset is recovered as the point's closure. -/
abbrev PrimeDivisor := {x : X // Order.coheight x = 1}

/-- [source] CLS2011 [locator] prime divisors in section 4.0.
[relation] the actual irreducible closed support corresponding to a generic point.
[status] construction [scope] topological closure in the scheme, not a formal label. -/
def primeSupport (p : PrimeDivisor X) : Set X := closure {p.val}

/-- [source] CLS2011 [locator] Definition 4.0.8.
[relation] the literal finite free abelian group on prime divisors.
[status] construction [scope] coefficients have finite support by the Finsupp type. -/
abbrev FiniteDivisor := PrimeDivisor X →₀ ℤ

/-- [source] CLS2011 [locator] Definition 4.0.8; Stacks 0BE2.
[relation] the actual locally finite Weil cycle group supplied by Mathlib.
[status] construction [scope] comparison with the finite free group is stated separately for compact schemes. -/
abbrev Divisor := AlgebraicCycle.weilDivisors X ℤ

/-- [source] CLS2011 [locator] prime generators in Definition 4.0.8.
[relation] the actual Weil cycle of one codimension-one generic point with coefficient one.
[status] construction [scope] codimension support is checked by Mathlib's single-cycle theorem. -/
def primeCycle (p : PrimeDivisor X) : Divisor X := by
  classical
  exact ⟨Function.locallyFinsuppWithin.single p.val 1,
    AlgebraicCycle.isWeilDivisor_single p.property 1⟩

/-- [source] CLS2011 [locator] finite sums in Definition 4.0.8.
[relation] the canonical additive map sends each prime basis vector to its actual cycle.
[status] construction [scope] it uses integer linear combination, with no arbitrary choice of isomorphism. -/
def finiteToCycle : FiniteDivisor X →ₗ[ℤ] Divisor X :=
  Finsupp.linearCombination ℤ (primeCycle X)

/-- [source] CLS2011 [locator] Definition 4.0.8 in the finite-type variety setting.
[relation] finite Weil sums and locally finite cycles agree through the canonical map.
[status] statement; unproved [scope] compactness is Zariski quasicompactness, not analytic compactness. -/
def finiteCycleComparisonStatement [CompactSpace X] : Prop := Function.Bijective (finiteToCycle X)

/-- [source] CLS2011 [locator] effective divisors following Definition 4.0.8.
[relation] all actual integer coefficients are nonnegative.
[status] definition [scope] zero coefficients outside codimension one are harmless. -/
def IsEffective (D : Divisor X) : Prop := ∀ x : X, 0 ≤ D.val x

/-- [source] CLS2011 [locator] support following Definition 4.0.8.
[relation] the union of actual prime closed subsets with nonzero coefficient.
[status] construction [scope] this is not merely the set of generic points with nonzero coefficient. -/
def support (D : Divisor X) : Set X :=
  ⋃ (p : PrimeDivisor X) (_ : D.val p.val ≠ 0), primeSupport X p

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- [source] CLS2011 [locator] Definition 3.0.10 as used throughout section 4.0.
[relation] all actual stalk domains are integrally closed.
[status] definition [scope] irreducibility and reducedness are already provided by IsIntegral X. -/
def IsNormal : Prop := ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)

/-- [source] CLS2011 [locator] Definition 4.0.5 and equation (4.0.3).
[relation] the local ring at the actual generic point of a prime divisor.
[status] construction [scope] the scheme model uses a genuine stalk; the classical rational-function realization is a comparison below. -/
abbrev primeLocalRing (p : PrimeDivisor X) := X.presheaf.stalk p.val

/-- [source] CLS2011 [locator] Definition 4.0.5.
[relation] the actual image of the prime-divisor stalk in the common function field.
[status] construction [scope] supplied by the existing integral-scheme stalk embedding. -/
def primeLocalImage (p : PrimeDivisor X) : Subring X.functionField :=
  (algebraMap (primeLocalRing X p) X.functionField).range

/-- [source] CLS2011 [locator] Definition 4.0.5, regularity somewhere on the divisor.
[relation] a rational function belongs to the stalk exactly when it is a regular section on a neighborhood of the generic point.
[status] statement; unproved [scope] the neighborhood formulation corresponds to meeting the irreducible divisor. -/
def primeLocalImageStatement (p : PrimeDivisor X) (f : X.functionField) : Prop :=
  f ∈ primeLocalImage X p ↔
    ∃ (U : X.Opens) (hp : p.val ∈ U),
      ∃ s : Γ(X, U), (algebraMap (primeLocalRing X p) X.functionField)
        ((X.presheaf.germ U p.val hp).hom s) = f

/-- [source] CLS2011 [locator] Proposition 4.0.7(b).
[relation] the actual generic-divisor local ring of a normal variety is a DVR.
[status] statement; unproved [scope] normality, integrality and local Noetherianity remain explicit. -/
def primeLocalDVRStatement (p : PrimeDivisor X) : Prop :=
  IsNormal X → IsDiscreteValuationRing (primeLocalRing X p)

/-- [source] CLS2011 [locator] Lemma 4.0.9.
[relation] every actual nonzero rational function has only finitely many nonzero codimension-one orders.
[status] statement; unproved [scope] compactness is retained; no finiteness proof is inserted into the function field. -/
def finitePrincipalSupportStatement [CompactSpace X] : Prop :=
  ∀ f : X.functionFieldˣ, (Function.support (orderFunction f)).Finite

/-- [source] CLS2011 [locator] Lemma 4.0.9 and Definition 4.0.10.
[relation] finite principal support supplies the local-finiteness witness required by the existing cycle constructor.
[status] proved construction [scope] this does not prove the finite-support statement itself. -/
theorem locallyFinitePrincipalSupport [CompactSpace X] (h : finitePrincipalSupportStatement X)
    (f : X.functionFieldˣ) : LocallyFiniteSupport (orderFunction f) :=
  fun _ => ⟨Set.univ, Filter.univ_mem, by simpa using h f⟩

/-- [source] CLS2011 [locator] Definition 4.0.10(a).
[relation] the actual principal Weil divisor with the specified order coefficients.
[status] construction [scope] local finiteness remains an explicit mathematical hypothesis. -/
abbrev principal (h : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (f : X.functionFieldˣ) : Divisor X := principalWeilDivisor f (h f)

/-- [source] CLS2011 [locator] Definition 4.0.10(b).
[relation] the principal divisor subgroup is the actual range of the principal homomorphism.
[status] construction [scope] uses the same locally finite principal divisors as the class quotient. -/
def principalSubgroup (h : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) :
    AddSubgroup (Divisor X) := (Toric.DivisorClassStatements.principalWeilHom X h).range

/-- [source] CLS2011 [locator] Definition 4.0.10(c).
[relation] the difference of two actual divisors is the divisor of a nonzero rational function.
[status] definition [scope] the same constructed principal map is used throughout. -/
def LinearlyEquivalent (h : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (D E : Divisor X) : Prop := ∃ f : X.functionFieldˣ, D-E = principal X h f

/-- [source] CLS2011 [locator] Definition 4.0.12.
[relation] the given Weil divisor is principal on an actual neighborhood of every point.
[status] definition [scope] no Cartier-to-Weil surjectivity is assumed. -/
abbrev IsCartier (D : Divisor X) : Prop := Toric.DivisorClassStatements.IsLocallyPrincipalWeil X D

/-- [source] CLS2011 [locator] subgroup CDiv(X) following Definition 4.0.12.
[relation] the actual locally principal subgroup of Weil divisors.
[status] proved construction [scope] group closure follows from multiplying and inverting local rational equations. -/
def cartierSubgroup : AddSubgroup (Divisor X) where
  carrier := {D | IsCartier X D}
  zero_mem' := by
    intro x
    refine ⟨⊤, trivial, 1, ?_⟩
    intro y hy
    exact (congrFun orderFunction_one y).symm
  add_mem' := by
    intro D E hD hE x
    obtain ⟨U,hxU,f,hf⟩ := hD x
    obtain ⟨V,hxV,g,hg⟩ := hE x
    refine ⟨U ⊓ V,⟨hxU,hxV⟩,f*g,?_⟩
    intro y hy
    change D.val y + E.val y = orderFunction (f*g) y
    rw [orderFunction_mul,hf y hy.1,hg y hy.2]
    rfl
  neg_mem' := by
    intro D hD x
    obtain ⟨U,hxU,f,hf⟩ := hD x
    refine ⟨U,hxU,f⁻¹,?_⟩
    intro y hy
    change -(D.val y) = orderFunction f⁻¹ y
    rw [hf y hy]
    have h := congrFun (orderFunction_mul f f⁻¹) y
    simp only [mul_inv_cancel,orderFunction_one,Pi.zero_apply,Pi.add_apply] at h
    omega

/-- [source] CLS2011 [locator] Definition 4.0.13.
[relation] the actual quotient of Weil divisors by the range of the principal-divisor homomorphism.
[status] construction [scope] this reuses the downloaded project's concrete quotient. -/
abbrev ClassGroup (h : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) :=
  Toric.DivisorClassStatements.WeilClassGroup X h

/-- [source] CLS2011 [locator] the class map in Definition 4.0.13.
[relation] the actual quotient homomorphism on Weil divisors.
[status] construction [scope] its kernel is the specified principal range. -/
abbrev classMap (h : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) :=
  Toric.DivisorClassStatements.weilClassMap X h

/-- [source] CLS2011 [locator] principal divisors are Cartier following Definition 4.0.12.
[relation] the actual principal homomorphism factors through the locally principal subgroup.
[status] construction [scope] its local equation is the same rational function on the whole scheme. -/
def principalCartierHom (h : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) :
    Additive X.functionFieldˣ →+ cartierSubgroup X :=
  (Toric.DivisorClassStatements.principalWeilHom X h).codRestrict _ (by
    intro f x
    exact ⟨⊤,trivial,Additive.toMul f,fun _ _ => rfl⟩)

/-- [source] CLS2011 [locator] Definition 4.0.13.
[relation] the principal Cartier range is a normal subgroup of the actual abelian group.
[status] proved construction [scope] normality is purely group-theoretic. -/
instance principalCartierNormal (h : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) :
    (principalCartierHom X h).range.Normal where
  conj_mem a ha b := by
    simpa only [add_comm b a,add_assoc,add_neg_cancel,add_zero] using ha

/-- [source] CLS2011 [locator] Definition 4.0.13.
[relation] Pic(X) is the quotient of locally principal Weil divisors by principal divisors.
[status] construction [scope] this is the book's divisor definition; the later line-bundle comparison is separate. -/
abbrev PicardGroup (h : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) :=
  cartierSubgroup X ⧸ (principalCartierHom X h).range

/-- [source] CLS2011 [locator] Pic(X) to Cl(X) following Definition 4.0.13.
[relation] the canonical map induced by the inclusion of locally principal Weil divisors.
[status] construction [scope] well-definedness is proved by the common principal-divisor map. -/
def picardToClass (h : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) :
    PicardGroup X h →+ ClassGroup X h :=
  QuotientAddGroup.lift _ ((classMap X h).comp (cartierSubgroup X).subtype) (by
    rintro D ⟨f,rfl⟩
    exact Toric.DivisorClassStatements.weilClassMap_principal X h (Additive.toMul f))

/-- [source] CLS2011 [locator] canonical injection following Definition 4.0.13.
[relation] the constructed divisor-class map Pic(X) to Cl(X) is injective.
[status] proved construction [scope] no independent line-bundle Picard identification is used. -/
theorem picardToClass_injective (h : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) :
    Function.Injective (picardToClass X h) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro D E he
  change classMap X h D.val = classMap X h E.val at he
  obtain ⟨f,hf⟩ := (Toric.DivisorClassStatements.weilClassMap_eq_iff X h D.val E.val).mp he
  apply (QuotientAddGroup.eq_iff_sub_mem).mpr
  refine ⟨Additive.ofMul f,?_⟩
  exact Subtype.ext hf.symm

/-- [source] CLS2011 [locator] Proposition 4.0.16(a).
[relation] the actual map from global regular sections into the function field.
[status] construction [scope] the nonempty top open is witnessed by the generic point. -/
def globalSectionMap : Γ(X, ⊤) →+* X.functionField := by
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X,trivial⟩⟩
  exact (X.germToFunctionField ⊤).hom

/-- [source] CLS2011 [locator] Proposition 4.0.16(a).
[relation] nonnegative principal coefficients are equivalent to being an actual global regular section.
[status] statement; unproved [scope] the rational function is nonzero and normality is explicit. -/
def effectivePrincipalStatement
    (h : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) (f : X.functionFieldˣ) : Prop :=
  IsNormal X → (IsEffective X (principal X h f) ↔
    ∃ s : Γ(X, ⊤), globalSectionMap X s = (f : X.functionField))

/-- [source] CLS2011 [locator] Proposition 4.0.16(b).
[relation] zero principal divisor is equivalent to an actual global regular unit.
[status] statement; unproved [scope] the actual global unit map is used. -/
def zeroPrincipalStatement
    (h : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) (f : X.functionFieldˣ) : Prop :=
  IsNormal X → (principal X h f = 0 ↔
    ∃ s : Γ(X, ⊤)ˣ, Toric.CartierDivisorStatements.globalUnitMap X s = f)

/-- [source] CLS2011 [locator] Theorem 4.0.22(a).
[relation] local unique factorization makes every actual Weil divisor locally principal.
[status] statement; unproved [scope] factoriality is imposed on the actual stalk rings. -/
def locallyFactorialStatement : Prop :=
  (∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) →
    ∀ D : Divisor X, IsCartier X D

/-- [source] CLS2011 [locator] Corollary 4.0.15.
[relation] regular sections extend uniquely across a complement of codimension at least two.
[status] statement; unproved [scope] every point of codimension zero or one lies in U, excluding an empty open in dimension zero. -/
def codimTwoExtensionStatement (U : X.Opens) : Prop :=
  IsNormal X → (∀ x : X, Order.coheight x ≤ 1 → x ∈ U) →
    Function.Bijective (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op)

/-- [source] CLS2011 [locator] Proposition 4.0.17(a).
[relation] a normal scheme has regular local rings at all points of codimension at most one.
[status] statement; unproved [scope] the regular-locus formulation needs the usual regular/smooth comparison over C to recover the literal singular locus of a variety. -/
def normalRegularCodimOneStatement : Prop :=
  IsNormal X → ∀ x : X, Order.coheight x ≤ 1 → IsRegularLocalRing (X.presheaf.stalk x)

end Toric.FullBook.WeilDivisors
