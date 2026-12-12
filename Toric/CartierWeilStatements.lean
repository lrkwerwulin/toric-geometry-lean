module
public import Toric.CartierDivisorStatements
public import Toric.PrincipalDivisorStatements

/-!
# Cartier to Weil divisors on an actual integral scheme

The order homomorphism kills the image of local-ring units. We therefore
descend it through the actual local-unit quotient, without choosing a
representative to define the coefficient. Local equations subsequently
compute these coefficients by a proved compatibility theorem.

The local-finiteness theorem remains an explicit target, and every actual
cycle constructor keeps its proof argument. The module also proves that
local finiteness of principal orders implies local finiteness of Cartier
coefficients. No normality or DVR is needed for the map itself; those stronger
hypotheses occur only in the separate injectivity/effectivity targets.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Toric.CartierDivisorStatements Toric.PrincipalDivisorStatements

namespace Toric.CartierWeilStatements

universe u
variable (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]

/-- The order at a point as an actual homomorphism on nonzero rational functions.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] integral-scheme stalkwise implementation
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/OrderOfVanishing.lean, Scheme.ord_mul; Toric.PrincipalDivisorStatements.orderFunction_one and orderFunction_mul.
[relation] existing API specialization
[status] definition; actual constructed object or map.
[scope] The multiplicative codomain is the additive group of integers with a type tag. Orders away from codimension one are zero.
-/
def orderHomAt (x : X) : X.functionFieldˣ →* Multiplicative ℤ where
  toFun f := Multiplicative.ofAdd (orderFunction f x)
  map_one' := by
    change Multiplicative.ofAdd (orderFunction (1 : X.functionFieldˣ) x) = 1
    rw [orderFunction_one]
    rfl
  map_mul' f g := by
    change Multiplicative.ofAdd (orderFunction (f * g) x) =
      Multiplicative.ofAdd (orderFunction f x + orderFunction g x)
    rw [orderFunction_mul]
    rfl

/-- A unit of an actual stalk has zero order at that point.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] integral-scheme stalkwise implementation
[source] Mathlib401d
[locator] Mathlib/RingTheory/OrderOfVanishing/Noetherian.lean, Ring.ordFrac_of_isUnit; Mathlib/AlgebraicGeometry/OrderOfVanishing.lean, Scheme.ordHom.
[relation] existing API specialization
[status] proved; supporting construction or compatibility law.
[scope] No DVR or normality hypothesis is used.
-/
theorem order_stalkUnit_zero (x : X) (s : (X.presheaf.stalk x)ˣ) :
    orderFunction (stalkUnitMap X x s) x = 0 := by
  by_cases hx : Order.coheight x = 1
  · have : Ring.KrullDimLE 1 (X.presheaf.stalk x) :=
      krullDimLE_of_coheight_le hx.le
    change Scheme.ord ((stalkUnitMap X x s : X.functionFieldˣ) : X.functionField) x = 0
    rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hx]
    change Multiplicative.toAdd
      ((Ring.ordFrac (X.presheaf.stalk x)
        (algebraMap (X.presheaf.stalk x) X.functionField (s : X.presheaf.stalk x))).unzeroD 1) = 0
    rw [Ring.ordFrac_of_isUnit s.isUnit]
    rfl
  · exact Scheme.ord_eq_zero_of_coheight_neq_one hx _

/-- The subgroup of local units lies in the kernel of the pointwise order homomorphism.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] integral-scheme stalkwise implementation
[status] proved; supporting construction or compatibility law.
[scope] This is the actual well-definedness proof needed to descend order to Cartier germs.
-/
theorem stalkUnitSubgroup_le_orderKer (x : X) :
    stalkUnitSubgroup X x ≤ (orderHomAt X x).ker := by
  intro f hf
  obtain ⟨s, rfl⟩ := hf
  change Multiplicative.ofAdd (orderFunction (stalkUnitMap X x s) x) = 1
  rw [order_stalkUnit_zero]
  rfl

/-- Order descended through the actual local-unit quotient.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] integral-scheme stalkwise implementation
[source] Mathlib401d
[locator] Mathlib/GroupTheory/QuotientGroup/Defs.lean, QuotientGroup.lift.
[relation] existing API specialization
[status] definition; actual constructed object or map.
[scope] The definition descends a proved homomorphism; representative independence is not supplied as an assumption.
-/
def germOrder (x : X) : CartierGerm X x →* Multiplicative ℤ :=
  QuotientGroup.lift (stalkUnitSubgroup X x) (orderHomAt X x)
    (stalkUnitSubgroup_le_orderKer X x)

/-- The descended order agrees with the original order of every representative.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] integral-scheme stalkwise implementation
[status] proved; supporting construction or compatibility law.
[scope] This evaluates the quotient homomorphism on the actual quotient map.
-/
@[simp] theorem germOrder_quotientGerm (x : X) (f : X.functionFieldˣ) :
    germOrder X x (quotientGerm X x f) =
      Multiplicative.ofAdd (orderFunction f x) := rfl

/-- The integer coefficient of the Weil divisor associated to a Cartier divisor.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] integral-scheme stalkwise implementation
[status] definition; actual constructed object or map.
[scope] The definition uses the quotient germ directly and makes no choice of local equation.
-/
def cartierCoefficient (D : CartierDivisor X) (x : X) : ℤ :=
  Multiplicative.toAdd (germOrder X x (cartierGerm X D x))

/-- Any rational representative of the germ computes the coefficient.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] integral-scheme stalkwise implementation
[status] proved; supporting construction or compatibility law.
[scope] This proves representative independence, including for arbitrary local equations chosen later.
-/
theorem cartierCoefficient_eq_order (D : CartierDivisor X) (x : X)
    (f : X.functionFieldˣ) (hf : quotientGerm X x f = cartierGerm X D x) :
    cartierCoefficient X D x = orderFunction f x := by
  unfold cartierCoefficient
  rw [← hf, germOrder_quotientGerm]
  rfl

/-- The chosen local equation computes the same choice-free coefficient.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] integral-scheme stalkwise implementation
[status] proved; supporting construction or compatibility law.
[scope] Choice is confined to the existing localEquationAt witness.
-/
theorem cartierCoefficient_localEquation (D : CartierDivisor X) (x : X) :
    cartierCoefficient X D x = orderFunction (localEquationAt X D x).equation x :=
  cartierCoefficient_eq_order X D x _ ((localEquationAt X D x).represents x
    (localEquationAt X D x).mem)

/-- The zero Cartier divisor has zero coefficient everywhere.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] integral-scheme stalkwise implementation
[status] proved; supporting construction or compatibility law.
[scope] An actual group-law verification for the subsequent divisor homomorphism.
-/
@[simp] theorem cartierCoefficient_zero (x : X) :
    cartierCoefficient X (0 : CartierDivisor X) x = 0 := by
  change Multiplicative.toAdd (germOrder X x 1) = 0
  rw [map_one]
  rfl

/-- Cartier addition adds the pointwise Weil coefficients.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] integral-scheme stalkwise implementation
[status] proved; supporting construction or compatibility law.
[scope] Derived from the descended order homomorphism and the actual Cartier-germ group.
-/
theorem cartierCoefficient_add (D E : CartierDivisor X) (x : X) :
    cartierCoefficient X (D + E) x =
      cartierCoefficient X D x + cartierCoefficient X E x := by
  change Multiplicative.toAdd
      (germOrder X x (cartierGerm X D x * cartierGerm X E x)) = _
  rw [map_mul]
  rfl

/-- Principal Cartier coefficients are the principal Weil coefficients.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] integral-scheme stalkwise implementation
[source] Stacks0BE3
[locator] Definition 31.27.5, tag 0BE3.
[relation] compatibility of the two principal constructions
[status] proved; supporting construction or compatibility law.
[scope] The rational function is nonzero by its unit type.
-/
@[simp] theorem cartierCoefficient_principal (f : X.functionFieldˣ) (x : X) :
    cartierCoefficient X (principalCartier X f) x = orderFunction f x :=
  cartierCoefficient_eq_order X _ x f rfl

/-- Cartier coefficients are supported in codimension one.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] integral-scheme stalkwise implementation
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/OrderOfVanishing.lean, Scheme.ord_eq_zero_of_coheight_neq_one.
[relation] existing API specialization
[status] proved; supporting construction or compatibility law.
[scope] This proves the Weil support condition, not local finiteness.
-/
theorem cartierCoefficient_support (D : CartierDivisor X) :
    Function.support (cartierCoefficient X D) ⊆ {x : X | Order.coheight x = 1} := by
  intro x hx
  by_contra h
  apply hx
  rw [cartierCoefficient_localEquation]
  exact Scheme.ord_eq_zero_of_coheight_neq_one h _

/-- The Weil coefficients associated to a Cartier divisor have locally finite support.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] integral-scheme stalkwise implementation
[source] Stacks02RL
[locator] Lemma 31.27.4, tag 02RL, applied on local equation neighborhoods.
[relation] local consequence of the principal-divisor support theorem
[status] statement; target proposition defined, no proof supplied.
[scope] Assumes a locally Noetherian integral scheme. No normality, global quasicompactness, or projectivity is imposed.
-/
def cartierCoefficientLocallyFiniteStatement (D : CartierDivisor X) : Prop :=
  LocallyFiniteSupport (cartierCoefficient X D)

/-- Principal local-finiteness proofs imply Cartier local-finiteness proofs.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] integral-scheme stalkwise implementation
[source] Stacks02RL
[locator] Lemma 31.27.4, tag 02RL, together with local rational representatives from tag 02AR(7).
[relation] locality derivation
[status] proved; supporting construction or compatibility law.
[scope] The missing principal local-finiteness theorem remains an explicit hypothesis, not an axiom.
-/
theorem cartierCoefficient_locallyFinite_of_principal
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (D : CartierDivisor X) : LocallyFiniteSupport (cartierCoefficient X D) := by
  intro x
  obtain ⟨U, hxU, f, hf⟩ := localEquationAt X D x
  obtain ⟨V, hxV, hfin⟩ := hLF f x
  refine ⟨(U : Set X) ∩ V, Filter.inter_mem (U.isOpen.mem_nhds hxU) hxV, ?_⟩
  apply hfin.subset
  rintro y ⟨⟨hyU, hyV⟩, hyD⟩
  refine ⟨hyV, ?_⟩
  simpa only [Function.mem_support, ← cartierCoefficient_eq_order X D y f (hf y hyU)]
    using hyD

/-- The actual algebraic cycle of a Cartier divisor with a local-finiteness proof.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] integral-scheme stalkwise implementation
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/AlgebraicCycle/Basic.lean, AlgebraicCycle; Mathlib/Topology/LocallyFinsupp.lean, Function.locallyFinsuppWithin.
[relation] existing API specialization
[status] definition; actual constructed object or map.
[scope] The local-finiteness argument is explicit in the constructor.
-/
def cartierCycle (D : CartierDivisor X)
    (hLF : LocallyFiniteSupport (cartierCoefficient X D)) : AlgebraicCycle X ℤ where
  toFun := cartierCoefficient X D
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' x _ := hLF x

/-- The constructed cycle has the specified local order coefficient.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] integral-scheme stalkwise implementation
[status] proved; supporting construction or compatibility law.
[scope] Evaluation identity for the actual cycle object.
-/
@[simp] theorem cartierCycle_apply (D : CartierDivisor X)
    (hLF : LocallyFiniteSupport (cartierCoefficient X D)) (x : X) :
    cartierCycle X D hLF x = cartierCoefficient X D x := rfl

/-- The constructed Cartier cycle belongs to the existing Weil-divisor subgroup.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] integral-scheme stalkwise implementation
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/AlgebraicCycle/Basic.lean, AlgebraicCycle.IsWeilDivisor.
[relation] existing API specialization
[status] proved; supporting construction or compatibility law.
[scope] Local finiteness is supplied; codimension support was separately proved.
-/
theorem cartierCycle_isWeilDivisor (D : CartierDivisor X)
    (hLF : LocallyFiniteSupport (cartierCoefficient X D)) :
    AlgebraicCycle.IsWeilDivisor (cartierCycle X D hLF) :=
  cartierCoefficient_support X D

/-- The bundled Weil divisor of an actual Cartier divisor.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] integral-scheme stalkwise implementation
[status] definition; actual constructed object or map.
[scope] Uses the existing AlgebraicCycle.weilDivisors subgroup and retains hLF.
-/
def cartierWeilDivisor (D : CartierDivisor X)
    (hLF : LocallyFiniteSupport (cartierCoefficient X D)) :
    AlgebraicCycle.weilDivisors X ℤ :=
  ⟨cartierCycle X D hLF, cartierCycle_isWeilDivisor X D hLF⟩

/-- The actual additive Cartier-to-Weil homomorphism, conditional on local finiteness.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] integral-scheme stalkwise implementation
[status] definition; actual constructed object or map.
[scope] A family of local-finiteness proofs is an explicit input. This is not yet an identification with a separately constructed quotient sheaf model.
-/
def cartierWeilHom
    (hLF : ∀ D : CartierDivisor X, LocallyFiniteSupport (cartierCoefficient X D)) :
    CartierDivisor X →+ AlgebraicCycle.weilDivisors X ℤ where
  toFun D := cartierWeilDivisor X D (hLF D)
  map_zero' := by
    apply Subtype.ext
    apply Function.locallyFinsuppWithin.ext
    intro x
    exact cartierCoefficient_zero X x
  map_add' D E := by
    apply Subtype.ext
    apply Function.locallyFinsuppWithin.ext
    intro x
    exact cartierCoefficient_add X D E x

/-- The Cartier-to-Weil map agrees with the separately constructed principal Weil divisor.

[source] Stacks02AR
[locator] Definition 111.49.1(8), tag 02AR.
[relation] integral-scheme stalkwise implementation
[source] Stacks0BE3
[locator] Definition 31.27.5, tag 0BE3.
[relation] compatibility
[status] proved; supporting construction or compatibility law.
[scope] Equality is independent of the explicit local-finiteness proof arguments.
-/
theorem cartierWeil_principal (f : X.functionFieldˣ)
    (hC : LocallyFiniteSupport (cartierCoefficient X (principalCartier X f)))
    (hP : LocallyFiniteSupport (orderFunction f)) :
    cartierWeilDivisor X (principalCartier X f) hC = principalWeilDivisor f hP := by
  apply Subtype.ext
  apply Function.locallyFinsuppWithin.ext
  intro x
  exact cartierCoefficient_principal X f x

/-- Cartier-to-Weil is injective when the actual integral local rings are integrally closed.

[source] Stacks0BE8
[locator] Lemma 31.28.6, tag 0BE8, local argument in its proof.
[relation] derived local Cartier-divisor form of the proof
[source] Stacks031T
[locator] Lemma 10.157.6(2), tag 031T.
[relation] normal-domain codimension-one intersection criterion
[status] statement; target proposition defined, no proof supplied.
[scope] Normality is stated as integrally closed stalks together with the module's integral-scheme assumption. This is not claimed to be the literal Pic-to-Cl theorem.
-/
def cartierWeilInjectiveNormalStatement
    (_hNormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hLF : ∀ D : CartierDivisor X, LocallyFiniteSupport (cartierCoefficient X D)) : Prop :=
  Function.Injective (cartierWeilHom X hLF)

/-- On a normal scheme Cartier effectivity is equivalent to nonnegative Weil coefficients.

[source] Stacks031T
[locator] Lemma 10.157.6(2), tag 031T; the local argument in the proof of tag 0BE8.
[relation] derived stalk-regularity criterion from normal-domain intersections
[source] Stacks0BE0
[locator] Section 31.27, paragraph following Definition 31.27.3.
[relation] DVR nonnegative-order criterion
[status] statement; target proposition defined, no proof supplied.
[scope] Normality is essential for the converse and is explicit; actual stalk regularity defines Cartier effectivity.
-/
def cartierEffectivityNormalStatement
    (_hNormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (D : CartierDivisor X) : Prop :=
  IsEffectiveCartier X D ↔ ∀ x : X, 0 ≤ cartierCoefficient X D x

end Toric.CartierWeilStatements

