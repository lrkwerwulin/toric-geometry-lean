module
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic

/-!
# Principal Weil divisors using actual function fields and orders

Every rational function below is a unit of the actual Mathlib function field.
Thus the junk value of `Scheme.ord` at the zero rational function is never used.
The support is automatically in codimension one, whereas local finiteness is
an explicit statement target. The constructed cycle and Weil divisor retain
their local-finiteness proof parameter; no existence axiom is introduced.

The geometric sources are the Stacks Project, tags 02RJ, 02RL, 0BE3 and 02RP.
No normality hypothesis is needed to define orders or principal Weil divisors.
Interpreting nonnegative order as membership in a local ring requires an
additional discrete-valuation-ring hypothesis, as explained in tag 0BE0.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Toric.PrincipalDivisorStatements

universe u
variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- The actual order function of a nonzero rational function at all scheme points.

[source] Stacks02RJ
[locator] Definition 31.27.3, tag 02RJ.
[relation] implementation using generic points of prime divisors
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/OrderOfVanishing.lean, AlgebraicGeometry.Scheme.ord.
[relation] existing definition reuse
[status] definition; actual integer-valued function.
[scope] The source defines order at prime divisors. Mathlib extends it by zero away from codimension one; the function argument is a unit, so it is nonzero.
-/
def orderFunction (f : X.functionFieldˣ) : X → ℤ :=
  Scheme.ord (f : X.functionField)

/-- Local finiteness of the support of the actual order function.

[source] Stacks02RL
[locator] Lemma 31.27.4, tag 02RL, second locally finite collection.
[relation] restatement using generic points and Mathlib's locally finite support predicate
[source] Mathlib401d
[locator] Mathlib/Topology/LocallyFinsupp.lean, LocallyFiniteSupport.
[relation] existing predicate reuse
[status] statement; target proposition defined, no proof supplied.
[scope] Assumes precisely a locally Noetherian integral scheme and a nonzero rational function. No global quasicompactness or normality is imposed.
-/
def orderLocallyFiniteSupportStatement (f : X.functionFieldˣ) : Prop :=
  LocallyFiniteSupport (orderFunction f)

/-- The order function is supported at points of codimension one.

[source] Stacks02RJ
[locator] Definition 31.27.3, tag 02RJ.
[relation] auxiliary verification of the generic-point representation
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/OrderOfVanishing.lean, AlgebraicGeometry.Scheme.ord_eq_zero_of_coheight_neq_one.
[relation] existing theorem specialization
[status] proved; support condition for the constructed cycle.
[scope] This establishes only codimension support, not local finiteness.
-/
theorem orderFunction_support (f : X.functionFieldˣ) :
    Function.support (orderFunction f) ⊆ {x : X | Order.coheight x = 1} := by
  intro x hx
  by_contra h
  exact hx (Scheme.ord_eq_zero_of_coheight_neq_one h (f : X.functionField))

/-- The actual principal cycle, conditional only on the separately stated support theorem.

[source] Stacks0BE3
[locator] Definition 31.27.5, tag 0BE3, with local finiteness supplied by tag 02RL.
[relation] implementation using the existing algebraic-cycle type
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/AlgebraicCycle/Basic.lean, AlgebraicGeometry.AlgebraicCycle; Mathlib/Topology/LocallyFinsupp.lean, Function.locallyFinsuppWithin.
[relation] existing type and constructor reuse
[status] definition; actual algebraic cycle with integer coefficients.
[scope] The explicit hLF argument is not inferred from a new axiom or hidden in an unrelated structure.
-/
def principalCycle (f : X.functionFieldˣ)
    (hLF : LocallyFiniteSupport (orderFunction f)) : AlgebraicCycle X ℤ where
  toFun := orderFunction f
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' x _ := hLF x

/-- Coefficients of the constructed cycle are exactly the original order function.

[source] Stacks0BE3
[locator] Definition 31.27.5, tag 0BE3.
[relation] construction identity
[status] proved; definitional equality.
[scope] The value is attached to the generic point representing a prime divisor and is zero at all other points.
-/
@[simp] theorem principalCycle_apply (f : X.functionFieldˣ)
    (hLF : LocallyFiniteSupport (orderFunction f)) (x : X) :
    principalCycle f hLF x = orderFunction f x := rfl

/-- The constructed principal cycle is a Weil divisor in Mathlib's actual predicate.

[source] Stacks0BE3
[locator] Definition 31.27.5, tag 0BE3; Definition 31.27.2(2), tag 0BE2.
[relation] construction verification
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/AlgebraicCycle/Basic.lean, AlgebraicGeometry.AlgebraicCycle.IsWeilDivisor.
[relation] existing predicate reuse
[status] proved; codimension-one support of the actual cycle.
[scope] Local finiteness is already supplied as hLF; the Weil support property is then proved from orderFunction_support.
-/
theorem principalCycle_isWeilDivisor (f : X.functionFieldˣ)
    (hLF : LocallyFiniteSupport (orderFunction f)) :
    AlgebraicCycle.IsWeilDivisor (principalCycle f hLF) :=
  orderFunction_support f

/-- The principal divisor as an element of Mathlib's Weil-divisor subgroup.

[source] Stacks0BE3
[locator] Definition 31.27.5, tag 0BE3.
[relation] bundled implementation
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/AlgebraicCycle/Basic.lean, AlgebraicGeometry.AlgebraicCycle.weilDivisors.
[relation] existing subgroup reuse
[status] definition; actual Weil divisor.
[scope] No Cartier divisor, invertible sheaf or toric boundary identification is assumed here.
-/
def principalWeilDivisor (f : X.functionFieldˣ)
    (hLF : LocallyFiniteSupport (orderFunction f)) : AlgebraicCycle.weilDivisors X ℤ :=
  ⟨principalCycle f hLF, principalCycle_isWeilDivisor f hLF⟩

/-- Multiplication of nonzero rational functions adds their order functions.

[source] Stacks02RP
[locator] Lemma 31.27.6, tag 02RP; its pointwise argument follows Definition 31.27.3 in tag 0BE0.
[relation] pointwise form of the principal-divisor homomorphism law
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/OrderOfVanishing.lean, AlgebraicGeometry.Scheme.ord_mul.
[relation] existing theorem specialization
[status] proved; construction law needed for the divisor homomorphism.
[scope] Nonzero hypotheses are supplied by the unit type.
-/
theorem orderFunction_mul (f g : X.functionFieldˣ) :
    orderFunction (f * g) = orderFunction f + orderFunction g := by
  funext x
  exact Scheme.ord_mul f.ne_zero g.ne_zero

/-- The unit rational function has zero order at every point.

[source] Stacks02RJ
[locator] Definition 31.27.3, tag 02RJ, together with the order of a local unit.
[relation] auxiliary identity for the divisor homomorphism
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/OrderOfVanishing.lean, AlgebraicGeometry.Scheme.ord and AlgebraicGeometry.Scheme.ordHom.
[relation] specialization of the monoid-homomorphism unit law
[status] proved; construction law.
[scope] This refers to the multiplicative identity, not the zero rational function.
-/
theorem orderFunction_one : orderFunction (1 : X.functionFieldˣ) = 0 := by
  funext x
  change Scheme.ord (1 : X.functionField) x = 0
  by_cases hx : Order.coheight x = 1
  · rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hx]
    simp
  · exact Scheme.ord_eq_zero_of_coheight_neq_one hx 1

/-- The actual homomorphism from rational-function units to Weil divisors.

[source] Stacks02RP
[locator] Lemma 31.27.6, tag 02RP; displayed exact complex (31.27.7.1), tag 0BE0.
[relation] bundled implementation of the principal-divisor map
[status] definition; actual group homomorphism with proved unit and multiplication laws.
[scope] A family of explicit local-finiteness proofs remains an input. Multiplicative is only a type tag on the additive Weil-divisor group.
-/
def principalDivisorHom
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) :
    X.functionFieldˣ →* Multiplicative (AlgebraicCycle.weilDivisors X ℤ) where
  toFun f := Multiplicative.ofAdd (principalWeilDivisor f (hLF f))
  map_one' := by
    change principalWeilDivisor (1 : X.functionFieldˣ) (hLF 1) = 0
    apply Subtype.ext
    ext x
    exact congrFun orderFunction_one x
  map_mul' f g := by
    change principalWeilDivisor (f * g) (hLF (f * g)) =
      principalWeilDivisor f (hLF f) + principalWeilDivisor g (hLF g)
    apply Subtype.ext
    ext x
    exact congrFun (orderFunction_mul f g) x

/-- A regular unit on a nonempty open gives a unit of the actual function field.

[source] Stacks02RJ
[locator] Definition 31.27.3, tag 02RJ, and its local-ring interpretation.
[relation] auxiliary map for testing vanishing on an open set
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/FunctionField.lean, AlgebraicGeometry.Scheme.germToFunctionField.
[relation] existing map applied to units
[status] definition; actual map on units.
[scope] The nonempty-open hypothesis is needed for the germ at the generic point.
-/
def rationalUnitOfRegularUnit (U : X.Opens) [Nonempty U] (s : (Γ(X, U))ˣ) :
    X.functionFieldˣ :=
  Units.map (X.germToFunctionField U).hom.toMonoidHom s

/-- A regular invertible local section has zero order throughout its open domain.

[source] Stacks02RL
[locator] Proof of Lemma 31.27.4, tag 02RL, choosing an open on which the rational function is a unit.
[relation] local ingredient in the support argument
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/OrderOfVanishing.lean, AlgebraicGeometry.Scheme.ord_of_isUnit.
[relation] existing theorem specialization
[status] proved; compatibility with regular units.
[scope] No DVR or normality assumption is needed for this direction.
-/
theorem orderFunction_regularUnit_zero (U : X.Opens) [Nonempty U]
    (s : (Γ(X, U))ˣ) (x : X) (hx : x ∈ U) :
    orderFunction (rationalUnitOfRegularUnit U s) x = 0 := by
  exact Scheme.ord_of_isUnit s.isUnit hx

/-- The nonzero order coefficients form a finite set on a quasicompact scheme.

[source] Stacks0BE0
[locator] Opening paragraph of Section 31.27, tag 0BE0, and Lemma 31.27.4, tag 02RL.
[relation] quasicompact consequence of local finiteness
[status] statement; target proposition defined, no proof supplied.
[scope] CompactSpace uses the scheme's Zariski topology. This does not assert analytic compactness or properness.
-/
def orderFiniteSupportStatement [CompactSpace X] (f : X.functionFieldˣ) : Prop :=
  (Function.support (orderFunction f)).Finite

/-- Nonnegative order characterizes membership in a codimension-one DVR.

[source] Stacks0BE0
[locator] Paragraph following Definition 31.27.3 in Section 31.27, tag 0BE0.
[relation] local valuation criterion with the explicitly required DVR hypothesis
[status] statement; target proposition defined, no proof supplied.
[scope] The DVR assumption is essential for the converse. The fixed field embedding is Mathlib's stalk-to-function-field algebra map.
-/
def nonnegativeOrderCriterionStatement (x : X) (_hx : Order.coheight x = 1)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] (f : X.functionFieldˣ) : Prop :=
  0 ≤ orderFunction f x ↔
    ∃ a : X.presheaf.stalk x,
      algebraMap (X.presheaf.stalk x) X.functionField a = (f : X.functionField)

end Toric.PrincipalDivisorStatements
