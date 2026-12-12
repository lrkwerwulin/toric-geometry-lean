module

public import Toric.FullBook.QuinticHomogenization
public import Toric.FullBook.DiagonalGIT
public import Toric.CLS.Chapter02.SimplexQuotient

/-! # The specified finite projective action and Cox group of the quintic example -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric Toric.CLS.Chapter02
open Toric.CLS.Chapter02.Polytopes
open Toric.FullBook.QuinticLattices Toric.FullBook.QuinticClassGroup

namespace Toric.FullBook.QuinticGroupAction

/-- [source] CLS2011 [locator] G in Exercise 5.4.7(d).
[relation] the actual complex-unit characters of the specified coefficient cokernel.
[status] construction [scope] this group includes the scalar torus and is not the order-125 projective group. -/
abbrev CoxGroup := DiagonalGIT.DiagonalGroup ClassGroup

/-- [source] CLS2011 [locator] G inside (C*)^5, Exercise 5.4.7(d).
[relation] evaluate each character at the five actual variable classes.
[status] construction [scope] fixes the coordinate embedding before asserting its image. -/
def coxCoordinates : CoxGroup →* Torus ℂ 5 where
  toFun g i := g (Multiplicative.ofAdd (QuinticHomogenization.weight i))
  map_one' := rfl
  map_mul' _ _ := rfl

/-- [source] CLS2011 [locator] explicit form of G in Exercise 5.4.7(d).
[relation] the character-coordinate image is exactly scalar times determinant-one fifth-root tuples.
[status] statement; unproved [scope] both the embedding's injectivity and the literal image description are asserted. -/
def coxGroupShapeStatement : Prop :=
  Function.Injective coxCoordinates ∧ ∀ z : Torus ℂ 5,
    (∃ g : CoxGroup, coxCoordinates g = z) ↔
      ∃ a : ℂˣ, ∃ w : Torus ℂ 5,
        (∀ i, w i ^ 5 = 1) ∧ (∏ i, w i) = 1 ∧ ∀ i, z i = a * w i

/-- [source] CLS2011 [locator] finite action on P^4, Exercise 5.4.7(e).
[relation] reuse the actual normalized diagonal group, with multiplier one on the zeroth coordinate.
[status] construction [scope] the remaining four multipliers are fifth roots and have product one. -/
abbrev FiniteGroup := SimplexQuotient.simplexQuotientGroup 4

/-- [source] CLS2011 [locator] the group of order 125 in Example 5.4.10.
[relation] the actual normalized group has order 125 and is isomorphic to the actual quotient M/M_1.
[status] statement; unproved [scope] no canonical primitive fifth root is chosen for the isomorphism. -/
def finiteGroupStatement : Prop :=
  Nat.card FiniteGroup = 125 ∧ Nonempty (FiniteGroup ≃* Multiplicative LatticeQuotient)

/-- [source] CLS2011 [locator] G is C* plus M/M_1 in Exercise 5.4.7(d).
[relation] the actual Cox character group splits as a scalar torus and the specified finite group.
[status] statement; unproved [scope] source and target groups are fixed independently. -/
def coxGroupSplittingStatement : Prop := Nonempty (CoxGroup ≃* (ℂˣ × FiniteGroup))

/-- [source] CLS2011 [locator] explicit projective action requested in Exercise 5.4.7(e).
[relation] [x_0:x_1:...:x_4] maps to [x_0:g_1*x_1:...:g_4*x_4].
[status] construction [scope] this is the already specified projectivization function. -/
abbrev act (g : FiniteGroup) (p : ProjectivePoint 5) : ProjectivePoint 5 :=
  SimplexQuotient.simplexQuotientAction 4 g p

/-- [source] CLS2011 [locator] finite projective group in Example 5.4.10 and Exercise 5.4.7(e).
[relation] the specified function obeys the group-action laws and is faithful.
[status] statement; unproved [scope] quantifies over all projective points, not just the dense torus. -/
def actionStatement : Prop := SimplexQuotient.simplexQuotientActionStatement 4

/-- [source] CLS2011 [locator] six lattice points of P^circ in Example 5.4.10.
[relation] the existing simplex quotient configuration puts the five u_i first and the origin last.
[status] construction [scope] coordinates match the power-product quotient map. -/
abbrev configuration : Fin 6 → Lattice 4 := SimplexQuotient.polarSimplexConfiguration 4

/-- [source] CLS2011 [locator] quotient map for Example 5.4.10.
[relation] the actual projectivization of [x_0^5:...:x_4^5:x_0...x_4].
[status] construction [scope] uses the existing proved nonzero-vector construction. -/
abbrev quotientMap : ProjectivePoint 5 → ProjectivePoint 6 := SimplexQuotient.powerProductMap 4

/-- [source] CLS2011 [locator] six-point projective realization of X_(P^circ).
[relation] the exact six-point configuration enumerates all lattice points of the independently defined polar.
[status] statement; unproved [scope] connects the reused quotient construction to this example's actual polytope. -/
def configurationStatement : Prop :=
  (∀ i : Fin 5, configuration (i.castAdd 1) = u i) ∧
  configuration (Fin.last 5) = 0 ∧
  Set.range configuration = LatticePoints QuinticPolytopes.dual

/-- [source] CLS2011 [locator] X_(P^circ)=P^4/(M/M_1), Example 5.4.10 and Exercise 5.4.7(e).
[relation] the specified power-product map is a surjective regular map with exactly the specified finite-group orbits as fibers.
[status] statement; unproved [scope] the actual projective monomial closure is the target; categorical and fan-scheme comparisons remain separate. -/
def finiteQuotientStatement : Prop := SimplexQuotient.polarSimplexFiniteQuotientStatement 4

/-- [source] CLS2011 [locator] homogeneous coordinate ring of the finite quotient in Example 5.4.10.
[relation] the specified power-product pullback has its literal binomial kernel and determinant-one fifth-root invariant image.
[status] statement; unproved [scope] uses the full homogeneous root group, not its normalized projective quotient. -/
def invariantAlgebraStatement : Prop := SimplexQuotient.powerProductInvariantAlgebraStatement 4

end Toric.FullBook.QuinticGroupAction
