module

public import Toric.FullBook.PrimitiveNumericalRelations
public import Toric.FullBook.ToricNumericalCriteria

/-! # Primitive-collection support-function criteria for the original Cartier divisors -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements
open Toric.PolytopeSupportStatements Toric.ToricCartierStatements Toric.ToricBoundaryStatements
open scoped BigOperators Classical

namespace Toric.FullBook.PrimitiveSupportCriteria

variable {n : ℕ} (fan : FiniteRationalFan n) (R : RayEnumeration fan)
variable (a : DivisorCoefficients R) (d : LocalCartierData fan R a)

/-- [source] CLS2011 [locator] phi_D in Theorem 6.4.9.
[relation] the ORIGINAL actual chosen support function evaluated at an original ambient vector in the ORIGINAL fan support.
[status] construction [scope] zero outside support is only a total-function convention. Every primitive test below explicitly requires ALL tested vectors to lie in the original support; no source value is taken outside its domain. -/
def supportValue (x : RealSpace n) : ℝ :=
  if hx : x ∈ fanSupport fan then chosenSupportFunction d ⟨x, hx⟩ else 0

/-- [source] CLS2011 [locator] evaluation of phi_D on its original domain in 6.4.9.
[relation] the totalized actual support value agrees EXACTLY with the ORIGINAL actual support function at EVERY original support point.
[status] proved [scope] the outside-domain convention does not alter any original function value. -/
theorem supportValue_on_support (x : fanSupport fan) :
    supportValue fan R a d x.val = chosenSupportFunction d x := by
  simp only [supportValue, dite_eq_left x.property]

/-- [source] CLS2011 [locator] nonstrict primitive-collection inequality in Theorem 6.4.9(a).
[relation] for EVERY ORIGINAL primitive collection, phi of the sum of its ORIGINAL primitive generators is at least the sum of the ORIGINAL ray values.
[status] definition [scope] every original ray value and original sum are required to be in actual support. Uses the book upper-concave sign and actual integer local Cartier parts, without substituting geometric nefness as a definition. -/
def NonnegativeCondition : Prop :=
  ∀ P : Finset (Fin R.count), CoxRing.IsPrimitiveCollection R P →
    realize (PrimitiveRelations.raySum fan R P) ∈ fanSupport fan ∧
    (∀ ρ ∈ P, realize (R.vector ρ) ∈ fanSupport fan) ∧
    (∑ ρ ∈ P, supportValue fan R a d (realize (R.vector ρ))) ≤
      supportValue fan R a d (realize (PrimitiveRelations.raySum fan R P))

/-- [source] CLS2011 [locator] strict primitive-collection inequality in Theorem 6.4.9(b).
[relation] for EVERY ORIGINAL primitive collection, phi of the sum of its ORIGINAL primitive generators is STRICTLY greater than the sum of the ORIGINAL ray values.
[status] definition [scope] all tested points are explicitly in original support. The strict sign is the source sign, not its negative; ampleness is independently defined by actual projective embeddings. -/
def PositiveCondition : Prop :=
  ∀ P : Finset (Fin R.count), CoxRing.IsPrimitiveCollection R P →
    realize (PrimitiveRelations.raySum fan R P) ∈ fanSupport fan ∧
    (∀ ρ ∈ P, realize (R.vector ρ) ∈ fanSupport fan) ∧
    (∑ ρ ∈ P, supportValue fan R a d (realize (R.vector ρ))) <
      supportValue fan R a d (realize (PrimitiveRelations.raySum fan R P))

variable (h : HasColimit (chartDiagram ℂ fan)) (G : ToricAmbientVarieties.Geometry fan h)
variable [IsIntegral (gluedFanScheme ℂ fan h)]
variable [IsIntegral (ToricAmbientVarieties.ambient fan h G).scheme]
variable [IsOpenImmersion (fanTorusInclusion ℂ fan h)]
variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G))

/-- [source] CLS2011 [locator] the ORIGINAL invariant Cartier divisor with phi_D in Theorem 6.4.9.
[relation] assemble the ORIGINAL actual Cartier divisor from its ORIGINAL local integral character equations and original chart cover.
[status] construction conditional on actual overlap-unit compatibility [scope] native toricCartier_represents proves the precise original character equations. Compatibility existence is concluded in fullStatement. -/
def divisor (hu : localEquationsUnitOnOverlapStatement ℂ fan h R a d G.charts) :
    Toric.CartierDivisorStatements.CartierDivisor (gluedFanScheme ℂ fan h) :=
  toricCartierDivisor ℂ fan h R a d G.charts G.cover hu

/-- [source] CLS2011 [locator] BOTH (a),(b) of Theorem 6.4.9 for the ORIGINAL invariant Cartier representative.
[relation] actual ALL-curve geometric nefness is equivalent to the independent original nonstrict primitive test, and actual projective-embedding ampleness is equivalent to its strict version.
[status] statement; unproved [scope] the divisor is the ORIGINAL actual Cartier assembly with fixed local equations, not an unrelated coefficient class or a divisor defined by these criteria. -/
def criteria (hu : localEquationsUnitOnOverlapStatement ℂ fan h R a d G.charts) : Prop :=
  (NefDivisors.IsNef (ToricAmbientVarieties.ambient fan h G) K (divisor fan R a d h G hu) ↔
    NonnegativeCondition fan R a d) ∧
  (VeryAmple.IsAmpleDivisor (gluedFanScheme ℂ fan h) (gluedStructureMap ℂ fan h)
      (divisor fan R a d h G hu) ↔ PositiveCondition fan R a d)

/-- [source] CLS2011 [locator] Theorem 6.4.9 on the ORIGINAL projective simplicial fan.
[relation] for ALL original invariant Cartier coefficient/local-character data, actual overlap compatibility exists and BOTH original geometric primitive-collection criteria hold.
[status] statement; unproved [scope] original projectivity and simpliciality are retained. The source support function applies to invariant Cartier representatives; no arbitrary Cartier divisor without a supplied invariant representative is assigned a fictitious support function. -/
def fullStatement : Prop := ToricDivisors.IsSimplicial fan →
  ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ fan h) →
    ∀ (a : DivisorCoefficients R) (d : LocalCartierData fan R a),
      ∃ hu : localEquationsUnitOnOverlapStatement ℂ fan h R a d G.charts,
        criteria fan R a d h G K hu

/-- [source] CLS2011 [locator] original-fan form of BOTH primitive-support criteria of 6.4.9.
[relation] the ORIGINAL fan/ray input supplies actual geometry and its original numerical context satisfying both primitive inequalities versus actual nef/ample criteria on all original invariant Cartier representatives.
[status] statement; unproved [scope] original chart, torus-open, integral and actual compatibility data are conclusions, not desired input certificates. Arbitrary-Cartier-to-invariant representative lifting remains separately required if using the theorem on another representative. -/
def originalInputStatement : Prop := ∃ h : HasColimit (chartDiagram ℂ fan),
  ∃ G : ToricAmbientVarieties.Geometry fan h,
    letI : IsIntegral (gluedFanScheme ℂ fan h) := G.integralNormal.1
    letI : IsIntegral (ToricAmbientVarieties.ambient fan h G).scheme :=
      (ToricAmbientVarieties.ambient fan h G).integral
    letI : IsOpenImmersion (fanTorusInclusion ℂ fan h) := G.torusOpen
    ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G),
      fullStatement fan R h G K

end Toric.FullBook.PrimitiveSupportCriteria
