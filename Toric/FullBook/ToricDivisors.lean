module

public import Toric.FullBook.ToricSupportFunctions
public import Toric.FullBook.WeilDivisors
public import Toric.FullBook.FanSubdivisions
public import Toric.ToricClassStatements
public import Toric.ToricCartierStatements

/-!
# CLS sections 4.1--4.2: geometric toric divisor and Picard statements

The invariant divisors and their classes use actual ray points on the glued
scheme. The Cartier subgroup is the locally principal Weil subgroup from the
book. Integral local equations, support functions, and geometric classes are
kept distinct until their explicitly stated comparison theorems are supplied.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Toric Toric.FanoMirrorStatements Toric.PolytopeSupportStatements
open Toric.FanSchemeStatements Toric.ToricBoundaryStatements Toric.PrincipalDivisorStatements
open Toric.FullBook.WeilDivisors Toric.FullBook.ToricSupportFunctions

namespace Toric.FullBook.ToricDivisors

universe u
variable {n : ℕ} (k : Type u) [Field k] (fan : FiniteRationalFan n)
variable (h : HasColimit (chartDiagram k fan)) (R : RayEnumeration fan)
variable [IsIntegral (gluedFanScheme k fan h)] [IsLocallyNoetherian (gluedFanScheme k fan h)]
local notation "XΣ" => gluedFanScheme k fan h

/-- [source] CLS2011 [locator] invariant divisors in section 4.1.
[relation] the actual additive map from ray coefficients to Weil divisors on the glued scheme.
[status] construction [scope] codimension one of the actual ray points remains an explicit prerequisite. -/
abbrev invariantDivisorMap (hρ : rayCodimensionStatement k fan h R) :
    DivisorCoefficients R →+ Divisor XΣ :=
  Toric.ToricClassStatements.coefficientWeilHom k fan h R hρ

/-- [source] CLS2011 [locator] Proposition 4.1.1.
[relation] the order of the actual rational character at the actual ray point is its lattice pairing.
[status] statement; unproved [scope] openness of the constructed torus immersion is explicit. -/
def characterOrderStatement [IsOpenImmersion (fanTorusInclusion k fan h)] (m : Lattice n) : Prop :=
  characterOrderAtRayStatement k fan h R m

/-- [source] CLS2011 [locator] Proposition 4.1.2.
[relation] the full order function of the actual rational character equals its ray coefficient cycle.
[status] statement; unproved [scope] includes vanishing away from the ray prime divisors. -/
def characterDivisorStatement [IsOpenImmersion (fanTorusInclusion k fan h)] (m : Lattice n) : Prop :=
  characterDivisorFormulaStatement k fan h R m

/-- [source] CLS2011 [locator] the second map in Theorem 4.1.3.
[relation] the actual class of the invariant Weil divisor determined by its coefficients.
[status] construction [scope] uses the common principal-divisor quotient. -/
abbrev invariantClassMap (hρ : rayCodimensionStatement k fan h R)
    (hLF : ∀ f : XΣ.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) :
    DivisorCoefficients R →+ ClassGroup XΣ hLF :=
  Toric.ToricClassStatements.invariantWeilClassMap k fan h R hρ hLF

/-- [source] CLS2011 [locator] Theorem 4.1.3.
[relation] surjectivity, the exact character kernel, and the precise left-injectivity criterion.
[status] statement; unproved [scope] no completeness, projectivity, or no-torus-factor condition is added to the right-exact part. -/
def classSequenceStatement (hρ : rayCodimensionStatement k fan h R)
    (hLF : ∀ f : XΣ.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) : Prop :=
  Function.Surjective (invariantClassMap k fan h R hρ hLF) ∧
    (Toric.ToricClassStatements.principalCoefficientHom R).range =
      (invariantClassMap k fan h R hρ hLF).ker ∧
    (Function.Injective (Toric.ToricClassStatements.principalCoefficientHom R) ↔
      Toric.ToricClassStatements.RaysSpanAmbient R)

/-- [source] CLS2011 [locator] Theorem 4.2.8(a),(c),(d).
[relation] geometric Cartierness of the actual coefficient Weil divisor agrees with integral local equations, also on maximal cones alone.
[status] statement; unproved [scope] geometric Cartierness uses the literal locally principal Weil subgroup, not the equation predicate itself. -/
def cartierCriterionStatement (hρ : rayCodimensionStatement k fan h R)
    (a : DivisorCoefficients R) : Prop :=
  (WeilDivisors.IsCartier XΣ (invariantDivisorMap k fan h R hρ a) ↔
    a ∈ cartierCoefficients fan R) ∧
  (a ∈ cartierCoefficients fan R ↔
    ∀ C, IsMaximalCone fan C → (localEquationSet R a C).Nonempty)

/-- [source] CLS2011 [locator] Theorem 4.2.8(b).
[relation] principal equations on each actual affine chart express the same geometric Cartier criterion.
[status] statement; unproved [scope] chartwise equality is tested on the actual scheme point images. -/
def chartwisePrincipalStatement (hρ : rayCodimensionStatement k fan h R)
    (a : DivisorCoefficients R) : Prop :=
  WeilDivisors.IsCartier XΣ (invariantDivisorMap k fan h R hρ a) ↔
    ∀ C : ConeIndex fan, ∃ f : XΣ.functionFieldˣ,
      ∀ x : (chartDiagram k fan).obj C,
        (invariantDivisorMap k fan h R hρ a).val (chartInclusion k fan h C x) =
          Scheme.ord (f : XΣ.functionField) (chartInclusion k fan h C x)

/-- [source] CLS2011 [locator] Theorem 4.2.1.
[relation] the exact Cartier coefficient sequence with a class map fixed by the actual geometric divisor classes.
[status] statement; unproved [scope] neither the quotient map nor its desired kernel is supplied as data. -/
def picardSequenceStatement (hρ : rayCodimensionStatement k fan h R)
    (hLF : ∀ f : XΣ.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) : Prop :=
  ∃ q : cartierCoefficients fan R →+ WeilDivisors.PicardGroup XΣ hLF,
    Function.Surjective q ∧ (principalCartierMap fan R).range = q.ker ∧
    (∀ a, picardToClass XΣ hLF (q a) = invariantClassMap k fan h R hρ hLF a.val) ∧
    (Function.Injective (principalCartierMap fan R) ↔ Toric.ToricClassStatements.RaysSpanAmbient R)

/-- [source] CLS2011 [locator] the Picard quotient in Theorem 4.2.1.
[relation] the explicit coefficient quotient agrees with the actual divisor-defined Picard group over the Weil class group.
[status] statement; unproved [scope] compatibility with the geometric invariant class map fixes the intended comparison. -/
def picardComparisonStatement (hρ : rayCodimensionStatement k fan h R)
    (hLF : ∀ f : XΣ.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) : Prop :=
  ∃ e : CartierCoefficientClass fan R ≃+ WeilDivisors.PicardGroup XΣ hLF,
    ∀ a : cartierCoefficients fan R,
      picardToClass XΣ hLF (e ((QuotientAddGroup.mk' (principalCartierMap fan R).range) a)) =
        invariantClassMap k fan h R hρ hLF a.val

/-- [source] CLS2011 [locator] Proposition 4.2.2.
[relation] a one-maximal-cone fan has principal invariant Cartier coefficients and trivial actual Picard group.
[status] statement; unproved [scope] the single affine cone is specified inside the actual fan. -/
def affinePicardStatement
    (hLF : ∀ f : XΣ.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) : Prop :=
  (∃ C ∈ fan.cones, ∀ D ∈ fan.cones, D ≤ C) →
    (∀ a : cartierCoefficients fan R, ∃ m : Lattice n,
      a.val = Toric.ToricClassStatements.principalCoefficientHom R m) ∧
    Subsingleton (WeilDivisors.PicardGroup XΣ hLF)

/-- [source] CLS2011 [locator] Proposition 4.2.5.
[relation] the actual Picard group is free abelian when a cone is full-dimensional.
[status] statement; unproved [scope] the conclusion is Module.Free over Z, not only absence of torsion. -/
def freePicardStatement
    (hLF : ∀ f : XΣ.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) : Prop :=
  (∃ C ∈ fan.cones, Toric.ConeFaceStatements.coneDimension C = n) →
    Module.Free ℤ (WeilDivisors.PicardGroup XΣ hLF)

/-- [source] CLS2011 [locator] Proposition 4.2.6.
[relation] all Weil divisors are Cartier exactly when the canonical Picard-to-class map is bijective, and exactly when the fan is smooth.
[status] statement; unproved [scope] the canonical class map and geometric locally principal predicate are used. -/
def smoothFactorialStatement
    (hLF : ∀ f : XΣ.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) : Prop :=
  ((∀ D : Divisor XΣ, WeilDivisors.IsCartier XΣ D) ↔
    Function.Bijective (picardToClass XΣ hLF)) ∧
  ((∀ D : Divisor XΣ, WeilDivisors.IsCartier XΣ D) ↔ FanoMirrorStatements.IsSmooth fan)

/-- [source] CLS2011 [locator] Proposition 4.2.7(c).
[relation] every cone is generated by a linearly independent lattice family.
[status] definition [scope] the zero cone is allowed and simpliciality is independent of a ray enumeration. -/
def IsSimplicial : Prop := ∀ C ∈ fan.cones, FanSubdivisions.IsSimplicial C

/-- [source] CLS2011 [locator] Q-Cartier divisors following Proposition 4.2.7.
[relation] a positive integer multiple of the actual Weil divisor is locally principal.
[status] definition [scope] the multiple is positive, excluding the trivial zero multiple. -/
def IsQCartier (D : Divisor XΣ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ WeilDivisors.IsCartier XΣ (q • D)

/-- [source] CLS2011 [locator] Proposition 4.2.7(a)--(c).
[relation] Q-factoriality, finite Picard index in the actual class group, and simpliciality are equivalent.
[status] statement; unproved [scope] finite index is expressed by a genuinely finite quotient group, not a possibly-zero numeric index. -/
def simplicialQFactorialStatement
    (hLF : ∀ f : XΣ.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) : Prop :=
  ((∀ D : Divisor XΣ, IsQCartier k fan h D) ↔
    Finite (ClassGroup XΣ hLF ⧸ (picardToClass XΣ hLF).range)) ∧
  ((∀ D : Divisor XΣ, IsQCartier k fan h D) ↔ IsSimplicial fan)

end Toric.FullBook.ToricDivisors
