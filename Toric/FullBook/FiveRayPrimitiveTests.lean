module

public import Toric.FullBook.FiveRayCartier

/-! # The TWO literal primitive-support inequalities of CLS Example 6.4.12 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements
open Toric.PolytopeSupportStatements Toric.ToricCartierStatements
open Toric.ToricBoundaryStatements
open Toric.CartierDivisorStatements
open scoped Classical

namespace Toric.FullBook.FiveRayPrimitiveTests

variable (A : FiveRayFans.Data 0) (a : DivisorCoefficients A.rays)
variable (d : LocalCartierData A.fan A.rays a)

/-- [source] CLS2011 [locator] the two primitive sums in Example6.4.12.
[relation] ALL five original rays and BOTH original tested sums belong to the ACTUAL original fan support.
[status] definition [scope] no totalized support-function value outside its original domain is silently tested. -/
def SupportDomain : Prop :=
  (∀ i : Fin 5, realize (FiveRayFans.ray i) ∈ fanSupport A.fan) ∧
  realize (FiveRayFans.ray 1 + FiveRayFans.ray 3) ∈ fanSupport A.fan ∧
  realize (FiveRayFans.ray 0 + FiveRayFans.ray 2 + FiveRayFans.ray 4) ∈ fanSupport A.fan

/-- [source] CLS2011 [locator] phi_D in the TWO inequalities of Example6.4.12.
[relation] the SAME original actual native local-Cartier support value at an original real lattice point.
[status] construction [scope] SupportDomain explicitly retains every original point in the fan support. -/
def value (u : Lattice 3) : ℝ := PrimitiveSupportCriteria.supportValue A.fan A.rays a d (realize u)

/-- [source] CLS2011 [locator] BOTH nonstrict displayed inequalities in Example6.4.12.
[relation] phi(u1+u3)>=phi(u1)+phi(u3) AND phi(u0+u2+u4)>=phi(u0)+phi(u2)+phi(u4), on their original actual domains.
[status] definition [scope] literal original support functions, sums and signs; not a definition of geometric nefness. -/
def TwoNonnegative : Prop := SupportDomain A ∧
  value A a d (FiveRayFans.ray 1) + value A a d (FiveRayFans.ray 3) ≤
    value A a d (FiveRayFans.ray 1 + FiveRayFans.ray 3) ∧
  value A a d (FiveRayFans.ray 0) + value A a d (FiveRayFans.ray 2) + value A a d (FiveRayFans.ray 4) ≤
    value A a d (FiveRayFans.ray 0 + FiveRayFans.ray 2 + FiveRayFans.ray 4)

/-- [source] CLS2011 [locator] the strict versions for ampleness in Example6.4.12.
[relation] BOTH exact original primitive-support inequalities are STRICT, with all tested original points in actual support.
[status] definition [scope] actual projective-embedding ampleness remains independently defined. -/
def TwoPositive : Prop := SupportDomain A ∧
  value A a d (FiveRayFans.ray 1) + value A a d (FiveRayFans.ray 3) <
    value A a d (FiveRayFans.ray 1 + FiveRayFans.ray 3) ∧
  value A a d (FiveRayFans.ray 0) + value A a d (FiveRayFans.ray 2) + value A a d (FiveRayFans.ray 4) <
    value A a d (FiveRayFans.ray 0 + FiveRayFans.ray 2 + FiveRayFans.ray 4)

/-- [source] CLS2011 [locator] the ONLY two primitive collections in Examples6.4.8,6.4.12.
[relation] native tests over ALL actual original primitive collections are equivalent to the TWO explicit original tests, in both strictness versions.
[status] statement; unproved [scope] actual original primitive classification/completeness are concluded in fullStatement, not replaced by two freely supplied predicates. -/
def reductionStatement : Prop :=
  (PrimitiveSupportCriteria.NonnegativeCondition A.fan A.rays a d ↔ TwoNonnegative A a d) ∧
  (PrimitiveSupportCriteria.PositiveCondition A.fan A.rays a d ↔ TwoPositive A a d)

variable (h : HasColimit (chartDiagram ℂ A.fan)) (G : ToricAmbientVarieties.Geometry A.fan h)
variable [IsIntegral (gluedFanScheme ℂ A.fan h)]
variable [IsIntegral (ToricAmbientVarieties.ambient A.fan h G).scheme]
variable [IsOpenImmersion (fanTorusInclusion ℂ A.fan h)]
variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient A.fan h G))

/-- [source] CLS2011 [locator] actual nefness/ampleness iff the TWO original tests in Example6.4.12.
[relation] the SAME original ACTUAL Cartier assembly is all-curve nef iff both original nonstrict tests, and geometrically ample iff both original strict tests.
[status] statement; unproved [scope] original local equations/actual overlap and original scheme are retained. No divisor is defined by its desired numerical values. -/
def criteria (hu : localEquationsUnitOnOverlapStatement ℂ A.fan h A.rays a d G.charts) : Prop :=
  (NefDivisors.IsNef (ToricAmbientVarieties.ambient A.fan h G) K
    (PrimitiveSupportCriteria.divisor A.fan A.rays a d h G hu) ↔ TwoNonnegative A a d) ∧
  (VeryAmple.IsAmpleDivisor (gluedFanScheme ℂ A.fan h) (gluedStructureMap ℂ A.fan h)
    (PrimitiveSupportCriteria.divisor A.fan A.rays a d h G hu) ↔ TwoPositive A a d)

/-- [source] CLS2011 [locator] the unqualified Cartier-divisor criteria in Example6.4.12, using the invariant representative of Theorem4.2.1.
[relation] EVERY original Cartier divisor has an actual native invariant representative in the SAME principal-Cartier quotient class; EVERY such representative gives BOTH original geometric nef/ample criteria.
[status] statement; unproved [scope] support functions belong to the actual invariant representatives, not fictitious local equations on arbitrary non-invariant divisors. Both representative existence and all-representative invariance are conclusions. -/
def allCartierCriteria : Prop :=
  (∀ D : CartierDivisor (gluedFanScheme ℂ A.fan h),
    ∃ a : DivisorCoefficients A.rays, ∃ d : LocalCartierData A.fan A.rays a,
      ∃ hu : localEquationsUnitOnOverlapStatement ℂ A.fan h A.rays a d G.charts,
        cartierClassMap _ D = cartierClassMap _ (PrimitiveSupportCriteria.divisor A.fan A.rays a d h G hu)) ∧
  ∀ (D : CartierDivisor (gluedFanScheme ℂ A.fan h)) (a : DivisorCoefficients A.rays)
    (d : LocalCartierData A.fan A.rays a)
    (hu : localEquationsUnitOnOverlapStatement ℂ A.fan h A.rays a d G.charts),
    cartierClassMap _ D = cartierClassMap _ (PrimitiveSupportCriteria.divisor A.fan A.rays a d h G hu) →
    (NefDivisors.IsNef (ToricAmbientVarieties.ambient A.fan h G) K D ↔ TwoNonnegative A a d) ∧
    (VeryAmple.IsAmpleDivisor (gluedFanScheme ℂ A.fan h) (gluedStructureMap ℂ A.fan h) D ↔
      TwoPositive A a d)

/-- [source] CLS2011 [locator] all original TWO-test assertions of Examples6.4.8,6.4.12.
[relation] original actual Cartier/Picard representatives and actual original primitive classification exist; EVERY original invariant Cartier datum has actual overlap compatibility, both native test reductions and BOTH literal geometric criteria.
[status] statement; unproved [scope] no projectivity/classification/group/overlap certificate is demanded as input to the original closed statement. -/
def fullStatement : Prop := FiveRayCartier.fullStatement A h G K ∧
  FiveRayFans.primitiveClassificationStatement A ∧ allCartierCriteria A h G K ∧
  ∀ (a : DivisorCoefficients A.rays) (d : LocalCartierData A.fan A.rays a),
    reductionStatement A a d ∧
    ∃ hu : localEquationsUnitOnOverlapStatement ℂ A.fan h A.rays a d G.charts,
      criteria A a d h G K hu

/-- [source] CLS2011 [locator] BOTH explicit original primitive criteria of Example6.4.12 from the original fixed rays.
[relation] the actual original fan/geometry/numerical context and ALL original source assertions exist with no input certificates.
[status] statement; unproved [scope] this closed proposition has NO technical input fan, support function, geometry, group or chosen cone. -/
def originalInputStatement : Prop := ∃ A : FiveRayFans.Data 0,
  ∃ h : HasColimit (chartDiagram ℂ A.fan), ∃ G : ToricAmbientVarieties.Geometry A.fan h,
    letI : IsIntegral (gluedFanScheme ℂ A.fan h) := G.integralNormal.1
    letI : IsIntegral (ToricAmbientVarieties.ambient A.fan h G).scheme :=
      (ToricAmbientVarieties.ambient A.fan h G).integral
    letI : IsOpenImmersion (fanTorusInclusion ℂ A.fan h) := G.torusOpen
    ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient A.fan h G), fullStatement A h G K

end Toric.FullBook.FiveRayPrimitiveTests
