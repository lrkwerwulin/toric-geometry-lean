module

public import Toric.FullBook.NonprojectiveThreefoldFans
public import Toric.FullBook.ToricRayClasses
public import Toric.FullBook.VeryAmple

/-! # Actual original generated divisor on the smooth complete nonprojective threefold -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.PolytopeSupportStatements
open Toric.ToricCartierStatements Toric.CartierDivisorStatements Toric.CartierSheafStatements
open scoped BigOperators

namespace Toric.FullBook.NonprojectiveThreefoldGeometry

open NonprojectiveThreefoldCalculations

variable (A : Data) (M : Models A)
variable (h : HasColimit (chartDiagram ℂ A.fan)) (G : ToricAmbientVarieties.Geometry A.fan h)

/-- [source] CLS2011 [locator] original geometric assertions of6.1.17/6.2.9 andExercise6.2.6(a).
[relation] SAME actual original ten ray Cartier divisors realize the printed D exactly; its actual sheaf is generated and its Cartier class nonzero. SAME actual source scheme is smooth/proper/nonprojective with NO ample Cartier divisor. Actual original support is upper-convex with EVERY ray value fixed.
[status] statement; unproved [scope] ALL original ray-lift/local-overlap/native geometry witnesses are outputs. No formal coefficient inequality, free sheaf or abstract substitute variety replaces the actual generation or nonprojectivity assertions. -/
def geometricStatement : Prop :=
  letI := G.integralNormal.1
  letI : IsIntegral (ToricAmbientVarieties.ambient A.fan h G).scheme := G.integralNormal.1
  letI := G.torusOpen
  ∃ J : ToricRayClasses.Data A.fan h G A.rays,
    (∀ ρ : Fin A.rays.count, (J.multiple ρ).multiplier = 1) ∧
    ∃ hu : localEquationsUnitOnOverlapStatement ℂ A.fan h A.rays
      (coefficients A) M.data G.charts,
      let D := toricCartierDivisor ℂ A.fan h A.rays
        (coefficients A) M.data G.charts G.cover hu
      let prime := fun i : Fin 10 => (J.multiple (rayIndex A i)).divisor
      D = ∑ i : Fin 10, weights i • prime i ∧
      D = (2 : ℤ) • prime 1 + (2 : ℤ) • prime 3 + (2 : ℤ) • prime 5 -
        prime 6 - prime 7 - prime 8 - prime 9 ∧
      cartierClassMap (gluedFanScheme ℂ A.fan h) D ≠ 0 ∧
      Toric.CartierAmplenessStatements.GloballyGenerated (gluedFanScheme ℂ A.fan h)
        (cartierSheaf (gluedFanScheme ℂ A.fan h) D) ∧
      ToricPositivity.SourceConvex (fanSupport A.fan) (chosenSupportFunction M.data) ∧
      (∀ ρ : Fin A.rays.count,
        chosenSupportFunction M.data
          ⟨realize (A.rays.vector ρ), PolytopeDivisors.ray_mem_support A.rays ρ⟩ =
            -(coefficients A ρ : ℝ)) ∧
      Smooth (gluedStructureMap ℂ A.fan h) ∧ IsProper (gluedStructureMap ℂ A.fan h) ∧
      ¬ ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ A.fan h) ∧
      ∀ E : CartierDivisor (gluedFanScheme ℂ A.fan h),
        ¬ VeryAmple.IsAmpleDivisor (gluedFanScheme ℂ A.fan h) (gluedStructureMap ℂ A.fan h) E

/-- [source] CLS2011 [locator] original6.1.17/6.2.9,Exercise6.1.7 andExercise6.2.6(a),(b).
[relation] ORIGINAL smooth complete nonprojective threefold has its printed ACTUAL nontrivial generated Cartier divisor, exact printed ten-vertex polytope and exact combined normal fan.
[status] statement; unproved [scope] closed source statement; every native source/chart/local/geometry/ray-lift/overlap witness is existential output, with no mathematical certificate input. Blowup and actual proper-birational morphism clauses are added separately. -/
def originalInputStatement : Prop :=
  ∃ (A : Data) (M : Models A) (h : HasColimit (chartDiagram ℂ A.fan))
    (G : ToricAmbientVarieties.Geometry A.fan h),
    NonprojectiveThreefoldFans.sourceStatement A ∧
    NonprojectiveThreefoldFans.nonStrictStatement A ∧
    NonprojectiveThreefoldFans.polytopeStatement A ∧
    NonprojectiveThreefoldFans.normalFanStatement A M ∧ geometricStatement A M h G

end Toric.FullBook.NonprojectiveThreefoldGeometry
