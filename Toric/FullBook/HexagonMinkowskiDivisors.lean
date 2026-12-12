module

public import Toric.FullBook.HexagonMinkowskiPolytopes
public import Toric.FullBook.ToricRayClasses
public import Toric.FullBook.AmpleSectionDefinition

/-! # ACTUAL canonical hexagon Cartier divisors and the author-corrected formula

Every original D_i is a native actual ray Cartier lift with multiplierONE
and EVERY Weil coefficient fixed. The printed wrong D6 coefficient is retained
only in a named SOURCE-ONLY proposition; the accepted target is the author-
corrected actual divisor, actual geometric generation and actual Cartier sum.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.PolytopeSupportStatements
open Toric.ToricCartierStatements Toric.CartierDivisorStatements Toric.CartierSheafStatements
open scoped BigOperators

namespace Toric.FullBook.HexagonMinkowskiDivisors

open HexagonMinkowskiCalculations

/-- [source] CLS2011 RAW [locator] uncorrected6.2.16 display and Exercise6.2.8(a).
[relation] literal ACTUAL Cartier-divisor equality with the raw coefficientONE at original D6.
[status] source-only; EXCLUDED from accepted normal targets [scope] actual canonical D_Q and original ray divisors are supplied by the geometric model; the author-corrected formula and negation of this reading are separate accepted targets. -/
def RawDivisorReadingSourceOnly {X : Scheme} [IsIntegral X]
    (D : CartierDivisor X) (prime : Fin 6 → CartierDivisor X) : Prop :=
  D = prime 2 + prime 3 + (2 : ℤ) • prime 4 + prime 5

variable (A : Data) (M : Models A)
variable (h : HasColimit (chartDiagram ℂ A.polytope.fan))
variable (G : ToricAmbientVarieties.Geometry A.polytope.fan h)

/-- [source] CLS2011; author errata [locator] corrected Example6.2.16, Exercise6.2.8(a),(b).
[relation] ACTUAL original native ray Cartier divisors identify canonical D_P,D_Q,D_Qprime exactly; corrected D_Q=D3+D4+2D5+2D6 and computed D_Qprime=D3+3D4+2D5 are actual divisor equalities. SAME actual Cartier sheaves are geometrically generated, D_P is ample, and D_Q+D_Qprime=2D_P as ACTUAL Cartier divisors.
[status] statement; unproved [scope] ALL native geometry/local/overlap/actual ray-lift witnesses are outputs. The incorrect raw formula is explicitly rejected, not silently used as a premise or equated only modulo a class. -/
def geometricStatement : Prop :=
  letI := G.integralNormal.1
  letI : IsIntegral (ToricAmbientVarieties.ambient A.polytope.fan h G).scheme := G.integralNormal.1
  letI := G.torusOpen
  ∃ J : ToricRayClasses.Data A.polytope.fan h G A.polytope.rays,
    (∀ ρ : Fin A.polytope.rays.count, (J.multiple ρ).multiplier = 1) ∧
    ∃ hu : ∀ k : Fin 3, localEquationsUnitOnOverlapStatement ℂ A.polytope.fan h
      A.polytope.rays (coefficients A k) (M.data k) G.charts,
      let D := fun k : Fin 3 => toricCartierDivisor ℂ A.polytope.fan h A.polytope.rays
        (coefficients A k) (M.data k) G.charts G.cover (hu k)
      let prime := fun i : Fin 6 => (J.multiple (rayIndex A i)).divisor
      (∀ k : Fin 3, D k = ∑ i : Fin 6, weights k i • prime i) ∧
      D 0 = prime 2 + (2 : ℤ) • prime 3 + (2 : ℤ) • prime 4 + prime 5 ∧
      D 1 = prime 2 + prime 3 + (2 : ℤ) • prime 4 + (2 : ℤ) • prime 5 ∧
      D 2 = prime 2 + (3 : ℤ) • prime 3 + (2 : ℤ) • prime 4 ∧
      D 1 + D 2 = (2 : ℤ) • D 0 ∧
      D 1 = (prime 2 + prime 3 + (2 : ℤ) • prime 4 + prime 5) + prime 5 ∧
      ¬ RawDivisorReadingSourceOnly (D 1) prime ∧
      (∀ k : Fin 3,
        Toric.CartierAmplenessStatements.GloballyGenerated (gluedFanScheme ℂ A.polytope.fan h)
          (cartierSheaf (gluedFanScheme ℂ A.polytope.fan h) (D k))) ∧
      VeryAmple.IsAmpleDivisor (gluedFanScheme ℂ A.polytope.fan h)
        (gluedStructureMap ℂ A.polytope.fan h) (D 0) ∧
      AmpleSectionDefinition.IsAmple (gluedFanScheme ℂ A.polytope.fan h)
        (cartierSheaf (gluedFanScheme ℂ A.polytope.fan h) (D 0))

/-- [source] CLS2011; author errata [locator] ALL corrected6.2.16 and Exercise6.2.8(a),(b) source clauses.
[relation] the ORIGINAL indexed hexagon admits actual native original source/local/geometry/Cartier-ray models, ALL literal P/Q/Qprime/polytope/minimum/Minkowski comparisons and ALL actual corrected Cartier/generation/sum assertions.
[status] statement; unproved [scope] a closed source proposition with NO technical certificate inputs; raw TeX is preserved and excluded wrong readings remain separately formalized. -/
def originalInputStatement : Prop :=
  ∃ (A : Data) (M : Models A)
    (h : HasColimit (chartDiagram ℂ A.polytope.fan))
    (G : ToricAmbientVarieties.Geometry A.polytope.fan h),
    HexagonMinkowskiPolytopes.fanStatement A ∧ HexagonMinkowskiPolytopes.polytopeStatement A ∧
      geometricStatement A M h G

end Toric.FullBook.HexagonMinkowskiDivisors
