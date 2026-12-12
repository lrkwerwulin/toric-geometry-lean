module

public import Toric.FullBook.MinkowskiNormalFans
public import Toric.FullBook.PolytopeDivisors

/-! # Original clockwise hexagon labels and the corrected Minkowski divisors

The printed rule is CLOCKWISE from u1=e2. The original fixed normals are
therefore e2,e1,e1-e2,-e2,-e1,e2-e1. Cases0,1,2 mean the ORIGINAL
hexagon P, rectangle Q and explicit Exercise6.2.8(b) complement Qprime.
The wrong raw D6 coefficient is retained separately, never silently accepted.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.PolytopeSupportStatements
open scoped Classical

namespace Toric.FullBook.HexagonMinkowskiCalculations

/-- [source] CLS2011 [locator] Example6.2.16: CLOCKWISE primitive rays, starting u1=e2.
[relation] ALL six ORIGINAL primitive inward facet normals in that exact printed order.
[status] construction [scope] coordinates are derived algebraically from original P facets and printed orientation/start rule, not from an unavailable figure. Lean labels0..5 mean original1..6. -/
def ray : Fin 6 → Lattice 2 := ![![0,1],![1,0],![1,-1],![0,-1],![-1,0],![-1,1]]

/-- [source] CLS2011 [locator] original clockwise cyclic fan in6.2.16.
[relation] the exact successor, including the original wraparound from u6 to u1.
[status] construction [scope] no ray is omitted or rotated away from the specified u1=e2. -/
def next : Fin 6 → Fin 6 := ![1,2,3,4,5,0]

/-- [source] CLS2011; author errata [locator] canonical P,Q coefficients in6.2.16 and computed Qprime coefficients in Exercise6.2.8(b).
[relation] EXACT actual minimum coefficient vectors of P,Q,Qprime in ORIGINAL ray order.
[status] construction [scope] rowQ=(0,0,1,1,2,2) uses author correctionD6=2; rowQprime=(0,0,1,3,2,0) is an explicitly derived exercise result. -/
def weights : Fin 3 → Fin 6 → ℤ :=
  ![![0,0,1,2,2,1], ![0,0,1,1,2,2], ![0,0,1,3,2,0]]

/-- [source] CLS2011 RAW [locator] uncorrected displays in Example6.2.16 and Exercise6.2.8(a).
[relation] the EXACT raw wrong vector with final coefficientONE.
[status] source-only construction [scope] not the accepted canonical rectangle coefficient vector; raw TeX is preserved unchanged. -/
def rawWeights : Fin 6 → ℤ := ![0,0,1,1,2,1]

/-- [source] CLS2011 RAW [locator] literal uncorrected canonical-coefficient reading in6.2.16/Exercise6.2.8(a).
[relation] the original printed coefficient equality as a separately retained proposition.
[status] source-only; excluded from normal accepted targets [scope] author correction and the true coefficient-vector inequality are separate. -/
def RawCoefficientReadingSourceOnly : Prop := weights 1 = rawWeights

/-- [source] author errata [locator] Page285 line3 and Page286 Exercise6.2.8(a).
[relation] the corrected actual rectangle vector differs from the RAW vector at ORIGINAL ray6.
[status] proved [scope] finite integer comparison; actual geometric Cartier divisor inequality is a separate target. -/
theorem corrected_ne_raw : weights 1 ≠ rawWeights := by decide

/-- [source] CLS2011 [locator] local Cartier recipe of6.2.15 applied in6.2.16 and Exercise6.2.8.
[relation] EXACT derived integral local characters for P,Q,Qprime on EVERY original consecutive ray cone.
[status] construction [scope] no desired global generation, geometric equality or Minkowski equality is a field. -/
def parts : Fin 3 → Fin 6 → Lattice 2 :=
  ![![![0,0],![0,1],![1,2],![2,2],![2,1],![1,0]],
    ![![0,0],![0,1],![0,1],![2,1],![2,0],![2,0]],
    ![![0,0],![0,1],![2,3],![2,3],![2,2],![0,0]]]

/-- [source] CLS2011 [locator] ALL original local Cartier equations in6.2.16/Exercise6.2.8.
[relation] EVERY original case/cone satisfies BOTH exact integer primitive-ray equations.
[status] proved [scope] eighteen case/cone pairs, with the original negative coefficient sign. -/
theorem parts_equations : ∀ k : Fin 3, ∀ i : Fin 6,
    pairing (parts k i) (ray i) = -weights k i ∧
    pairing (parts k i) (ray (next i)) = -weights k (next i) := by decide

/-- [source] CLS2011 [locator] canonical minimum calculation for6.2.16 and Exercise6.2.8(b).
[relation] ALL one-hundred-eight original vertex/ray inequalities hold for P,Q,Qprime.
[status] proved [scope] global minimum/hull identifications are separate targets, not assumed from an arbitrary supplied functional. -/
theorem vertex_inequalities : ∀ k : Fin 3, ∀ i j : Fin 6,
    -weights k i ≤ pairing (parts k j) (ray i) := by decide

/-- [source] CLS2011 [locator] actual original ray minima underlying the divisor recipe in6.2.16.
[relation] EVERY original integer ray minimum bound is attained at an ORIGINAL specified local vertex.
[status] proved [scope] the native actual convex-polytope minimum comparison remains a separate target. -/
theorem vertex_attainment (k : Fin 3) (i : Fin 6) :
    ∃ j : Fin 6, pairing (parts k j) (ray i) = -weights k i :=
  ⟨i, (parts_equations k i).1⟩

/-- [source] CLS2011 [locator] original Minkowski equality in Exercise6.2.8(b).
[relation] EVERY original ray coefficient of Q plus Qprime equals TWICE the original P coefficient.
[status] proved [scope] actual convex-set and Cartier-divisor equalities are separate targets. -/
theorem sum_weights : ∀ i : Fin 6, weights 1 i + weights 2 i = 2 * weights 0 i := by decide

/-- [source] CLS2011 [locator] original local-character form of Exercise6.2.8(b).
[relation] ALL original consecutive local characters add to TWICE those of P.
[status] proved [scope] exact original integer vector identities, not just divisor-class equality. -/
theorem sum_parts : ∀ i : Fin 6, parts 1 i + parts 2 i = 2 • parts 0 i := by decide

/-- [source] CLS2011 [locator] actual original maximal fan cones in6.2.16.
[relation] ACTUAL original hull of each pair of consecutive primitive normals in the printed order.
[status] construction [scope] all six actual original supports are fixed. -/
def cyclicCone (i : Fin 6) : Cone 2 := coneOf (fun j : Fin 2 => if j = 0 then ray i else ray (next i))

/-- [source] CLS2011 [locator] native original X_P of6.2.16 with printed ray labels.
[relation] actual ORIGINAL hexagon normal-fan/facet data, with exhaustive original clockwise primitive-ray labels and exact original P coefficients.
[status] structure definition [scope] no Minkowski equality, Q/Qprime divisor, global generation or desired geometric conclusion is a field. Existence is a target. -/
structure Data where
  polytope : PolytopeDivisors.Data CLS.Chapter02.NormalFans.hexagon
  index : Fin polytope.rays.count ≃ Fin 6
  ray_formula : ∀ ρ, polytope.rays.vector ρ = ray (index ρ)
  coefficient_formula : ∀ ρ, polytope.coefficients ρ = weights 0 (index ρ)

variable (A : Data)

/-- [source] CLS2011 [locator] original ray labels of6.2.16 and Exercise6.2.8.
[relation] the ACTUAL inverse exhaustive ray index for each original printed label.
[status] construction [scope] native original ray enumeration is retained. -/
def rayIndex (i : Fin 6) : Fin A.polytope.rays.count := A.index.symm i

/-- [source] CLS2011 [locator] actual original coefficient data for P,Q,Qprime.
[relation] exact fixed original integer vectors transported through the SAME native original ray labels.
[status] construction [scope] no arbitrary class representative or alternate fan is supplied. -/
def coefficients (k : Fin 3) : DivisorCoefficients A.polytope.rays := fun ρ => weights k (A.index ρ)

/-- [source] CLS2011 [locator] original coefficient-label fidelity in6.2.16/Exercise6.2.8.
[relation] EVERY native original ray coefficient equals its exact original printed or derived integer value.
[status] proved [scope] no actual geometric divisor equality is inferred merely from this label calculation. -/
@[simp] theorem coefficients_original (k : Fin 3) (i : Fin 6) :
    coefficients A k (rayIndex A i) = weights k i := by simp [coefficients, rayIndex]

/-- [source] CLS2011 [locator] actual local Cartier recipe applied to P,Q,Qprime in6.2.16/Exercise6.2.8.
[relation] native ALL-face Cartier data for ALL three cases, with EVERY original maximal chart and its EXACT derived local character.
[status] structure definition [scope] no desired polytope/Minkowski/generation/Cartier-sum conclusion is included; original native realization existence is an output. -/
structure Models where
  cone : Fin 6 → ConeIndex A.polytope.fan
  cone_eq : ∀ i, (cone i).val = cyclicCone i
  maximal : ∀ i, IsMaximalCone A.polytope.fan (cone i).val
  exhaustive : ∀ σ : ConeIndex A.polytope.fan, IsMaximalCone A.polytope.fan σ.val → ∃ i, cone i = σ
  data : ∀ k : Fin 3, LocalCartierData A.polytope.fan A.polytope.rays (coefficients A k)
  parts_eq : ∀ k : Fin 3, ∀ i : Fin 6, (data k).linearPart (cone i) = parts k i

/-- [source] CLS2011 [locator] native original fixed-ray normal fan and Cartier local models in6.2.16.
[relation] the exact original hexagon admits the stated native data and ALL original all-face Cartier models.
[status] statement; unproved [scope] no technical presentation or desired Cartier conclusion is an input. -/
def originalInputStatement : Prop := ∃ A : Data, Nonempty (Models A)

end Toric.FullBook.HexagonMinkowskiCalculations
