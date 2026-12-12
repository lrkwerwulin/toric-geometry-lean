module

public import Toric.FullBook.PolytopeDivisors
public import Toric.FullBook.ToricPositivity

/-! # Original threefold rays, local characters and ten printed vertices

Positive-orthant triangles are derived from the PRINTED edge e2/a,
absence of e1/b, cyclic symmetry and a=e1+d,b=e2+d,c=e3+d.
This is an algebraic reconstruction, NOT inspection of missing Figure9.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.PolytopeSupportStatements
open scoped Classical

namespace Toric.FullBook.NonprojectiveThreefoldCalculations

/-- [source] CLS2011 [locator] EXACT original ray list in6.1.17/6.2.9.
[relation] labels0..9 mean e1,-e1,e2,-e2,e3,-e3,a,b,c,d.
[status] construction [scope] all ten original lattice vectors; no replacement lattice. -/
def ray : Fin 10 → Lattice 3 :=
  ![![1,0,0],![-1,0,0],![0,1,0],![0,-1,0],![0,0,1],![0,0,-1],
    ![2,1,1],![1,2,1],![1,1,2],![1,1,1]]

/-- [source] CLS2011 [locator] literal D=2D1minus+2D2minus+2D3minus-Da-Db-Dc-Dd.
[relation] EVERY original integer coefficient inExample6.2.9/Exercise6.2.6(a).
[status] construction [scope] zero coefficients on all three positive coordinate rays retained. -/
def weights : Fin 10 → ℤ := ![0,2,0,2,0,2,-1,-1,-1,-1]

/-- [source] CLS2011 [locator] positive subdivision of6.1.17 and grouped cones of6.2.9.
[relation] nine algebraically reconstructed positive triples followed by the seven UNCHANGED signed orthants.
[status] construction [scope] explicit printed-edge/cyclic-symmetry derivation, not figure transcription. Native incidence/exhaustivity is a separate target. -/
def indices : Fin 16 → Fin 3 → Fin 10 :=
  ![![0,2,6],![2,6,7],![6,7,9],![2,4,7],![4,7,8],![7,8,9],
    ![4,0,8],![0,8,6],![8,6,9],![1,2,4],![0,3,4],![1,3,4],
    ![0,2,5],![1,2,5],![0,3,5],![1,3,5]]

/-- [source] CLS2011 [locator] original maximal cones in6.1.17.
[relation] actual nonnegative hull of each fixed original integer triple.
[status] construction [scope] actual supports, not formal triangle names. -/
def sourceCone (i : Fin 16) : Cone 3 := coneOf (fun j : Fin 3 => ray (indices i j))

/-- [source] CLS2011 [locator] local Cartier exponents in6.2.9/Exercise6.2.6.
[relation] first THREE groups have original e3,e1,e2; other orthants use0/2 coordinate characters.
[status] construction [scope] exact original integer local characters; generation is not a field. -/
def parts : Fin 16 → Lattice 3 :=
  ![![0,0,1],![0,0,1],![0,0,1],![1,0,0],![1,0,0],![1,0,0],
    ![0,1,0],![0,1,0],![0,1,0],![2,0,0],![0,2,0],![2,2,0],
    ![0,0,2],![2,0,2],![0,2,2],![2,2,2]]

/-- [source] CLS2011 [locator] the TEN vertices explicitly printed inExercise6.2.6(a).
[relation] original list e1,e2,e3,2e1,2e2,2e3,2e1+2e2,2e1+2e3,2e2+2e3,2e1+2e2+2e3.
[status] construction [scope] native vertexhood and full convex hull comparisons remain targets. -/
def vertex : Fin 10 → Lattice 3 :=
  ![![1,0,0],![0,1,0],![0,0,1],![2,0,0],![0,2,0],![0,0,2],
    ![2,2,0],![2,0,2],![0,2,2],![2,2,2]]

/-- [source] CLS2011 [locator] local-character versus printed-vertex comparison inExercise6.2.6(a).
[relation] fixed original index for EVERY actual local-character value.
[status] construction [scope] repeated local parts are retained, not confused with sixteen distinct vertices. -/
def vertexIndex : Fin 16 → Fin 10 := ![2,2,2,0,0,0,1,1,1,3,4,6,5,7,8,9]

/-- [source] CLS2011 [locator] ALL original local Cartier equations for6.2.9.
[relation] each of sixteen triples satisfies all THREE exact integer ray equations.
[status] proved [scope] forty-eight original equalities with the book negative coefficient sign. -/
theorem parts_equations : ∀ i : Fin 16, ∀ j : Fin 3,
    pairing (parts i) (ray (indices i j)) = -weights (indices i j) := by decide

/-- [source] CLS2011 [locator] original basepoint-free local-polytope test for6.2.9.
[relation] ALL one-hundred-sixty local-character/original-ray integer inequalities.
[status] proved [scope] native global generation and actual convex hull equality are separate targets. -/
theorem parts_inequalities : ∀ i : Fin 16, ∀ j : Fin 10,
    -weights j ≤ pairing (parts i) (ray j) := by decide

/-- [source] CLS2011 [locator] all printed vertices inExercise6.2.6(a).
[relation] EVERY one of the ten original vertices satisfies EVERY original ray bound.
[status] proved [scope] exact integer comparison, not yet actual real polyhedron equality. -/
theorem vertex_inequalities : ∀ i j : Fin 10,
    -weights j ≤ pairing (vertex i) (ray j) := by decide

/-- [source] CLS2011 [locator] exact original support coefficients for6.2.9.
[relation] EVERY original primitive-ray bound is attained at a printed original integer vertex.
[status] proved [scope] actual real minimum comparison is separately targeted. -/
theorem vertex_attainment : ∀ j : Fin 10,
    ∃ i : Fin 10, pairing (vertex i) (ray j) = -weights j := by decide

/-- [source] CLS2011 [locator] Exercise6.2.6(a).
[relation] EVERY local character is its exact original printed vertex.
[status] proved [scope] all repeated groups included. -/
theorem parts_eq_vertex : ∀ i : Fin 16, parts i = vertex (vertexIndex i) := by decide

/-- [source] CLS2011 [locator] Exercise6.2.6(a).
[relation] EVERY printed vertex occurs among the original local characters.
[status] proved [scope] no vertex dropped from the original ten-element list. -/
theorem vertexIndex_surjective : ∀ j : Fin 10, ∃ i : Fin 16, vertexIndex i = j := by decide

/-- [source] CLS2011 [locator] Exercise6.2.6(a).
[relation] actual SET of original integral local parts equals actual SET of all ten printed vertices.
[status] proved [scope] this is a lattice-set identity; actual convex polytope equality is separate. -/
theorem parts_range : Set.range parts = Set.range vertex := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨vertexIndex i, (parts_eq_vertex i).symm⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨i,hi⟩ := vertexIndex_surjective j
    exact ⟨i, by rw [parts_eq_vertex,hi]⟩

/-- [source] CLS2011 [locator] original smoothness calculation, Exercise6.1.7.
[relation] the actual expanded integer determinant of EACH original triple.
[status] construction [scope] no native smoothness predicate is replaced by this scalar. -/
def determinant (i : Fin 16) : ℤ :=
  let u := ray (indices i 0); let v := ray (indices i 1); let w := ray (indices i 2)
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
    u 2 * (v 0 * w 1 - v 1 * w 0)

/-- [source] CLS2011 [locator] original sixteen maximal cones, Exercise6.1.7.
[relation] ALL exact integer determinants are units plus/minusONE.
[status] proved [scope] whole native fan/scheme smoothness is separately targeted. -/
theorem determinant_units : ∀ i : Fin 16, determinant i = 1 ∨ determinant i = -1 := by decide

/-- [source] CLS2011 [locator] original a,b,c,d subdivision coordinates in6.1.17.
[relation] a=e1+d,b=e2+d,c=e3+d in the SAME original integer lattice.
[status] proved [scope] coordinate derivation underlying the nine positive cones. -/
theorem subdivision_identities : ray 6 = ray 0 + ray 9 ∧ ray 7 = ray 2 + ray 9 ∧
    ray 8 = ray 4 + ray 9 := by decide

/-- [source] CLS2011 [locator] original support-function obstruction in6.1.17.
[relation] ALL three original cyclic equal-sum vector identities, not a changed ray configuration.
[status] proved [scope] actual native fan incidence/strict-support obstruction is separately targeted. -/
theorem cyclic_identities : ray 0 + ray 7 = ray 2 + ray 6 ∧
    ray 2 + ray 8 = ray 4 + ray 7 ∧ ray 4 + ray 6 = ray 0 + ray 8 := by decide

/-- [source] CLS2011 [locator] final strict cycle inExample6.1.17.
[relation] no THREE real support values admit the printed strict cyclic inequality.
[status] proved [scope] elementary order contradiction, not a substitute for the native fan-to-inequality step. -/
theorem no_strict_cycle (a b c : ℝ) : ¬ (b < a ∧ c < b ∧ a < c) := by
  rintro ⟨hab,hbc,hca⟩
  exact (lt_irrefl a) (lt_trans (lt_trans hca hbc) hab)

/-- [source] CLS2011 [locator] ORIGINAL indexed native fan of6.1.17/6.2.9.
[relation] native fan/ray enumeration with an exhaustive bijection to the TEN original primitive generators.
[status] structure definition [scope] no desired fan completeness/smoothness/polytope/generation or geometry is a field. Existence is a conclusion. -/
structure Data where
  fan : FiniteRationalFan 3
  rays : RayEnumeration fan
  index : Fin rays.count ≃ Fin 10
  ray_formula : ∀ ρ, rays.vector ρ = ray (index ρ)

variable (A : Data)

/-- [source] CLS2011 [locator] original actual ray divisors in6.2.9.
[relation] fixed inverse native ray index for EVERY original label.
[status] construction [scope] no arbitrary Cartier basis is supplied. -/
def rayIndex (i : Fin 10) : Fin A.rays.count := A.index.symm i

/-- [source] CLS2011 [locator] original D of6.2.9/Exercise6.2.6(a).
[relation] exact original integer coefficients transported through the SAME native exhaustive ray labels.
[status] construction [scope] no geometric Cartier divisor is assumed as an input. -/
def coefficients : DivisorCoefficients A.rays := fun ρ => weights (A.index ρ)

/-- [source] CLS2011 [locator] all original coefficients of6.2.9.
[relation] EVERY native coefficient is its exact original signed integer value.
[status] proved [scope] actual Cartier equality remains a geometric target. -/
@[simp] theorem coefficients_original (i : Fin 10) :
    coefficients A (rayIndex A i) = weights i := by simp [coefficients,rayIndex]

/-- [source] CLS2011 [locator] original maximal cones/local Cartier data of6.2.9.
[relation] ALL native original maximal charts/exhaustivity and ALL-face local Cartier data with exact original parts.
[status] structure definition [scope] no generation/polytope/nonprojectivity or blowup conclusion is a field; native realization existence is an output. -/
structure Models where
  cone : Fin 16 → ConeIndex A.fan
  cone_eq : ∀ i, (cone i).val = sourceCone i
  maximal : ∀ i, IsMaximalCone A.fan (cone i).val
  exhaustive : ∀ C : ConeIndex A.fan, IsMaximalCone A.fan C.val → ∃ i, cone i = C
  data : LocalCartierData A.fan A.rays (coefficients A)
  parts_eq : ∀ i, data.linearPart (cone i) = parts i

/-- [source] CLS2011 [locator] original native data in6.1.17/6.2.9.
[relation] the exact original indexed fan admits all original native Cartier/chart models.
[status] statement; unproved [scope] no technical model is a premise; all is existential output. -/
def originalInputStatement : Prop := ∃ A : Data, Nonempty (Models A)

end Toric.FullBook.NonprojectiveThreefoldCalculations
