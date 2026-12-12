module

public import Toric.FullBook.OneParameterLimits
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # ORIGINAL xy-zw cone, dual generators, faces and the printed integral matrix

The printed exercise matrix is kept literally. Its action on EVERY original
ray is checked. The reviewed TeX's direction dual->primal is separately
SOURCE-ONLY: its first dual generator maps outside the primal cone.
The inverse matrix supplies that direction; no PDF or author erratum is claimed.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.ConeMorphismStatements

namespace Toric.FullBook.QuadricConeData

/-- [source] CLS2011 [locator] ORIGINAL primal cone rays inExample3.2.3 equation3.2.4.
[relation] exactly e1,e2,e1+e3,e2+e3 in the ORIGINAL basis/order.
[status] construction [scope] no lattice coordinate change. -/
def ray : Fin 4 → Lattice 3 := ![![1,0,0], ![0,1,0], ![1,0,1], ![0,1,1]]

/-- [source] CLS2011 [locator] ORIGINAL dual generators inExample3.2.3 equation3.2.1.
[relation] exactly e1,e2,e3,e1+e2-e3, corresponding to original x,y,z,w.
[status] construction [scope] distinct original character and cocharacter roles retained. -/
def generator : Fin 4 → Lattice 3 := ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,-1]]

/-- [source] CLS2011 [locator] ORIGINAL sigma inExample3.2.3.
[relation] actual real positive hull of the four ORIGINAL cocharacter rays.
[status] construction [scope] not defined by a desired duality or limit certificate. -/
def primal : Cone 3 := coneOf ray

/-- [source] CLS2011 [locator] printed dual cone inExample3.2.3.
[relation] actual real positive hull of the four ORIGINAL character generators.
[status] construction [scope] equality to dualCone primal is a separate target. -/
def dualGenerated : Cone 3 := coneOf generator

/-- [source] CLS2011 [locator] original rational cone in3.2.3.
[relation] actual original four-ray integral finite presentation.
[status] proved [scope] rationality only, not duality/geometry/limit conclusions. -/
theorem primal_rational : RationalPolyhedral primal := ⟨4, ray, rfl⟩

/-- [source] CLS2011 [locator] printed original dual in3.2.3.
[relation] actual original four-generator integral finite presentation.
[status] proved [scope] does not assume it equals the native dual. -/
theorem dual_rational : RationalPolyhedral dualGenerated := ⟨4, generator, rfl⟩

/-- [source] CLS2011 [locator] original nonnegative cone coordinates,Example3.2.3.
[relation] EVERY real point of the actual original primal hull has nonnegative original coordinates.
[status] proved [scope] uses actual full-set positive hull, not only generator checks. -/
theorem primal_nonnegative (x : RealSpace 3) (hx : x ∈ primal) : ∀ i, 0 ≤ x i := by
  rcases (mem_coneOf_iff ray x).mp hx with ⟨c, hc, he⟩
  intro i
  have hi := congrFun he i
  fin_cases i
  · change 0 ≤ x 0
    norm_num [ray, realize, Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    linarith [hc 0, hc 2]
  · change 0 ≤ x 1
    norm_num [ray, realize, Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    linarith [hc 1, hc 3]
  · change 0 ≤ x 2
    norm_num [ray, realize, Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    linarith [hc 2, hc 3]

/-- [source] CLS2011 [locator] original strongly convex sigma,Example3.2.3.
[relation] actual original full positive hull contains no nonzero line.
[status] proved [scope] not a property field attached to an arbitrary cone. -/
theorem primal_stronglyConvex : StronglyConvex primal := by
  intro x hx hn
  ext i
  have hp := primal_nonnegative x hx i
  have hm := primal_nonnegative (-x) hn i
  change 0 ≤ -x i at hm
  change x i = 0
  linarith

/-- [source] CLS2011 [locator] original monomial generators used in3.2.3.
[relation] ALL four printed characters actually belong to the SAME original native dual semigroup.
[status] proved [scope] actual hull nonnegativity, not assumed generator membership or desired dual-cone equality. -/
theorem generator_mem : ∀ j : Fin 4, generator j ∈ dualSemigroup primal := by
  intro j
  change realize (generator j) ∈ dualCone primal
  apply (mem_dualCone primal _).mpr
  intro x hx
  rcases (mem_coneOf_iff ray x).mp hx with ⟨c, hc, he⟩
  rw [← he]
  fin_cases j <;>
    norm_num [ray, generator, realize, Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    nlinarith [hc 0, hc 1, hc 2, hc 3]

/-- [source] CLS2011 [locator] ORIGINAL coordinate exponents of xy-zw,Example3.2.3.
[relation] same original printed exponent, now in the actual native original semigroup.
[status] construction [scope] membership proved from original hull, not supplied by an external model. -/
def exponent (j : Fin 4) : dualSemigroup primal := ⟨generator j, generator_mem j⟩

/-- [source] CLS2011 [locator] ORIGINAL binomial relation inExample3.2.3.
[relation] x-exponent plus y-exponent equals z-exponent plus w-exponent as actual original integer vectors.
[status] proved [scope] original labels retained. -/
theorem generator_relation : generator 0 + generator 1 = generator 2 + generator 3 := by decide

/-- [source] CLS2011 [locator] ORIGINAL binomial relation inExample3.2.3.
[relation] same actual relation in the SAME native original dual semigroup.
[status] proved [scope] not merely equality after a quotient or numerical pairing. -/
theorem exponent_relation : exponent 0 + exponent 1 = exponent 2 + exponent 3 :=
  Subtype.ext generator_relation

/-- [source] CLS2011 [locator] Exercise3.2.3(c), exact PRINTED matrix.
[relation] original rows, interpreted in the original column-vector convention.
[status] construction [scope] raw direction assertion retained separately below. -/
def matrixA : Matrix (Fin 3) (Fin 3) ℤ := ![![1,1,-1], ![1,0,0], ![-1,0,1]]

/-- [source] CLS2011 [locator] derived inverse of the PRINTED Exercise3.2.3(c) matrix.
[relation] actual original integral inverse rows, not an author correction claim.
[status] construction [scope] inverse identities proved for EVERY original lattice vector. -/
def matrixB : Matrix (Fin 3) (Fin 3) ℤ := ![![0,1,0], ![1,0,1], ![0,1,1]]

/-- [source] CLS2011 [locator] exact printed integral map inExercise3.2.3(c).
[relation] SAME original row-coordinate action with additive laws.
[status] construction [scope] cone-image direction is not assumed. -/
def mapA : Lattice 3 →+ Lattice 3 where
  toFun u := ![u 0 + u 1 - u 2, u 0, -u 0 + u 2]
  map_zero' := by decide
  map_add' u v := by ext i; fin_cases i <;> simp [Pi.add_apply] <;> ring

/-- [source] CLS2011 [locator] actual inverse integral map derived inExercise3.2.3(c).
[relation] SAME original inverse-row-coordinate action with additive laws.
[status] construction [scope] not a freely selected lattice automorphism. -/
def mapB : Lattice 3 →+ Lattice 3 where
  toFun u := ![u 1, u 0 + u 2, u 1 + u 2]
  map_zero' := by decide
  map_add' u v := by ext i; fin_cases i <;> simp [Pi.add_apply] <;> ring

/-- [source] CLS2011 [locator] original matrix action,Exercise3.2.3(c).
[relation] actual integral homomorphism is EXACTLY multiplication by the printed matrix.
[status] proved [scope] EVERY original lattice vector, not only its basis. -/
theorem mapA_matrix (u : Lattice 3) : mapA u = matrixA.mulVec u := by
  ext i
  fin_cases i <;> simp [mapA, matrixA, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sub_eq_add_neg, add_assoc]

/-- [source] CLS2011 [locator] derived inverse matrix action,Exercise3.2.3(c).
[relation] actual integral inverse homomorphism is EXACTLY multiplication by the specified inverse matrix.
[status] proved [scope] EVERY original lattice vector. -/
theorem mapB_matrix (u : Lattice 3) : mapB u = matrixB.mulVec u := by
  ext i
  fin_cases i <;> simp [mapB, matrixB, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- [source] CLS2011 [locator] actual printed matrix is an automorphism,Exercise3.2.3(c).
[relation] inverse after the printed original integral map fixes EVERY original lattice vector.
[status] proved [scope] original matrix, not an abstract determinant certificate. -/
theorem mapB_mapA (u : Lattice 3) : mapB (mapA u) = u := by
  ext i
  fin_cases i <;> simp [mapA, mapB]

/-- [source] CLS2011 [locator] actual printed matrix is an automorphism,Exercise3.2.3(c).
[relation] printed map after its specified inverse fixes EVERY original lattice vector.
[status] proved [scope] BOTH inverse laws. -/
theorem mapA_mapB (u : Lattice 3) : mapA (mapB u) = u := by
  ext i
  fin_cases i <;> simp [mapA, mapB]

/-- [source] CLS2011 [locator] actual original lattice automorphism inExercise3.2.3(c).
[relation] equivalence built from SAME printed map and its specified original integral inverse.
[status] proved construction [scope] no arbitrary GL change. -/
def latticeEquiv : Lattice 3 ≃+ Lattice 3 where
  toFun := mapA
  invFun := mapB
  left_inv := mapB_mapA
  right_inv := mapA_mapB
  map_add' := map_add mapA

/-- [source] CLS2011 [locator] original real scalar extension inExercise3.2.3(c).
[relation] ACTUAL native real extension of SAME printed original integer map.
[status] construction reuse [scope] EVERY original integer coefficient retained. -/
abbrev realA := realExtension mapA

/-- [source] CLS2011 [locator] inverse real scalar extension derived forExercise3.2.3(c).
[relation] ACTUAL native real extension of SAME specified inverse integer map.
[status] construction reuse [scope] not an unrelated real-linear cone isomorphism. -/
abbrev realB := realExtension mapB

/-- [source] CLS2011 [locator] actual original ray images under the printed matrix,Exercise3.2.3(c).
[relation] ALL four primal rays map to original dual generators in exact order3,0,1,2.
[status] proved [scope] finite original integer calculation; full-set cone-image comparisons separate. -/
theorem mapA_ray : ∀ i : Fin 4, mapA (ray i) = generator (![3,0,1,2] i) := by decide

/-- [source] CLS2011 [locator] actual original generator images under inverse matrix,Exercise3.2.3(c).
[relation] ALL four original dual generators map to primal rays in exact order1,2,3,0.
[status] proved [scope] inverse supplies the TeX's stated dual-to-primal direction. -/
theorem mapB_generator : ∀ i : Fin 4, mapB (generator i) = ray (![1,2,3,0] i) := by decide

/-- [source] CLS2011 RAW reviewed TeX [locator] Exercise3.2.3(c) printed matrix, first original dual generator.
[relation] actual printed map sends e1 to(1,1,-1), outside the original primal positive hull.
[status] proved [scope] direct native real-cone counterexample; no original PDF/author correction claim. -/
theorem printed_first_outside : realA (realize (generator 0)) ∉ primal := by
  intro h
  have hp := primal_nonnegative _ h 2
  rw [realExtension_realize] at hp
  norm_num [mapA, generator, realize] at hp

/-- [source] CLS2011 RAW reviewed TeX [locator] Exercise3.2.3(c) direction dual->primal.
[relation] literal printed matrix direction retained as a SEPARATE source-only proposition.
[status] source-only; excluded from accepted targets [scope] contradicted even by its first original dual generator; inverse/actual direction handled separately. -/
def RawDirectionReadingSourceOnly : Prop := realA '' (dualGenerated : Set (RealSpace 3)) =
  (primal : Set (RealSpace 3))

/-- [source] CLS2011 RAW reviewed TeX [locator] Exercise3.2.3(c) direction check.
[relation] the literal printed dual-to-primal image equality is FALSE for the actual original matrix/cones.
[status] proved [scope] raw source preserved, no false literal clause accepted as a theorem target. -/
theorem not_raw_direction : ¬ RawDirectionReadingSourceOnly := by
  intro h
  change realA '' (dualGenerated : Set (RealSpace 3)) = (primal : Set (RealSpace 3)) at h
  have hi : realA (realize (generator 0)) ∈ realA '' (dualGenerated : Set (RealSpace 3)) :=
    ⟨realize (generator 0), realize_mem_coneOf generator 0, rfl⟩
  apply printed_first_outside
  exact (Set.ext_iff.mp h _).mp hi

/-- [source] CLS2011 [locator] ALL faces/orbits requested byExercise3.2.3(b).
[relation] original zero, four rays, four two-ray facets and entire cone in an explicit derived enumeration.
[status] construction [scope] derived from original printed rays, not an unavailable figure transcription; exhaustiveness/dimensions are targets. -/
def face : Fin 10 → Cone 3 := ![⊥,
  coneOf (fun _ : Fin 1 => ray 0), coneOf (fun _ : Fin 1 => ray 1),
  coneOf (fun _ : Fin 1 => ray 2), coneOf (fun _ : Fin 1 => ray 3),
  coneOf (![ray 1,ray 3] : Fin 2 → Lattice 3),
  coneOf (![ray 0,ray 2] : Fin 2 → Lattice 3),
  coneOf (![ray 0,ray 1] : Fin 2 → Lattice 3),
  coneOf (![ray 2,ray 3] : Fin 2 → Lattice 3), primal]

/-- [source] CLS2011 [locator] derived original face dimensions forExercise3.2.3(b).
[relation] zero/four rays/four facets/full cone dimensions in SAME face order.
[status] construction [scope] actual cone-dimension equality separately targeted. -/
def faceDimension : Fin 10 → ℕ := ![0,1,1,1,1,2,2,2,2,3]

/-- [source] CLS2011 [locator] ALL original distinguished limit points forExercise3.2.3(b).
[relation] exact original x,y,z,w ZERO/ONE patterns corresponding to SAME original face enumeration.
[status] construction [scope] all ten points retained, not just the full-cone origin. -/
def gammaValues : Fin 10 → Fin 4 → ℤ := ![![1,1,1,1],
  ![0,1,1,0], ![1,0,1,0], ![0,1,0,1], ![1,0,0,1],
  ![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1], ![0,0,0,0]]

/-- [source] CLS2011 [locator] original affine cone and relative interior inExample3.2.3.
[relation] EXACT printed nonnegative and strict inequalities on EVERY original real point.
[status] statement; unproved [scope] actual positive hull/actual relative interior, no full-dimensional substitute cone. -/
def inequalitiesStatement : Prop := ∀ x : RealSpace 3,
  (x ∈ primal ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ x 0+x 1) ∧
  (x ∈ Toric.CLS.Chapter01.Cones.relativeInterior primal ↔
    0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ x 2 < x 0+x 1)

/-- [source] CLS2011 [locator] FULL duality inExample3.2.3/Exercise3.2.3(a), and actual matrix direction in(c).
[relation] BOTH native dual-cone equalities, ENTIRE dual lattice semigroup generated by ORIGINAL characters, and correct full-set printed/inverse cone images.
[status] statement; unproved [scope] raw wrong direction separately excluded; all desired equalities remain outputs. -/
def dualityStatement : Prop := dualCone primal = dualGenerated ∧ dualCone dualGenerated = primal ∧
  AddSubmonoid.closure (Set.range generator) = dualSemigroup primal ∧
  realA '' (primal : Set (RealSpace 3)) = (dualGenerated : Set (RealSpace 3)) ∧
  realB '' (dualGenerated : Set (RealSpace 3)) = (primal : Set (RealSpace 3))

/-- [source] CLS2011 [locator] ALL original orbit-cone strata inExercise3.2.3(b).
[relation] actual native face exhaustion, all actual dimensions and unique relative-interior face of EVERY original cone point.
[status] statement; unproved [scope] all ten derived faces are conclusions of the claimed enumeration, not source certificates. -/
def faceStatement : Prop := Function.Injective face ∧
  (∀ F : Cone 3, Toric.CLS.Chapter01.Cones.IsFace F primal ↔ F ∈ Set.range face) ∧
  (∀ i : Fin 10, ConeFaceStatements.coneDimension (face i) = faceDimension i) ∧
  ∀ x : RealSpace 3, x ∈ primal →
    ∃! i : Fin 10, x ∈ Toric.CLS.Chapter01.Cones.relativeInterior (face i)

/-- [source] CLS2011 [locator] exact original cone/matrix/face data forExample3.2.3 andExercise3.2.3.
[relation] literal original geometric and semigroup identities with explicit rejection of false raw direction.
[status] statement; unproved [scope] finite integer maps/inverses/actual generator membership/counterexample are proved separately; full duality/face/inequality claims are targets. -/
def originalInputStatement : Prop := inequalitiesStatement ∧ dualityStatement ∧ faceStatement ∧
  ¬ RawDirectionReadingSourceOnly

end Toric.FullBook.QuadricConeData
