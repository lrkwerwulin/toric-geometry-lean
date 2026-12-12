module
public import Toric.CLS.Chapter01.Cones
public import Toric.Parametrization

/-!
# CLS Section 1.2: examples and all fifteen exercises

This file records mathematical statement targets, including the individual
subquestions of exercises and the concrete algebra underlying source examples.
A `Statement` is a proposition definition, not a proof. Literal problematic
claims are separately named `source_literal`; their corrected targets are not
substituted silently. Drawing instructions are recorded in the companion ledger.

Source: Cox--Little--Schenck, Toric Varieties (2011), printed pp.23--34,
original PDF pp.48--59; source SHA256
b636f63835f372e9cadbc9f667f47882c43f0c87ed92c12e1f968620b0ad53de.
-/

@[expose] public noncomputable section

namespace Toric.CLS.Chapter01.ConesExercises

open Toric.CLS.Chapter01.Cones
open Toric.ConeFaceStatements (coneSpan coneDimension dualFace coneAnnihilator)

variable {n : ℕ}

/-- The standard integral coordinate vector.

[source] CLS2011
[locator] CLS Section1.2 coordinate examples, printed pp.23–34 (PDF pp.48–59)
[relation] explicit coordinate construction
[status] definition; actual mathematical object or predicate.
[scope] Actual Pi.single, shared by the explicit examples.
-/
def basisVector (i : Fin n) : Lattice n := Pi.single i 1

/-- The actual pointwise difference set.

[source] CLS2011
[locator] Lemma1.2.13 proof and Exercise1.2.5, printed pp.28–29,33 (PDF pp.53–54,58)
[relation] faithful coordinate formulation
[status] definition; actual mathematical object or predicate.
[scope] No linear-subspace or cone property is assumed by this definition.
-/
def differenceSet (A B : Set (RealSpace n)) : Set (RealSpace n) :=
  {x | ∃ a ∈ A, ∃ b ∈ B, x = a - b}

/-- A face contained in every face of the same cone.

[source] CLS2011
[locator] Exercise1.2.4(a), printed p.33 (PDF p.58)
[relation] faithful coordinate formulation
[status] definition; actual mathematical object or predicate.
[scope] Minimality is inclusion of actual cones, not an uninterpreted certificate.
-/
def IsMinimalFace (W C : Cone n) : Prop :=
  IsFace W C ∧ ∀ F : Cone n, IsFace F C → W ≤ F

/-- The required face-addend assertion.

[source] CLS2011
[locator] Exercise1.2.1 / Lemma1.2.7, printed pp.25,33 (PDF pp.50,58)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Reuses the exact main-text proposition target.
-/
def exercise_1_2_1_Statement (C F : Cone n) (v w : RealSpace n) : Prop :=
  faceAddendStatement C F v w

/-- Strict dual inequalities characterize relative interior at points already in the cone.

[source] CLS2011
[locator] Exercise1.2.2(a), printed p.33 (PDF p.58)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Retains the point-in-cone hypothesis explicitly present in the exercise.
-/
def exercise_1_2_2a_Statement (C : Cone n) (x : RealSpace n) : Prop :=
  relativeInteriorInequalitiesStatement C x

/-- Membership in the dual face detects inclusion in the exposed face.

[source] CLS2011
[locator] Exercise1.2.2(b), first equivalence, printed p.33 (PDF p.58)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Uses the specified dualFace construction.
-/
def exercise_1_2_2b_membership_Statement (C F : Cone n) (m : RealSpace n) : Prop :=
  dualFaceMembershipStatement C F m

/-- Relative-interior dual-face normals cut out exactly the original face.

[source] CLS2011
[locator] Exercise1.2.2(b), second equivalence, printed p.33 (PDF p.58)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Uses the specified exposed face and relative interior.
-/
def exercise_1_2_2b_relint_Statement (C F : Cone n) (m : RealSpace n) : Prop :=
  dualFaceRelativeInteriorStatement C F m

/-- All equivalent strong-convexity conditions.

[source] CLS2011
[locator] Exercise1.2.3 / Proposition1.2.12, printed pp.28,33 (PDF pp.53,58)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Reuses the full source main-text statement.
-/
def exercise_1_2_3_Statement (C : Cone n) : Prop := strongConvexityEquivalencesStatement C

/-- Existence and uniqueness of the actual minimal face.

[source] CLS2011
[locator] Exercise1.2.4(a), printed p.33 (PDF p.58)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Uniqueness is among cones, not among arbitrarily chosen encodings.
-/
def exercise_1_2_4a_Statement (C : Cone n) : Prop :=
  Polyhedral C → ∃! W : Cone n, IsMinimalFace W C

/-- The minimal face is the annihilator of the dual cone.

[source] CLS2011
[locator] Exercise1.2.4(b), printed p.33 (PDF p.58)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] W is an arbitrary minimal face satisfying the literal prior-part condition.
-/
def exercise_1_2_4b_Statement (C W : Cone n) : Prop :=
  Polyhedral C → IsMinimalFace W C →
    W = (coneAnnihilator (dualCone C)).restrictScalars (Nonneg ℝ)

/-- The minimal face is the largest vector subspace contained in the cone.

[source] CLS2011
[locator] Exercise1.2.4(c), printed p.33 (PDF p.58)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] The carrier equality states that W itself is linear; its span is not used to silently enlarge it.
-/
def exercise_1_2_4c_Statement (C W : Cone n) : Prop :=
  Polyhedral C → IsMinimalFace W C →
    (coneSpan W : Set (RealSpace n)) = (W : Set (RealSpace n)) ∧
    ∀ U : Submodule ℝ (RealSpace n), (U : Set (RealSpace n)) ⊆ C → U ≤ coneSpan W

/-- The minimal face is exactly C intersect negative C.

[source] CLS2011
[locator] Exercise1.2.4(d), printed p.33 (PDF p.58)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Uses the literal lineality set.
-/
def exercise_1_2_4d_Statement (C W : Cone n) : Prop :=
  Polyhedral C → IsMinimalFace W C →
    (W : Set (RealSpace n)) = linealitySet C

/-- Normals in the relative interior of the dual are exactly those exposing the minimal face.

[source] CLS2011
[locator] Exercise1.2.4(e), printed p.33 (PDF p.58)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Includes both directions and the explicit m in C-dual hypothesis.
-/
def exercise_1_2_4e_Statement (C W : Cone n) (m : RealSpace n) : Prop :=
  Polyhedral C → IsMinimalFace W C → m ∈ dualCone C →
    (m ∈ relativeInterior (dualCone C) ↔ W = exposedFace C (realPairing m))

/-- The actual quotient by lineality is strongly convex and polyhedral.

[source] CLS2011
[locator] Exercise1.2.4(f), printed p.33 (PDF p.58)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Parts (b)–(d) identify this canonical quotient subspace with the W used in the exercise.
-/
def exercise_1_2_4f_Statement (C : Cone n) : Prop := quotientLinealityStatement C

/-- The literal printed intersection with tau.

[source] CLS2011
[locator] Exercise1.2.5, first displayed equality, printed p.33 (PDF p.58)
[relation] source_literal
[status] statement; target proposition only, not proved.
[scope] The source really prints tau = (tau - tau) intersect tau. This true but weaker equality is retained; the proof of Lemma1.2.13 needs intersection with sigma.
-/
def exercise_1_2_5_source_literal_Statement (C F : Cone n) : Prop :=
  Polyhedral C → IsFace F C →
    (F : Set (RealSpace n)) =
      differenceSet (F : Set (RealSpace n)) (F : Set (RealSpace n)) ∩ F

/-- The stronger identity actually used in the separation proof.

[source] CLS2011
[locator] Lemma1.2.13 proof, with Exercise1.2.5 cross-reference, printed pp.29,33 (PDF pp.54,58)
[relation] separate proof-required bridge
[status] statement; target proposition only, not proved.
[scope] This bridge is kept separate from the literal exercise printing.
-/
def exercise_1_2_5_proof_bridge_Statement (C F : Cone n) : Prop :=
  Polyhedral C → IsFace F C →
    (F : Set (RealSpace n)) =
      differenceSet (F : Set (RealSpace n)) (F : Set (RealSpace n)) ∩ C

/-- The difference cone is the actual real span.

[source] CLS2011
[locator] Exercise1.2.5, final equality, printed p.33 (PDF p.58)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] No pointedness assumption is added.
-/
def exercise_1_2_5_span_Statement (C F : Cone n) : Prop :=
  Polyhedral C → IsFace F C →
    differenceSet (F : Set (RealSpace n)) (F : Set (RealSpace n)) =
      (coneSpan F : Set (RealSpace n))

/-- Integral rank equals real dimension for a finite set of lattice vectors.

[source] CLS2011
[locator] Exercise1.2.6(a), printed p.34 (PDF p.59)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] The actual subgroup closure is used; no full-rank hypothesis.
-/
def exercise_1_2_6a_Statement (S : Set (Lattice n)) : Prop :=
  S.Finite → Module.finrank ℤ (AddSubgroup.closure S) =
    Module.finrank ℝ (Submodule.span ℝ (realize '' S))

/-- Coning a finite real set does not change the dimension of its linear span.

[source] CLS2011
[locator] Exercise1.2.6(b), printed p.34 (PDF p.59)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Uses finite real generators rather than requiring integral ones.
-/
def exercise_1_2_6b_Statement (S : Set (RealSpace n)) : Prop :=
  S.Finite → coneDimension (PointedCone.hull ℝ S) =
    Module.finrank ℝ (Submodule.span ℝ S)

/-- The rank-dimension bridge completing the affine-cone theorem.

[source] CLS2011
[locator] Exercise1.2.6(c) / Theorem1.2.18, printed pp.30–31,34 (PDF pp.55–56,59)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] The full theorem target is also present in Cones; this exercise isolates the missing rank comparison.
-/
def exercise_1_2_6c_Statement (C : Cone n) : Prop := coneCharacterRankStatement C

/-- The four original generators of the three-dimensional cone.

[source] CLS2011
[locator] Example1.2.9 and Figure2, printed pp.23,26 (PDF pp.48,51)
[relation] faithful coordinate formulation
[status] definition; actual mathematical object or predicate.
[scope] Coordinates in the standard lattice Z^3.
-/
def example09Generators : Fin 4 → Lattice 3 :=
  ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1], ![0, 1, 1]]

/-- The four stated facet normals, used as dual generators.

[source] CLS2011
[locator] Example1.2.9, printed p.26 (PDF p.51)
[relation] faithful coordinate formulation
[status] definition; actual mathematical object or predicate.
[scope] The order is e1, e2, e3, e1+e2-e3.
-/
def example09DualGenerators : Fin 4 → Lattice 3 :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, -1]]

/-- Both explicitly stated dual-cone computations.

[source] CLS2011
[locator] Example1.2.9, printed p.26 (PDF p.51)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] This contains the forward and reverse cone equality.
-/
def example_1_2_9_Statement : Prop :=
  dualCone (coneOf example09Generators) = coneOf example09DualGenerators ∧
  dualCone (coneOf example09DualGenerators) = coneOf example09Generators

/-- The first-quadrant cone in the coordinate plane of R^3.

[source] CLS2011
[locator] Example1.2.11, printed p.27 (PDF p.52)
[relation] faithful coordinate formulation
[status] definition; actual mathematical object or predicate.
[scope] Its ambient dimension is three.
-/
def example11Cone : Cone 3 := coneOf (![![1, 0, 0], ![0, 1, 0]] : Fin 2 → Lattice 3)

/-- The dual cone, its minimal face, and the dimension sum.

[source] CLS2011
[locator] Example1.2.11, printed p.27 (PDF p.52)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] The maximal original face corresponds to the entire z-axis, not a single ray.
-/
def example_1_2_11_Statement : Prop :=
  (∀ x : RealSpace 3, x ∈ dualCone example11Cone ↔ 0 ≤ x 0 ∧ 0 ≤ x 1) ∧
  (∀ x : RealSpace 3, x ∈ dualFace example11Cone example11Cone ↔ x 0 = 0 ∧ x 1 = 0) ∧
  coneDimension example11Cone = 2 ∧
  coneDimension (dualFace example11Cone example11Cone) = 1

/-- The lattice points of the dual are generated by the four stated columns.

[source] CLS2011
[locator] Example1.2.20, printed p.31 (PDF p.56)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] This links the cone example to the actual semigroup presentation.
-/
def example_1_2_20_semigroup_Statement : Prop :=
  coneSemigroup (coneOf example09Generators) = generatedSemigroup example09DualGenerators

/-- The polynomial xy - zw with the specified variable order.

[source] CLS2011
[locator] Example1.2.20 and Example1.1.18, printed pp.19,31 (PDF pp.44,56)
[relation] faithful coordinate formulation
[status] definition; actual mathematical object or predicate.
[scope] Actual multivariate polynomial over C.
-/
def example20Relation : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 * MvPolynomial.X 3

/-- The toric ideal of the stated generators is the principal conifold relation.

[source] CLS2011
[locator] Example1.2.20 and Example1.1.18, printed pp.19,31 (PDF pp.44,56)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Ideal equality states the entire relation ideal, not merely membership of one relation.
-/
def example_1_2_20_ideal_Statement : Prop :=
  toricIdeal (k := ℂ) example09DualGenerators = Ideal.span {example20Relation}

/-- The actual monomial variety is the stated hypersurface.

[source] CLS2011
[locator] Example1.2.20, printed p.31 (PDF p.56)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Uses the complex closed-point zero locus.
-/
def example_1_2_20_variety_Statement : Prop :=
  monomialVariety example09DualGenerators = MvPolynomial.zeroLocus ℂ (Ideal.span {example20Relation})

/-- The cone generated by the first r coordinate vectors.

[source] CLS2011
[locator] Example1.2.21 and Exercise1.2.7, printed pp.31,34 (PDF pp.56,59)
[relation] faithful coordinate formulation
[status] definition; actual mathematical object or predicate.
[scope] The construction is defined for all r; the source condition r <= n is imposed by the statements.
-/
def standardCone (n r : ℕ) : Cone n :=
  coneOf (fun i : {i : Fin n // i.val < r} => basisVector i.val)

/-- The standard generators and the negatives in the last n-r coordinates.

[source] CLS2011
[locator] Example1.2.21, printed p.31 (PDF p.56)
[relation] faithful coordinate formulation
[status] definition; actual mathematical object or predicate.
[scope] The index set includes every positive coordinate vector and negative vectors only after coordinate r.
-/
def standardDualGenerators (n r : ℕ) :
    (Fin n ⊕ {i : Fin n // r ≤ i.val}) → Lattice n
  | .inl i => basisVector i
  | .inr i => -basisVector i.val

/-- The coordinate algebra of C^r times the (n-r)-dimensional torus.

[source] CLS2011
[locator] Example1.2.21, printed p.31 (PDF p.56)
[relation] literal polynomial/Laurent monoid-algebra construction
[status] definition; actual mathematical object or predicate.
[scope] Natural exponents give polynomial coordinates; integral exponents give Laurent coordinates.
-/
abbrev standardPolynomialLaurentAlgebra (n r : ℕ) :=
  AddMonoidAlgebra ℂ ((Fin r → ℕ) × Lattice (n - r))

/-- The explicit dual cone in the coordinate example.

[source] CLS2011
[locator] Example1.2.21 and Exercise1.2.7, printed pp.31,34 (PDF pp.56,59)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Includes r = 0 and r = n.
-/
def exercise_1_2_7_dual_Statement (n r : ℕ) : Prop :=
  r ≤ n → dualCone (standardCone n r) = coneOf (standardDualGenerators n r)

/-- The cone semigroup permits arbitrary integers in the Laurent coordinates.

[source] CLS2011
[locator] Example1.2.21 and Exercise1.2.7, printed pp.31,34 (PDF pp.56,59)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Only the first r coordinates are nonnegative.
-/
def exercise_1_2_7_semigroup_Statement (n r : ℕ) (m : Lattice n) : Prop :=
  r ≤ n → (m ∈ coneSemigroup (standardCone n r) ↔
    ∀ i : Fin n, i.val < r → 0 ≤ m i)

/-- The coordinate-ring isomorphism giving the stated affine-space/torus product.

[source] CLS2011
[locator] Example1.2.21 and Exercise1.2.7, printed pp.31,34 (PDF pp.56,59)
[relation] coordinate-algebra formulation of the affine-variety product
[status] statement; target proposition only, not proved.
[scope] An actual C-algebra isomorphism, not an unspecified geometric predicate.
-/
def exercise_1_2_7_algebra_Statement (n r : ℕ) : Prop :=
  r ≤ n → Nonempty (coneCoordinateAlgebra (standardCone n r) ≃ₐ[ℂ]
    standardPolynomialLaurentAlgebra n r)

/-- Complex algebra-valued points of the chart are affine coordinates times torus coordinates.

[source] CLS2011
[locator] Example1.2.21 and Exercise1.2.7, printed pp.31,34 (PDF pp.56,59)
[relation] complex-point companion
[status] statement; target proposition only, not proved.
[scope] This is a point-equivalence companion to the algebra isomorphism; geometric regularity is supplied by the algebraic formulation, not inferred from arbitrary set bijectivity alone.
-/
def exercise_1_2_7_points_Statement (n r : ℕ) : Prop :=
  r ≤ n → Nonempty ((coneCoordinateAlgebra (standardCone n r) →ₐ[ℂ] ℂ) ≃
    ((Fin r → ℂ) × Torus ℂ (n - r)))

/-- Every smooth cone of dimension r has the corresponding polynomial/Laurent coordinate algebra.

[source] CLS2011
[locator] Example1.2.21 final assertion, printed p.31 (PDF p.56)
[relation] coordinate-algebra formulation
[status] statement; target proposition only, not proved.
[scope] The source claim is an affine-variety isomorphism; its equivalent coordinate-algebra target is used.
-/
def example_1_2_21_smooth_Statement (C : Cone n) (r : ℕ) : Prop :=
  Smooth C → coneDimension C = r →
    Nonempty (coneCoordinateAlgebra C ≃ₐ[ℂ] standardPolynomialLaurentAlgebra n r)

/-- The original cone generators (d,-1) and (0,1).

[source] CLS2011
[locator] Example1.2.22, printed pp.31–32 (PDF pp.56–57)
[relation] faithful coordinate formulation
[status] definition; actual mathematical object or predicate.
[scope] d is later assumed positive.
-/
def rationalNormalConeGenerators (d : ℕ) : Fin 2 → Lattice 2 :=
  ![![(d : ℤ), -1], ![0, 1]]

/-- The dual ray generators (1,0) and (1,d).

[source] CLS2011
[locator] Example1.2.22, printed pp.31–32 (PDF pp.56–57)
[relation] faithful coordinate formulation
[status] definition; actual mathematical object or predicate.
[scope] The zero value d is excluded in source theorem targets.
-/
def rationalNormalDualGenerators (d : ℕ) : Fin 2 → Lattice 2 :=
  ![![1, 0], ![1, (d : ℤ)]]

/-- All d+1 points (1,i), for 0 <= i <= d.

[source] CLS2011
[locator] Example1.2.22, printed pp.31–32 (PDF pp.56–57)
[relation] faithful coordinate formulation
[status] definition; actual mathematical object or predicate.
[scope] This is the stated semigroup generating family, not just the two extremal rays.
-/
def rationalNormalSemigroupGenerators (d : ℕ) : Fin (d + 1) → Lattice 2 :=
  fun i => ![1, (i.val : ℤ)]

/-- All degree-d exponent vectors used by the original rational-normal-cone parametrization.

[source] CLS2011
[locator] Example1.1.6 as invoked by Example1.2.22, printed pp.12–13,32 (PDF pp.37–38,57)
[relation] faithful coordinate formulation
[status] definition; actual mathematical object or predicate.
[scope] The natural subtraction is exact since i <= d in Fin(d+1).
-/
def rationalNormalDegreeGenerators (d : ℕ) : Fin (d + 1) → Lattice 2 :=
  fun i => ![((d - i.val : ℕ) : ℤ), (i.val : ℤ)]

/-- The 2 by 2 minor in columns i and j of the displayed matrix.

[source] CLS2011
[locator] Example1.2.22 and Example1.1.6, printed pp.13,32 (PDF pp.38,57)
[relation] faithful coordinate formulation
[status] definition; actual mathematical object or predicate.
[scope] The first-row and second-row indices use Fin.castSucc and Fin.succ.
-/
def rationalNormalMinor (d : ℕ) (i j : Fin d) : MvPolynomial (Fin (d + 1)) ℂ :=
  MvPolynomial.X i.castSucc * MvPolynomial.X j.succ -
    MvPolynomial.X i.succ * MvPolynomial.X j.castSucc

/-- The ideal generated by all ordered-column minors.

[source] CLS2011
[locator] Example1.2.22, printed p.32 (PDF p.57)
[relation] faithful coordinate formulation
[status] definition; actual mathematical object or predicate.
[scope] All pairs i < j are included; for d=1 the generating set is empty.
-/
def rationalNormalMinorsIdeal (d : ℕ) : Ideal (MvPolynomial (Fin (d + 1)) ℂ) :=
  Ideal.span {p | ∃ i j : Fin d, i < j ∧ p = rationalNormalMinor d i j}

/-- The explicit dual of the two-generator cone.

[source] CLS2011
[locator] Example1.2.22 and Exercise1.2.8, printed pp.31–32,34 (PDF pp.56–57,59)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Retains d positive.
-/
def exercise_1_2_8_dual_Statement (d : ℕ) : Prop :=
  0 < d → dualCone (coneOf (rationalNormalConeGenerators d)) =
    coneOf (rationalNormalDualGenerators d)

/-- The complete lattice-point semigroup is generated by all (1,i).

[source] CLS2011
[locator] Example1.2.22 and Exercise1.2.8, printed pp.31–32,34 (PDF pp.56–57,59)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] This is equality of semigroups, not only membership of the proposed generators.
-/
def exercise_1_2_8_semigroup_Statement (d : ℕ) : Prop :=
  0 < d → coneSemigroup (coneOf (rationalNormalConeGenerators d)) =
    generatedSemigroup (rationalNormalSemigroupGenerators d)

/-- The two torus parametrizations have exactly the same image.

[source] CLS2011
[locator] Example1.2.22 and Exercise1.2.8, printed pp.32,34 (PDF pp.57,59)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] The domains here are the complex tori, matching the source image comparison.
-/
def exercise_1_2_8_parametrization_Statement (d : ℕ) : Prop :=
  0 < d → Set.range (parametrization (rationalNormalSemigroupGenerators d)) =
    Set.range (parametrization (rationalNormalDegreeGenerators d))

/-- The toric ideal is generated by the displayed 2 by 2 minors.

[source] CLS2011
[locator] Example1.2.22 and Exercise1.2.8, printed pp.32,34 (PDF pp.57,59)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Ideal equality includes all relations.
-/
def exercise_1_2_8_ideal_Statement (d : ℕ) : Prop :=
  0 < d → toricIdeal (k := ℂ) (rationalNormalSemigroupGenerators d) =
    rationalNormalMinorsIdeal d

/-- The monomial variety is the rational normal cone cut out by the minors.

[source] CLS2011
[locator] Example1.2.22, printed p.32 (PDF p.57)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Uses the actual zero locus over C.
-/
def example_1_2_22_variety_Statement (d : ℕ) : Prop :=
  0 < d → monomialVariety (rationalNormalSemigroupGenerators d) =
    MvPolynomial.zeroLocus ℂ (rationalNormalMinorsIdeal d)

/-- The printed assertion that both cones are simplicial but not smooth for positive d.

[source] CLS2011
[locator] Example1.2.22 final sentence, printed p.32 (PDF p.57)
[relation] source_literal_known_false
[status] statement; target proposition only, not proved; known false literal source claim, not an admissible theorem target.
[scope] SOURCE_LITERAL_KNOWN_FALSE at d=1. Kept as a source target only; not an axiom, not a theorem, and excluded from correct theorem backlog. The corrected criterion is separate.
-/
def example_1_2_22_source_literal_nonsmooth_Statement (d : ℕ) : Prop :=
  0 < d → Simplicial (coneOf (rationalNormalConeGenerators d)) ∧
    Simplicial (coneOf (rationalNormalDualGenerators d)) ∧
    ¬ Smooth (coneOf (rationalNormalConeGenerators d)) ∧
    ¬ Smooth (coneOf (rationalNormalDualGenerators d))

/-- Both cones are simplicial and are smooth exactly when d=1.

[source] CLS2011
[locator] Correction of Example1.2.22 final sentence, printed p.32 (PDF p.57)
[relation] separate corrected target
[status] statement; target proposition only, not proved.
[scope] Explicit correction, separate from the faithful literal target; it remains unproved.
-/
def example_1_2_22_corrected_smoothness_Statement (d : ℕ) : Prop :=
  0 < d → Simplicial (coneOf (rationalNormalConeGenerators d)) ∧
    Simplicial (coneOf (rationalNormalDualGenerators d)) ∧
    (Smooth (coneOf (rationalNormalConeGenerators d)) ↔ d = 1) ∧
    (Smooth (coneOf (rationalNormalDualGenerators d)) ↔ d = 1)

/-- Lattice points of a smooth cone are generated by its primitive rays.

[source] CLS2011
[locator] Exercise1.2.8 hint, printed p.34 (PDF p.59)
[relation] disambiguated literal lattice-point interpretation of the hint
[status] statement; target proposition only, not proved.
[scope] Here the semigroup is C intersect N, the interpretation needed to subdivide sigma-dual. It is not S_C = C-dual intersect M.
-/
def exercise_1_2_8_smooth_hint_Statement (C : Cone n) : Prop :=
  Smooth C → latticePoints C = AddSubmonoid.closure (rayGenerators C)

/-- Dual ray generators belong to the Hilbert basis.

[source] CLS2011
[locator] Exercise1.2.9 / Proposition1.2.23(b), printed pp.32,34 (PDF pp.57,59)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Reuses the full-hypothesis main target.
-/
def exercise_1_2_9b_Statement (C : Cone n) : Prop := hilbertBasisContainsRaysStatement C

/-- The Hilbert basis is contained in every semigroup generating set.

[source] CLS2011
[locator] Exercise1.2.9 / Proposition1.2.23(c), printed pp.32,34 (PDF pp.57,59)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Together with part (a), this is the unique least generating set.
-/
def exercise_1_2_9c_Statement (C : Cone n) : Prop := hilbertBasisMinimalStatement C

/-- The printed hint asks for a nonzero integral exposing vector for every dual edge.

[source] CLS2011
[locator] Exercise1.2.9 final hint, printed p.34 (PDF p.59)
[relation] source_literal_known_false
[status] statement; target proposition only, not proved; known false literal source claim, not an admissible theorem target.
[scope] SOURCE_LITERAL_KNOWN_FALSE for a one-dimensional full cone: its sole dual edge is the whole dual and only the zero vector exposes it. Not admitted as an axiom or proved theorem.
-/
def exercise_1_2_9_source_literal_hint_Statement (C R : Cone n) : Prop :=
  RationalPolyhedral C → StronglyConvex C → coneDimension C = n →
    IsEdge R (dualCone C) → ∃ u : Lattice n,
      u ∈ latticePoints C ∧ u ≠ 0 ∧
        R = exposedFace (dualCone C) (realPairing (realize u))

/-- An integral exposing vector exists, allowing zero for a whole-cone edge.

[source] CLS2011
[locator] Correction of Exercise1.2.9 final hint, printed p.34 (PDF p.59)
[relation] separate corrected target
[status] statement; target proposition only, not proved.
[scope] Explicit corrected target, separate from the literal nonzero requirement.
-/
def exercise_1_2_9_corrected_hint_Statement (C R : Cone n) : Prop :=
  RationalPolyhedral C → StronglyConvex C → coneDimension C = n →
    IsEdge R (dualCone C) → ∃ u : Lattice n,
      u ∈ latticePoints C ∧ R = exposedFace (dualCone C) (realPairing (realize u))

/-- Simpliciality for a real cone without a lattice rationality restriction.

[source] CLS2011
[locator] Exercise1.2.10, printed p.34 (PDF p.59)
[relation] explicit real-cone extension of simpliciality
[status] definition; actual mathematical object or predicate.
[scope] The exercise allows real generators; this standard real-cone extension is distinguished from Cones.Simplicial, whose domain includes rationality.
-/
def RealSimplicial (C : Cone n) : Prop :=
  ∃ (r : ℕ) (A : Fin r → RealSpace n), C = realConeOf A ∧ LinearIndependent ℝ A

/-- A cone generated by real linearly independent vectors is strongly convex and real simplicial.

[source] CLS2011
[locator] Exercise1.2.10, printed p.34 (PDF p.59)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] No unsupported rationality conclusion is added. The comparison to the rational-lattice definition is separate.
-/
def exercise_1_2_10_Statement {r : ℕ} (A : Fin r → RealSpace n) : Prop :=
  LinearIndependent ℝ A → StronglyConvex (realConeOf A) ∧ RealSimplicial (realConeOf A)

/-- The real and rational canonical-ray definitions agree on rational cones.

[source] CLS2011
[locator] Definition1.2.16(b) and Exercise1.2.10, printed pp.30,34 (PDF pp.55,59)
[relation] definition bridge
[status] statement; target proposition only, not proved.
[scope] Rationality is an explicit bridge hypothesis, not a conclusion of real linear independence.
-/
def realSimplicialRationalBridgeStatement (C : Cone n) : Prop :=
  RationalPolyhedral C → (RealSimplicial C ↔ Simplicial C)

/-- A coordinate realization of the unlabeled left-hand planar cone.

[source] CLS2011
[locator] Figure8 and Exercise1.2.11, printed p.34 (PDF p.59)
[relation] coordinate realization of an unlabeled source figure
[status] definition; actual mathematical object or predicate.
[scope] The chosen rays are e2 and e1+e2, matching the pictured vertical and diagonal edges. Numeric coordinates are an explicit realization of the illustration.
-/
def figure08Cone : Cone 2 := coneOf (![![0, 1], ![1, 1]] : Fin 2 → Lattice 2)

/-- The displayed planar duality is generated by the inward facet normals.

[source] CLS2011
[locator] Figure8 and Exercise1.2.11 / Proposition1.2.8, printed pp.25,34 (PDF pp.50,59)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] The drawing request is non-Lean; the dual cone and supporting inequalities are mathematical targets.
-/
def exercise_1_2_11_Statement : Prop :=
  dualCone figure08Cone = coneOf (![![1, 0], ![-1, 1]] : Fin 2 → Lattice 2) ∧
  (∀ x : RealSpace 2, x ∈ figure08Cone ↔ 0 ≤ x 0 ∧ x 0 ≤ x 1) ∧
  (∀ m : RealSpace 2, m ∈ dualCone figure08Cone ↔ 0 ≤ m 1 ∧ 0 ≤ m 0 + m 1)

/-- A polytope in an affine hyperplane away from zero spans a strongly convex polyhedral cone.

[source] CLS2011
[locator] Exercise1.2.12, printed p.34 (PDF p.59)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] The hyperplane normal and nonzero level are explicit. The requested drawing is non-Lean and separately recorded.
-/
def exercise_1_2_12_Statement (P : Set (RealSpace n)) : Prop :=
  Polytope P →
    (∃ m : RealSpace n, ∃ c : ℝ, m ≠ 0 ∧ c ≠ 0 ∧ ∀ x ∈ P, realPairing m x = c) →
      Polyhedral (PointedCone.hull ℝ P) ∧ StronglyConvex (PointedCone.hull ℝ P)

/-- The original planar cone generators (3,-2) and (0,1).

[source] CLS2011
[locator] Exercise1.2.13, printed p.34 (PDF p.59)
[relation] faithful coordinate formulation
[status] definition; actual mathematical object or predicate.
[scope] Literal standard-coordinate realization.
-/
def exercise13ConeGenerators : Fin 2 → Lattice 2 := ![![3, -2], ![0, 1]]

/-- The proposed full semigroup generating set.

[source] CLS2011
[locator] Exercise1.2.13(a), printed p.34 (PDF p.59)
[relation] explicit solution candidate; validity separate
[status] definition; actual mathematical object or predicate.
[scope] The three vectors are (1,0), (1,1), and (2,3); correctness is a separate target.
-/
def exercise13SemigroupGenerators : Fin 3 → Lattice 2 :=
  ![![1, 0], ![1, 1], ![2, 3]]

/-- The dual cone and its complete semigroup generators.

[source] CLS2011
[locator] Exercise1.2.13(a), printed p.34 (PDF p.59)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] The plot is non-Lean; these formulas state its exact cone and lattice-point content.
-/
def exercise_1_2_13a_Statement : Prop :=
  dualCone (coneOf exercise13ConeGenerators) =
    coneOf (![![1, 0], ![2, 3]] : Fin 2 → Lattice 2) ∧
  coneSemigroup (coneOf exercise13ConeGenerators) =
    generatedSemigroup exercise13SemigroupGenerators

/-- The relation xz - y^3 in the proposed coordinate presentation.

[source] CLS2011
[locator] Exercise1.2.13(b), printed p.34 (PDF p.59)
[relation] explicit solution candidate
[status] definition; actual mathematical object or predicate.
[scope] Actual polynomial over C.
-/
def exercise13Relation : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 3

/-- The complete toric ideal is generated by xz-y^3.

[source] CLS2011
[locator] Exercise1.2.13(b), printed p.34 (PDF p.59)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] An ideal equality, not only a relation check.
-/
def exercise_1_2_13b_ideal_Statement : Prop :=
  toricIdeal (k := ℂ) exercise13SemigroupGenerators = Ideal.span {exercise13Relation}

/-- The cone presentation and both earlier parametrizations give the same affine variety.

[source] CLS2011
[locator] Exercise1.2.13(b) and Exercise1.1.6, printed pp.21,34 (PDF pp.46,59)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] The explicit three exponent families share the xz-y^3 ideal; maps themselves need not have the same pointwise behavior on all affine inputs.
-/
def exercise_1_2_13b_comparison_Statement : Prop :=
  monomialVariety exercise13SemigroupGenerators =
    monomialVariety (![![2, 0], ![1, 1], ![1, 3]] : Fin 3 → Lattice 2) ∧
  monomialVariety exercise13SemigroupGenerators =
    monomialVariety (![![3, 0], ![1, 1], ![0, 3]] : Fin 3 → Lattice 2)

/-- The cone generated by e1, e2, e1+e2+2e3.

[source] CLS2011
[locator] Exercise1.2.14, printed p.34 (PDF p.59)
[relation] faithful coordinate formulation
[status] definition; actual mathematical object or predicate.
[scope] Literal standard-coordinate realization.
-/
def exercise14ConeGenerators : Fin 3 → Lattice 3 :=
  ![![1, 0, 0], ![0, 1, 0], ![1, 1, 2]]

/-- The proposed primitive dual rays.

[source] CLS2011
[locator] Exercise1.2.14(a), printed p.34 (PDF p.59)
[relation] explicit solution candidate
[status] definition; actual mathematical object or predicate.
[scope] Their correctness is stated separately.
-/
def exercise14DualGenerators : Fin 3 → Lattice 3 :=
  ![![0, 0, 1], ![2, 0, -1], ![0, 2, -1]]

/-- The six proposed Hilbert generators of the dual lattice-point semigroup.

[source] CLS2011
[locator] Exercise1.2.14(a), printed p.34 (PDF p.59)
[relation] explicit solution candidate
[status] definition; actual mathematical object or predicate.
[scope] Variables are ordered as xz, yz, z^2, x^2, xy, y^2 under the degree-two Veronese lattice embedding.
-/
def exercise14SemigroupGenerators : Fin 6 → Lattice 3 :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
    ![2, 0, -1], ![1, 1, -1], ![0, 2, -1]]

/-- The explicit dual and full lattice-point generating set.

[source] CLS2011
[locator] Exercise1.2.14(a), printed p.34 (PDF p.59)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] The dual cone has three rays; its semigroup needs the six stated generators.
-/
def exercise_1_2_14a_Statement : Prop :=
  dualCone (coneOf exercise14ConeGenerators) = coneOf exercise14DualGenerators ∧
  coneSemigroup (coneOf exercise14ConeGenerators) = generatedSemigroup exercise14SemigroupGenerators

/-- Six quadratic relation candidates in the specified six-variable presentation.

[source] CLS2011
[locator] Exercise1.2.14(b), printed p.34 (PDF p.59)
[relation] explicit solution candidate, independently algebraically checked
[status] definition; actual mathematical object or predicate.
[scope] External exact rational Groebner elimination was used only to check these candidate formulas; no Lean proof is claimed.
-/
def exercise14Relations : Fin 6 → MvPolynomial (Fin 6) ℂ :=
  let X : Fin 6 → MvPolynomial (Fin 6) ℂ := MvPolynomial.X
  ![X 0 ^ 2 - X 2 * X 3, X 0 * X 1 - X 2 * X 4,
    X 1 ^ 2 - X 2 * X 5, X 3 * X 5 - X 4 ^ 2,
    X 0 * X 4 - X 1 * X 3, X 0 * X 5 - X 1 * X 4]

/-- These six quadrics generate the entire toric ideal.

[source] CLS2011
[locator] Exercise1.2.14(b), printed p.34 (PDF p.59)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Equality, not merely membership, is the unproved Lean target.
-/
def exercise_1_2_14b_Statement : Prop :=
  toricIdeal (k := ℂ) exercise14SemigroupGenerators =
    Ideal.span (Set.range exercise14Relations)

/-- The twelve integral vectors 2e_i+e_j for distinct ordered indices.

[source] CLS2011
[locator] Exercise1.2.15, printed p.34 (PDF p.59)
[relation] faithful coordinate formulation
[status] definition; actual mathematical object or predicate.
[scope] The subtype index retains the distinction between (i,j) and (j,i).
-/
def exercise15Generators (p : {p : Fin 4 × Fin 4 // p.1 ≠ p.2}) : Lattice 4 :=
  2 • basisVector p.val.1 + basisVector p.val.2

/-- The eight claimed dual generators.

[source] CLS2011
[locator] Exercise1.2.15(b), printed p.34 (PDF p.59)
[relation] faithful coordinate formulation
[status] definition; actual mathematical object or predicate.
[scope] Four standard basis vectors and four vectors with one -1 coordinate and all other coordinates 2.
-/
def exercise15DualGenerators : (Fin 4 ⊕ Fin 4) → Lattice 4
  | .inl i => basisVector i
  | .inr i => fun j => if j = i then -1 else 2

/-- The original cone has exactly twelve edges.

[source] CLS2011
[locator] Exercise1.2.15(a), printed p.34 (PDF p.59)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Finiteness is explicit; Nat.card is taken on the actual face subtype.
-/
def exercise_1_2_15a_Statement : Prop :=
  Finite {R : Cone 4 // IsEdge R (coneOf exercise15Generators)} ∧
  Nat.card {R : Cone 4 // IsEdge R (coneOf exercise15Generators)} = 12

/-- The dual has the given eight generators and exactly eight edges.

[source] CLS2011
[locator] Exercise1.2.15(b), printed p.34 (PDF p.59)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Both the actual dual-cone equality and edge count are retained.
-/
def exercise_1_2_15b_Statement : Prop :=
  dualCone (coneOf exercise15Generators) = coneOf exercise15DualGenerators ∧
  Finite {R : Cone 4 // IsEdge R (dualCone (coneOf exercise15Generators))} ∧
  Nat.card {R : Cone 4 // IsEdge R (dualCone (coneOf exercise15Generators))} = 8

/-- The explicit four-dimensional example satisfies the full-dimensional strong-convexity setup.

[source] CLS2011
[locator] Exercise1.2.15 introductory sentence, printed p.34 (PDF p.59)
[relation] faithful coordinate formulation
[status] statement; target proposition only, not proved.
[scope] Rationality is also recorded for its integral generator realization.
-/
def exercise_1_2_15_hypotheses_Statement : Prop :=
  RationalPolyhedral (coneOf exercise15Generators) ∧
  StronglyConvex (coneOf exercise15Generators) ∧
  coneDimension (coneOf exercise15Generators) = 4

/-- The unqualified literal radial formula for every polytope.

[source] CLS2011
[locator] Unnumbered cone-over-polytope radial formula, printed p.24 (PDF p.49)
[relation] source_literal_known_false
[status] statement; target proposition only, not proved; known false literal source claim, not an admissible theorem target.
[scope] SOURCE_LITERAL_KNOWN_FALSE for the empty polytope allowed by Definition1.2.2: the left cone contains zero but the right set is empty. The nonempty corrected target is Cones.coneOverRadialFormulaStatement.
-/
def polytopeConeRadial_source_literal_Statement (P : Set (RealSpace n)) : Prop :=
  Polytope P → (coneOverPolytope P : Set (RealSpace n × ℝ)) =
    {z | ∃ u ∈ P, ∃ a : ℝ, 0 ≤ a ∧ z = a • (u, (1 : ℝ))}

/-- The unqualified displayed relative-interior characterization.

[source] CLS2011
[locator] Relative Interiors displayed equivalence, printed p.27 (PDF p.52)
[relation] source_literal_known_false
[status] statement; target proposition only, not proved; known false literal source claim, not an admissible theorem target.
[scope] SOURCE_LITERAL_KNOWN_FALSE for the zero cone in positive ambient dimension when x is outside the cone. Exercise1.2.2(a) supplies the x-in-cone hypothesis retained in the corrected main target.
-/
def relativeInterior_source_literal_Statement (C : Cone n) (x : RealSpace n) : Prop :=
  Polyhedral C → (x ∈ relativeInterior C ↔
    ∀ m : RealSpace n, m ∈ dualCone C → m ∉ coneAnnihilator C →
      0 < realPairing m x)

/-- The literal primitive-ray clause when all parts are generalized to arbitrary positive affine semigroups.

[source] CLS2011
[locator] Generalization after Proposition1.2.23, printed p.33 (PDF p.58)
[relation] source_literal_known_false
[status] statement; target proposition only, not proved; known false literal source claim, not an admissible theorem target.
[scope] SOURCE_LITERAL_KNOWN_FALSE under the standard primitive ray-generator meaning: S generated by 2 and 3 inside Z has Hilbert basis {2,3}, whereas its cone has primitive ray generator 1. Parts (a,c) are retained without qualification in Cones.positiveSemigroupHilbertBasisStatement.
-/
def positiveSemigroupRays_source_literal_Statement (S : AffineSemigroup n) : Prop :=
  (∀ m : Lattice n, m ∈ S.toAddSubmonoid → -m ∈ S.toAddSubmonoid → m = 0) →
    rayGenerators (NormalityStatements.semigroupCone S) ⊆ hilbertBasis S.toAddSubmonoid

/-- Positive semigroups saturated in the chosen ambient lattice contain the primitive ray generators in their Hilbert basis.

[source] CLS2011
[locator] Qualified primitive-ray version of the generalization after Proposition1.2.23, printed p.33 (PDF p.58)
[relation] separate corrected target
[status] statement; target proposition only, not proved.
[scope] The added ambient-saturation hypothesis is explicit; it is not silently imposed on the original generalization.
-/
def positiveSemigroupRays_corrected_Statement (S : AffineSemigroup n) : Prop :=
  IsSaturated S.toAddSubmonoid →
    (∀ m : Lattice n, m ∈ S.toAddSubmonoid → -m ∈ S.toAddSubmonoid → m = 0) →
      rayGenerators (NormalityStatements.semigroupCone S) ⊆ hilbertBasis S.toAddSubmonoid

end Toric.CLS.Chapter01.ConesExercises
