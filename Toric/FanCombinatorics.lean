module

public import Toric.ConeFaceStatements

/-! Canonical definitions relocated from `Toric/FanoMirrorStatements.lean`.
Original public names and definition bodies are preserved. -/

@[expose] public noncomputable section
open Toric.ConeFaceStatements

namespace Toric.FanoMirrorStatements

variable {n : ℕ}

/-- A finite rational strongly convex fan, including its zero cone.

[source] CLS2011
[locator] Definition 3.1.2, p. 106
[relation] specialcase
[status] definition; actual constructed object, map, predicate or structure.
[scope] Actual finite strongly convex rational cones with face/intersection axioms; explicit zero_mem restricts to nonempty fans. Coordinates fix the lattice to Z^n.
-/
structure FiniteRationalFan (n : ℕ) where
  cones : Finset (Cone n)
  zero_mem : (⊥ : Cone n) ∈ cones
  rational : ∀ C ∈ cones, RationalPolyhedral C
  stronglyConvex : ∀ C ∈ cones, StronglyConvex C
  face_closed : ∀ C ∈ cones, ∀ F : Cone n, F.IsFaceOf C → F ∈ cones
  intersection_face : ∀ C ∈ cones, ∀ D ∈ cones,
    (C ⊓ D).IsFaceOf C ∧ (C ⊓ D).IsFaceOf D

/-- Only the combinatorial equality |Sigma|=N_R is defined, not compactness/properness of a scheme.

[source] CLS2011
[locator] Theorem 3.4.1(c), p. 139
[relation] restatement
[status] definition; actual constructed object, map, predicate or structure.
[scope] Only the combinatorial equality |Sigma|=N_R is defined, not compactness/properness of a scheme.
-/
def IsComplete (fan : FiniteRationalFan n) : Prop :=
  ∀ x : RealSpace n, ∃ C ∈ fan.cones, x ∈ C

/-- Smoothness is the existing integral-basis condition on every cone;
no equivalence with smoothness of an associated scheme is assumed.

[source] CLS2011
[locator] Definition 1.2.16(a), p. 30; applied to every cone of the fan
[relation] coordinate_restatement
[status] definition; actual constructed object, map, predicate or structure.
[scope] Integral basis-subset condition on every cone; includes the zero cone. No scheme-smoothness equivalence.
-/
def IsSmooth (fan : FiniteRationalFan n) : Prop :=
  ∀ C ∈ fan.cones, SmoothLatticeCone C

/-- Finite-poset inclusion maximality on the actual cone collection.

[source] CLS2011
[locator] Theorem 4.2.8(d), p. 181, notation Sigma_max
[relation] auxiliary
[status] definition; actual constructed object, map, predicate or structure.
[scope] Finite-poset inclusion maximality on the actual cone collection.
-/
def IsMaximalCone (fan : FiniteRationalFan n) (C : Cone n) : Prop :=
  C ∈ fan.cones ∧ ∀ D ∈ fan.cones, C ≤ D → D = C

/-- A nonredundant enumeration of all primitive fan rays, checked against
the actual one-dimensional cones rather than an unrelated index set.

[source] CLS2011
[locator] Definition 3.1.2, p. 106; Section 1.2, paragraph after equation (1.2.2) and before Lemma 1.2.15, p. 29; Lemma 1.2.15
[relation] auxiliary
[status] definition; actual constructed object, map, predicate or structure.
[scope] Enumerates every actual one-dimensional cone with distinct primitive generators. Does not assume existence of enumeration.
-/
structure RayEnumeration (fan : FiniteRationalFan n) where
  count : ℕ
  vector : Fin count → Lattice n
  primitive : ∀ i, PrimitiveLatticeVector (vector i)
  injective : Function.Injective vector
  ray_iff : ∀ C : Cone n,
    (C ∈ fan.cones ∧ coneDimension C = 1) ↔ ∃ i, C = rayOf (vector i)

end Toric.FanoMirrorStatements
