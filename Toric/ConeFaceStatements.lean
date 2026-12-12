module
public import Toric.Cone
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Cone and face statement targets (CLS, Section 1.2)

The coordinate lattices, real cones, pairing and exposed faces are the actual
objects from `Toric.Cone`. Names ending in `Statement` define propositions;
they do not prove them. No axiom, unconstructed data or geometric certificate
is introduced. The previously proved saturation and Gordan results are not
repeated. Sources are identified by section and topic, without guessed theorem
numbers. Primitive rays and the lattice-basis notion of a smooth cone prepare
the transition to Section 1.3; no scheme-smoothness criterion is asserted here.

The chosen coordinates identify the dual real space with `RealSpace n` using
the existing nondegenerate dot pairing. `PointedCone` only means zero belongs
to the cone; the book's no-line hypothesis is always `StronglyConvex`.
-/

@[expose] public noncomputable section

namespace Toric.ConeFaceStatements

variable {n : ℕ}

/-- The actual real linear span, not the nonnegative scalar span.

[source] CLS2011
[locator] Section 1.2, unnumbered dimension/Span paragraph before Definition 1.2.3, p.24
[relation] definition_implementation
[status] definition; actual constructed object, map, predicate or structure.
[scope] Implements the real linear span as a Mathlib Submodule.span. The book discusses polyhedral cones; this construction is defined for every existing Cone.
-/
def coneSpan (C : Cone n) : Submodule ℝ (RealSpace n) :=
  Submodule.span ℝ (C : Set (RealSpace n))

/-- Implements cone dimension by finite dimension of its real linear span, for arbitrary Cone.

[source] CLS2011
[locator] Section 1.2, unnumbered dimension/Span paragraph before Definition 1.2.3, p.24
[relation] definition_implementation
[status] definition; actual constructed object, map, predicate or structure.
[scope] Implements cone dimension by finite dimension of its real linear span, for arbitrary Cone.
-/
def coneDimension (C : Cone n) : ℕ := Module.finrank ℝ (coneSpan C)

/-- The annihilator of all original vectors of the cone in the paired space.

[source] CLS2011
[locator] Section 1.2, displayed definition of tau-perp immediately before Proposition 1.2.10, p.26
[relation] definition_implementation
[status] definition; actual constructed object, map, predicate or structure.
[scope] The annihilator is an actual intersection of kernels under the coordinate dot pairing. This is defined without assuming that the input cone is a face.
-/
def coneAnnihilator (C : Cone n) : Submodule ℝ (RealSpace n) :=
  ⨅ x : C, LinearMap.ker (realPairing (x : RealSpace n))

/-- The specified dual face `C^vee ∩ F^perp`; no face property is assumed.

[source] CLS2011
[locator] Section 1.2, displayed definition of tau-star immediately before Proposition 1.2.10, p.26
[relation] definition_implementation
[status] definition; actual constructed object, map, predicate or structure.
[scope] Implements the prescribed intersection of the dual cone with the annihilator. Its face property is deliberately a separate target.
-/
def dualFace (C F : Cone n) : Cone n :=
  dualCone C ⊓ (coneAnnihilator F).restrictScalars (Nonneg ℝ)

/-- A nonzero vector with no nontrivial positive integer divisor in the lattice.

[source] CLS2011
[locator] Section 1.2, ray-generator paragraph before Lemma 1.2.15, p.29; unnumbered primitive-vector definition in the proof of Theorem 1.3.5(c implies a), immediately before Example 1.3.6; Exercise 1.3.5(b), p.47
[relation] formalization_auxiliary_predicate
[status] definition; actual constructed object, map, predicate or structure.
[scope] The nonzero integer-divisibility predicate implements the source primitive-vector condition in the proof of Theorem 1.3.5. Equality to a specified ray later fixes its sign. Exercise 1.3.5(b) states extension of a primitive vector to a lattice basis; this exact Lean predicate is an implementation choice.
-/
def PrimitiveLatticeVector (v : Lattice n) : Prop :=
  v ≠ 0 ∧ ∀ (d : ℕ) (w : Lattice n), v = d • w → d = 1

/-- Specializes the finite cone construction to the one-element family containing the lattice vector. With zero vector this construction is the zero cone, so its name alone does not assert dimension one.

[source] CLS2011
[locator] Definition 1.2.1, p.23; ray-generator paragraph before Lemma 1.2.15, p.29
[relation] definition_specialization
[status] definition; actual constructed object, map, predicate or structure.
[scope] Specializes the finite cone construction to the one-element family containing the lattice vector. With zero vector this construction is the zero cone, so its name alone does not assert dimension one.
-/
def rayOf (v : Lattice n) : Cone n := coneOf (fun _ : Fin 1 => v)

/-- A one-dimensional face. Ray-generator statements also assume the parent
cone is strongly convex, excluding a one-dimensional lineality space.

[source] CLS2011
[locator] Section 1.2, edge/facet paragraph following Lemma 1.2.7, p.25
[relation] definition_implementation
[status] definition; actual constructed object, map, predicate or structure.
[scope] Implements the one-dimensional-face condition. The parent strong-convexity assumption is supplied by ray-generator targets, not by this predicate. Mathlib IsFaceOf requires a bridge to the book exposed-face convention.
-/
def IsRayFace (R C : Cone n) : Prop := R.IsFaceOf C ∧ coneDimension R = 1

/-- The lattice-basis condition for a smooth cone, with an actual integral
basis and an actual subset. This is not a definition of scheme smoothness.

[source] CLS2011
[locator] Definition 1.2.16(a), p.30
[relation] alternative_definition
[status] definition; actual constructed object, map, predicate or structure.
[scope] Uses a subset of a full integral basis to generate the cone. Equivalence with the source definition using minimal ray generators is the separate smoothConeRayBasisCriterionStatement; this is not scheme smoothness.
-/
def SmoothLatticeCone (C : Cone n) : Prop :=
  ∃ (b : Module.Basis (Fin n) ℤ (Lattice n)) (s : Finset (Fin n)),
    C = coneOf (fun i : {j : Fin n // j ∈ s} => b i.val)

/-- Rational polyhedrality of the full dual cone, beyond dual Gordan.

[source] CLS2011
[locator] Proposition 1.2.4, p.24; rationality remark following Definition 1.2.14, p.29
[relation] coordinate_reformulation
[status] statement; target proposition defined, no proof supplied.
[scope] Combines dual polyhedrality and preservation of rationality. Coordinates identify the dual real space with RealSpace n.
-/
def dualRationalPolyhedralStatement (C : Cone n) : Prop :=
  RationalPolyhedral C → RationalPolyhedral (dualCone C)

/-- Biduality for the original cone and the original pairing.

[source] CLS2011
[locator] Proposition 1.2.4, p.24
[relation] restricted_coordinate_reformulation
[status] statement; target proposition defined, no proof supplied.
[scope] The source holds for real polyhedral cones; the target imposes the stronger rational-polyhedral hypothesis and uses the fixed dot pairing.
-/
def bidualStatement (C : Cone n) : Prop :=
  RationalPolyhedral C → dualCone (dualCone C) = C

/-- Every face of a rational polyhedral cone is rational polyhedral.

[source] CLS2011
[locator] Lemma 1.2.6(a), p.25; rationality remark following Definition 1.2.14, p.29
[relation] coordinate_reformulation_with_face_bridge
[status] statement; target proposition defined, no proof supplied.
[scope] The book uses exposed faces by Definition 1.2.5. Equivalence with Mathlib IsFaceOf for polyhedral cones is needed; the target is not a definitional substitution.
-/
def faceRationalPolyhedralStatement (C F : Cone n) : Prop :=
  RationalPolyhedral C → F.IsFaceOf C → RationalPolyhedral F

/-- Every face is cut out by an integral supporting normal. The zero normal
is allowed, so this includes the whole cone as a face.

[source] CLS2011
[locator] Definition 1.2.5, p.25; Proposition 1.2.10, pp.26-27; rationality remark and Equation (1.2.2), p.29
[relation] derived_face_bridge
[status] statement; target proposition defined, no proof supplied.
[scope] Formalization-specific bridge from Mathlib IsFaceOf to an exposed face with integral normal. Derive exposure for polyhedral faces, choose a rational normal in the relative interior of the rational dual face, and clear denominators. Zero normal is allowed to recover the whole cone.
-/
def integralExposedFaceStatement (C F : Cone n) : Prop :=
  RationalPolyhedral C → F.IsFaceOf C →
    ∃ u : Lattice n, u ∈ latticePoints (dualCone C) ∧
      F = exposedFace C (realPairing (realize u))

/-- Finiteness concerns the actual set of faces, including the whole cone.

[source] CLS2011
[locator] Definition 1.2.1, p.23; Definition 1.2.5 and Lemma 1.2.7, p.25
[relation] derived_corollary
[status] statement; target proposition defined, no proof supplied.
[scope] A face of a finitely generated cone is generated by those members of the finite generating set lying in it; hence there are finitely many faces. The book passage supplies the ingredients, not a separate numbered finite-faces theorem. Requires the Mathlib/source face bridge.
-/
def finiteFacesStatement (C : Cone n) : Prop :=
  RationalPolyhedral C → Set.Finite {F : Cone n | F.IsFaceOf C}

/-- Intersections stay in the same rational polyhedral class.

[source] CLS2011
[locator] Equation (1.2.1) and Proposition 1.2.8(a), p.25; rationality remark following Definition 1.2.14, p.29
[relation] derived_corollary
[status] statement; target proposition defined, no proof supplied.
[scope] Obtain finite rational supporting-halfspace descriptions for both cones and combine their inequalities; clear denominators to retain integral data. This is recorded as a derived closure property.
-/
def intersectionRationalPolyhedralStatement (C D : Cone n) : Prop :=
  RationalPolyhedral C → RationalPolyhedral D → RationalPolyhedral (C ⊓ D)

/-- Dimension of the linear span and its annihilator. No polyhedrality or
strong-convexity hypothesis is needed for this linear-algebra identity.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Dual/Lemmas.lean: Subspace.finrank_add_finrank_dualAnnihilator_eq
[relation] coordinate_specialization_of_existing_theorem
[status] statement; target proposition defined, no proof supplied.
[scope] Apply the existing finite-dimensional annihilator identity to coneSpan C, identify the dual with RealSpace n by the nondegenerate dot pairing, and use finrank RealSpace n = n. No rationality or strong-convexity hypothesis is needed.
-/
def spanAnnihilatorDimensionStatement (C : Cone n) : Prop :=
  coneDimension C + Module.finrank ℝ (coneAnnihilator C) = n

/-- Strong convexity of a polyhedral cone means its dual spans the full space.

[source] CLS2011
[locator] Proposition 1.2.12, p.28
[relation] restricted_coordinate_reformulation
[status] statement; target proposition defined, no proof supplied.
[scope] Rephrases full dimension as coneSpan of the dual being top. The source only requires polyhedrality, whereas this target assumes rational polyhedrality. StronglyConvex, not Mathlib PointedCone, is the no-line property.
-/
def stronglyConvexIffDualFullSpanStatement (C : Cone n) : Prop :=
  RationalPolyhedral C → (StronglyConvex C ↔ coneSpan (dualCone C) = ⊤)

/-- Full dimension of the original cone is strong convexity of its dual.

[source] CLS2011
[locator] Proposition 1.2.12, p.28, applied to the dual; Proposition 1.2.4, p.24
[relation] derived_corollary
[status] statement; target proposition defined, no proof supplied.
[scope] Apply strong-convexity/full-dual-dimension equivalence to the dual and use biduality. The rational hypothesis is stronger than the source polyhedral hypothesis.
-/
def fullSpanIffDualStronglyConvexStatement (C : Cone n) : Prop :=
  RationalPolyhedral C → (coneSpan C = ⊤ ↔ StronglyConvex (dualCone C))

/-- The prescribed annihilator intersection is a face of the dual cone.

[source] CLS2011
[locator] Proposition 1.2.10(a), p.26
[relation] restricted_coordinate_reformulation
[status] statement; target proposition defined, no proof supplied.
[scope] Uses the actual annihilator intersection defining dualFace. Source faces and Mathlib IsFaceOf require the polyhedral face bridge; rationality is an added restriction.
-/
def dualFaceIsFaceStatement (C F : Cone n) : Prop :=
  RationalPolyhedral C → F.IsFaceOf C → (dualFace C F).IsFaceOf (dualCone C)

/-- The reverse construction recovers the same original face, as a cone.

[source] CLS2011
[locator] Proposition 1.2.10(b), p.27; Proposition 1.2.4, p.24
[relation] explicit_reformulation_of_duality
[status] statement; target proposition defined, no proof supplied.
[scope] Expresses the inverse in the source face correspondence by the same prescribed annihilator-intersection construction, using biduality. Includes the Mathlib/source face bridge.
-/
def dualFaceInvolutionStatement (C F : Cone n) : Prop :=
  RationalPolyhedral C → F.IsFaceOf C →
    dualFace (dualCone C) (dualFace C F) = F

/-- Duality reverses and reflects inclusion of faces; no unspecified
order-isomorphism is substituted for the prescribed construction.

[source] CLS2011
[locator] Proposition 1.2.10(b), p.27
[relation] explicit_reformulation_of_duality
[status] statement; target proposition defined, no proof supplied.
[scope] States both order reversal and order reflection for the specified dualFace construction; reflection follows by applying the inverse correspondence. Includes the Mathlib/source face bridge.
-/
def dualFaceOrderStatement (C F G : Cone n) : Prop :=
  RationalPolyhedral C → F.IsFaceOf C → G.IsFaceOf C →
    (F ≤ G ↔ dualFace C G ≤ dualFace C F)

/-- The complementary dimension is in the ambient paired space, also when
the original cone is not full-dimensional or has lineality.

[source] CLS2011
[locator] Proposition 1.2.10(c), p.27
[relation] restricted_coordinate_reformulation
[status] statement; target proposition defined, no proof supplied.
[scope] The complementary dimension is ambient n. Full dimensionality and strong convexity of the original cone are not needed. Rationality is a stronger hypothesis than in the source.
-/
def dualFaceDimensionStatement (C F : Cone n) : Prop :=
  RationalPolyhedral C → F.IsFaceOf C →
    coneDimension F + coneDimension (dualFace C F) = n

/-- A rational ray of a strongly convex cone has one primitive positive
lattice generator. The sign is fixed by equality with the actual ray.

[source] CLS2011
[locator] Section 1.2, ray-generator paragraph immediately before Lemma 1.2.15, p.29
[relation] explicit_coordinate_reformulation
[status] statement; target proposition defined, no proof supplied.
[scope] Rephrases the unique positive generator of the lattice points on a rational ray with PrimitiveLatticeVector and equality to rayOf. Strong convexity excludes a one-dimensional line; equality to the given ray fixes the sign.
-/
def primitiveRayGeneratorStatement (C R : Cone n) : Prop :=
  RationalPolyhedral C → StronglyConvex C → IsRayFace R C →
    ∃! v : Lattice n, PrimitiveLatticeVector v ∧ R = rayOf v

/-- Smoothness of the cone in the lattice-basis sense is equivalent to its
primitive ray generators extending to a full integral basis. The family must
generate the original cone and enumerate exactly its one-dimensional faces.

[source] CLS2011
[locator] Definition 1.2.16(a), p.30; ray-generator paragraph and Lemma 1.2.15, p.29
[relation] derived_equivalence_of_definitions
[status] statement; target proposition defined, no proof supplied.
[scope] Relates the basis-subset implementation of SmoothLatticeCone to an explicit enumeration of exactly the primitive one-dimensional faces extending to a full basis. It is a cone/lattice criterion and contains no assertion about smoothness of a scheme.
-/
def smoothConeRayBasisCriterionStatement (C : Cone n) : Prop :=
  RationalPolyhedral C → StronglyConvex C →
    (SmoothLatticeCone C ↔
      ∃ (r : ℕ) (A : Fin r → Lattice n)
        (b : Module.Basis (Fin n) ℤ (Lattice n)) (e : Fin r ↪ Fin n),
        C = coneOf A ∧ (∀ i, PrimitiveLatticeVector (A i)) ∧
        (∀ i, b (e i) = A i) ∧
        (∀ R : Cone n, IsRayFace R C ↔ ∃ i, R = rayOf (A i)))

end Toric.ConeFaceStatements
