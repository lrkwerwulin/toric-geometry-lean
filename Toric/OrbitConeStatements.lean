module
public import Toric.ConeMorphismStatements
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Ideal.Height

/-!
# Orbit cones, monomial kernels and actual scheme points

The map to the orbit-closure algebra is constructed on monomials: it keeps
exactly the exponents annihilating the given subcone. The resulting kernel is
proved prime over a domain, so `orbitSchemePoint` is an actual scheme point,
without a primality or codimension certificate supplied by the caller.

The geometric identification with torus orbits and the codimension assertions
are separate statement targets. Their primary sources are CLS, *Toric
Varieties* (2011), Lemmas 3.2.4--3.2.5 and Theorem 3.2.6, pp.118--121.
The indexed rendering of equation (3.2.7) drops a complement condition; our
monomial ideal is derived from the verified nonvanishing criterion in Lemma
3.2.5, rather than copied from that rendering.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Toric.OrbitConeStatements

open ConeMorphismStatements ConeFaceStatements

variable {n : ℕ}

/-- The actual lattice of integral characters vanishing on a cone.

[source] CLS2011
[locator] Lemma 3.2.4(a), p.118, the lattice sigma-perp intersect M.
[relation] coordinate_definition_implementation
[status] definition; actual additive subgroup of the fixed character lattice.
[scope] The kernel conditions use every real vector of the cone. The construction is defined without rationality or strong convexity.
-/
def annihilatorLattice (F : Cone n) : AddSubgroup (Lattice n) where
  carrier := {u | ∀ x ∈ F, realPairing x (realize u) = 0}
  zero_mem' := by intro x hx; simp
  add_mem' := by
    intro u v hu hv x hx
    rw [map_add, map_add, hu x hx, hv x hx, add_zero]
  neg_mem' := by
    intro u hu x hx
    rw [map_neg, map_neg, hu x hx, neg_zero]

/-- The exponents of the affine orbit-closure algebra inside the original dual semigroup.

[source] CLS2011
[locator] Lemma 3.2.5, pp.118-119; Theorem 3.2.6(d), proof on p.121; Proposition 3.2.7, p.121.
[relation] derived_coordinate_definition
[status] definition; actual additive submonoid of the original lattice.
[scope] Implements S_C intersect F-perp. Its interpretation as an orbit closure later assumes that F is a face of a strongly convex rational polyhedral cone C.
-/
abbrev orbitClosureSemigroup (C F : Cone n) : AddSubmonoid (Lattice n) :=
  dualSemigroup C ⊓ (annihilatorLattice F).toAddSubmonoid

/-- Nonnegative characters have a vanishing sum exactly when both summands vanish.

[source] CLS2011
[locator] Distinguished-point construction before Proposition 3.2.2, p.116; Lemma 3.2.5, pp.118-119.
[relation] auxiliary_semigroup_face_verification
[status] proved; supporting multiplicativity identity.
[scope] F <= C supplies nonnegativity on F. No rationality, face-exposure theorem or orbit-classification statement is used.
-/
theorem annihilator_add_iff {C F : Cone n} (hFC : F ≤ C)
    (u v : dualSemigroup C) :
    (u : Lattice n) + (v : Lattice n) ∈ annihilatorLattice F ↔
      (u : Lattice n) ∈ annihilatorLattice F ∧ (v : Lattice n) ∈ annihilatorLattice F := by
  constructor
  · intro huv
    have hzero (x : RealSpace n) (hx : x ∈ F) :
        realPairing x (realize (u : Lattice n)) = 0 ∧
          realPairing x (realize (v : Lattice n)) = 0 := by
      have hu := (mem_dualCone C (realize (u : Lattice n))).mp u.property x (hFC hx)
      have hv := (mem_dualCone C (realize (v : Lattice n))).mp v.property x (hFC hx)
      have hs := huv x hx
      rw [map_add, map_add] at hs
      change 0 ≤ realPairing x (realize (u : Lattice n)) at hu
      change 0 ≤ realPairing x (realize (v : Lattice n)) at hv
      constructor <;> linarith
    exact ⟨fun x hx => (hzero x hx).1, fun x hx => (hzero x hx).2⟩
  · rintro ⟨hu, hv⟩
    exact (annihilatorLattice F).add_mem hu hv

/-- The monomial map that kills exactly the exponents not annihilating the subcone.

[source] CLS2011
[locator] Lemma 3.2.5, pp.118-119, extension by zero outside the annihilator; Theorem 3.2.6(d), pp.119-121.
[relation] derived_definition_and_coefficient_generalization
[status] definition; actual multiplicative homomorphism, with its laws proved.
[scope] Uses the proved annihilator_add_iff. The source target is the semigroup algebra of S_C intersect F-perp, and no algebra map or multiplicativity certificate is supplied as input.
-/
def orbitMonomialMap (k : Type*) [CommRing k] {C F : Cone n} (hFC : F ≤ C) :
    Multiplicative (dualSemigroup C) →* AddMonoidAlgebra k (orbitClosureSemigroup C F) := by
  classical
  refine {
    toFun := fun m => if h : (m.toAdd : Lattice n) ∈ annihilatorLattice F then
      chi (⟨m.toAdd, m.toAdd.property, h⟩ : orbitClosureSemigroup C F) else 0
    map_one' := ?_
    map_mul' := ?_ }
  · change (if h : (0 : Lattice n) ∈ annihilatorLattice F then
      chi (⟨0, zero_mem _, h⟩ : orbitClosureSemigroup C F) else 0) = 1
    simp only [zero_mem, ↓reduceDIte]
    exact chi_zero
  · intro x y
    change (if h : (x.toAdd : Lattice n) + (y.toAdd : Lattice n) ∈ annihilatorLattice F then
      chi (⟨(x.toAdd : Lattice n) + (y.toAdd : Lattice n),
        (dualSemigroup C).add_mem x.toAdd.property y.toAdd.property, h⟩ : orbitClosureSemigroup C F)
      else 0) = _
    have hxy := annihilator_add_iff hFC x.toAdd y.toAdd
    by_cases hx : (x.toAdd : Lattice n) ∈ annihilatorLattice F
    · by_cases hy : (y.toAdd : Lattice n) ∈ annihilatorLattice F
      · have hsum := hxy.mpr ⟨hx, hy⟩
        simp only [hsum, hx, hy, ↓reduceDIte]
        rw [← chi_add]
        congr 1
      · have hsum : (x.toAdd : Lattice n) + (y.toAdd : Lattice n) ∉ annihilatorLattice F :=
          fun h => hy (hxy.mp h).2
        simp only [hsum, hx, hy, ↓reduceDIte, mul_zero]
    · have hsum : (x.toAdd : Lattice n) + (y.toAdd : Lattice n) ∉ annihilatorLattice F :=
        fun h => hx (hxy.mp h).1
      simp only [hsum, hx, ↓reduceDIte, zero_mul]

/-- The actual coordinate-algebra projection obtained by the monoid-algebra universal property.

[source] CLS2011
[locator] Lemma 3.2.5, pp.118-119; Theorem 3.2.6(d), pp.119-121, affine coordinate description of orbit closure.
[relation] derived_definition_and_coefficient_generalization
[source] Mathlib401d
[locator] Mathlib/Algebra/MonoidAlgebra/Basic.lean, AddMonoidAlgebra.lift.
[relation] existing_universal_property_construction
[status] definition; actual algebra homomorphism.
[scope] Works over every commutative coefficient ring and is defined by the original monomials. No quotient algebra or projection map is given as an input.
-/
def orbitClosureProjection (k : Type*) [CommRing k] {C F : Cone n} (hFC : F ≤ C) :
    AddMonoidAlgebra k (dualSemigroup C) →ₐ[k]
      AddMonoidAlgebra k (orbitClosureSemigroup C F) :=
  AddMonoidAlgebra.lift k _ _ (orbitMonomialMap k hFC)

/-- The actual kernel ideal defining the prospective affine orbit closure.

[source] CLS2011
[locator] Lemma 3.2.5, pp.118-119; Theorem 3.2.6(d), pp.119-121.
[relation] derived_kernel_definition
[status] definition; actual ideal of the original affine-cone coordinate algebra.
[scope] The kernel belongs to the constructed orbitClosureProjection. Its monomial-generator description and orbit-closure interpretation are independent targets below.
-/
def orbitKernel (k : Type*) [CommRing k] {C F : Cone n} (hFC : F ≤ C) :
    Ideal (AddMonoidAlgebra k (dualSemigroup C)) :=
  RingHom.ker (orbitClosureProjection k hFC).toRingHom

/-- A prime spectrum point constructed from the orbit projection, without an assumed prime ideal.

[source] CLS2011
[locator] Theorem 3.2.6(d), proof on p.121; Proposition 3.2.7, p.121, irreducible orbit closure.
[relation] derived_scheme_point_construction_and_coefficient_generalization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Ideal/Maps.lean, RingHom.ker_isPrime; Mathlib/Algebra/MonoidAlgebra/NoZeroDivisors.lean, monoid algebra domain instances; UniqueSums.of_injective_addHom.
[relation] existing_theorem_construction
[status] definition; actual prime spectrum point with primality proved.
[scope] The coefficient ring is a domain. Torsion-free cancellation is inherited from the coordinate lattice via UniqueSums; primality is not a parameter, axiom or unproved certificate.
-/
def orbitPrimePoint (k : Type*) [CommRing k] [IsDomain k] {C F : Cone n} (hFC : F ≤ C) :
    PrimeSpectrum (AddMonoidAlgebra k (dualSemigroup C)) := by
  letI : UniqueSums (orbitClosureSemigroup C F) :=
    UniqueSums.of_injective_addHom (orbitClosureSemigroup C F).subtype.toAddHom
      Subtype.val_injective inferInstance
  exact ⟨orbitKernel k hFC, RingHom.ker_isPrime (orbitClosureProjection k hFC).toRingHom⟩

/-- The same constructed prime regarded as a point of the existing cone scheme.

[source] CLS2011
[locator] Theorem 3.2.6(d), proof on p.121; Proposition 3.2.7, p.121, generic point of an affine orbit closure in scheme language.
[relation] derived_scheme_definition
[source] ToricBaseline20261106
[locator] Toric/Scheme.lean, declaration Toric.coneScheme.
[relation] existing_definition_reuse
[status] definition; actual point of the existing Mathlib scheme.
[scope] Rationality supplies the existing coneScheme model. No face or codimension proof is needed for the construction; those hypotheses enter its geometric identification below.
-/
def orbitSchemePoint (k : Type*) [CommRing k] [IsDomain k] {C F : Cone n}
    (hC : RationalPolyhedral C) (hFC : F ≤ C) : coneScheme k hC :=
  orbitPrimePoint k hFC

/-- Evaluation of the actual orbit projection on one original character.

[source] CLS2011
[locator] Lemma 3.2.5, pp.118-119, zero extension away from the annihilator.
[relation] auxiliary_map_evaluation
[source] Mathlib401d
[locator] Mathlib/Algebra/MonoidAlgebra/Basic.lean, AddMonoidAlgebra.lift.
[relation] existing_universal_property_specialization
[status] proved; supporting formula for the constructed algebra map.
[scope] Keeps the exact original exponent when it annihilates F and sends it to zero otherwise. The statement is valid over arbitrary commutative coefficients.
-/
theorem orbitClosureProjection_chi (k : Type*) [CommRing k] {C F : Cone n}
    (hFC : F ≤ C) (u : dualSemigroup C) :
    letI := Classical.propDecidable
    orbitClosureProjection k hFC (chi u) =
      if h : (u : Lattice n) ∈ annihilatorLattice F then
        chi (⟨u, u.property, h⟩ : orbitClosureSemigroup C F) else 0 := by
  classical
  simp [orbitClosureProjection, chi, orbitMonomialMap]

/-- The specified monomial ideal, with the correct complement of the annihilator.

[source] CLS2011
[locator] Lemma 3.2.5, pp.118-119; Theorem 3.2.6(d), pp.119-121.
[relation] derived_monomial_ideal_definition
[status] definition; actual ideal generated by the specified original characters.
[scope] Generators are u in S_C with u not in F-perp. This complement follows from the verified nonvanishing criterion; the defective indexed rendering of equation (3.2.7) is not used as the formula.
-/
def orbitMonomialIdeal (k : Type*) [CommRing k] (C F : Cone n) :
    Ideal (AddMonoidAlgebra k (dualSemigroup C)) :=
  Ideal.span {p | ∃ u : dualSemigroup C,
    (u : Lattice n) ∉ annihilatorLattice F ∧ p = chi u}

/-- The monomial generators vanish under the constructed orbit projection.

[source] CLS2011
[locator] Lemma 3.2.5, pp.118-119, vanishing of characters outside the annihilator.
[relation] auxiliary_quotient_well_definedness
[status] proved; supporting ideal containment.
[scope] Proves only the containment needed to construct the quotient comparison. The reverse containment is part of the separate monomial-kernel target.
-/
theorem orbitMonomialIdeal_le_kernel (k : Type*) [CommRing k] {C F : Cone n}
    (hFC : F ≤ C) : orbitMonomialIdeal k C F ≤ orbitKernel k hFC := by
  apply Ideal.span_le.mpr
  rintro p ⟨u, hu, rfl⟩
  change orbitClosureProjection k hFC (chi u) = 0
  rw [orbitClosureProjection_chi]
  simp only [hu, ↓reduceDIte]

/-- The canonical map from the specified monomial quotient to the face-semigroup algebra.

[source] CLS2011
[locator] Lemma 3.2.5, pp.118-119; Theorem 3.2.6(d), proof on p.121; Proposition 3.2.7, p.121.
[relation] derived_quotient_construction
[source] Mathlib401d
[locator] Mathlib/RingTheory/Ideal/Quotient/Operations.lean, Ideal.Quotient.liftₐ.
[relation] existing_universal_property_construction
[status] definition; actual algebra homomorphism on the actual quotient.
[scope] The factorization proof uses orbitMonomialIdeal_le_kernel. Bijectivity is not assumed and remains a separate target.
-/
def orbitQuotientComparison (k : Type*) [CommRing k] {C F : Cone n} (hFC : F ≤ C) :
    (AddMonoidAlgebra k (dualSemigroup C) ⧸ orbitMonomialIdeal k C F) →ₐ[k]
      AddMonoidAlgebra k (orbitClosureSemigroup C F) :=
  Ideal.Quotient.liftₐ (orbitMonomialIdeal k C F) (orbitClosureProjection k hFC)
    (fun _ hp => orbitMonomialIdeal_le_kernel k hFC hp)

/-- The affine scheme of the constructed orbit-closure semigroup algebra.

[source] CLS2011
[locator] Proposition 3.2.7, p.121, orbit closures as toric varieties, specialized to an affine cone chart.
[relation] derived_affine_definition
[status] definition; actual affine Mathlib scheme.
[scope] Defined before any finite-generation or orbit-identification target is proved. Its coordinate algebra is the prescribed S_C intersect F-perp algebra.
-/
def orbitClosureScheme (k : Type*) [CommRing k] (C F : Cone n) : Scheme :=
  Spec (CommRingCat.of (AddMonoidAlgebra k (orbitClosureSemigroup C F)))

/-- The actual morphism into the ambient affine cone scheme.

[source] CLS2011
[locator] Theorem 3.2.6(d), proof on p.121; Proposition 3.2.7, p.121.
[relation] derived_affine_morphism_definition
[status] definition; actual Spec morphism of the constructed projection.
[scope] Closed immersion and image identification are separate targets; neither is an input to this definition.
-/
def orbitClosureInclusion (k : Type*) [CommRing k] {C F : Cone n}
    (hC : RationalPolyhedral C) (hFC : F ≤ C) :
    orbitClosureScheme k C F ⟶ coneScheme k hC :=
  Spec.map (CommRingCat.ofHom (orbitClosureProjection k hFC).toRingHom)

/-- The distinguished rational point, obtained by augmenting the orbit-closure algebra.

[source] CLS2011
[locator] Distinguished-point construction before Proposition 3.2.2, p.116; Lemma 3.2.5, pp.118-119.
[relation] definition_implementation_and_coefficient_generalization
[source] ToricBaseline20261106
[locator] Toric/Action.lean, declaration Toric.augmentation; Toric/Points.lean, declaration Toric.pointEquiv.
[relation] existing_definition_reuse
[status] definition; actual semigroup point of the ambient affine cone.
[scope] This rational point takes character values zero or one. It is distinct from orbitSchemePoint, which is the generic prime of the orbit closure.
-/
def orbitDistinguishedPoint (k : Type*) [CommRing k] {C F : Cone n} (hFC : F ≤ C) :
    SemigroupPoint k (dualSemigroup C) :=
  pointEquiv.symm ((augmentation (k := k)).comp (orbitClosureProjection k hFC))

/-- The actual orbit of the constructed distinguished point under the existing torus action.

[source] CLS2011
[locator] Definition O(sigma)=T_N dot gamma_sigma before Lemma 3.2.4, p.118; equation (3.2.5), p.118.
[relation] definition_implementation
[source] ToricBaseline20261106
[locator] Toric/Points.lean, declaration Toric.torusAction.
[relation] existing_definition_reuse
[status] definition; actual set of semigroup points.
[scope] The orbit is defined by the existing action and an actual point, not by a zero-pattern condition. Equivalence with that pattern is a target below.
-/
def orbitPointSet (k : Type*) [CommRing k] {C F : Cone n} (hFC : F ≤ C) :
    Set (SemigroupPoint k (dualSemigroup C)) :=
  Set.range (fun t : Torus k n =>
    torusAction (dualSemigroup C) t (orbitDistinguishedPoint k hFC))

/-- The scheme point attached to a rational semigroup evaluation.

[source] CLS2011
[locator] Proposition 1.3.1, p.35; Points and Semigroup Homomorphisms discussion, p.116.
[relation] scheme_point_reformulation
[source] Mathlib401d
[locator] Mathlib/RingTheory/Ideal/Maps.lean, RingHom.ker_isPrime.
[relation] existing_theorem_construction
[status] definition; actual point obtained from a proved prime kernel.
[scope] A field-valued algebra evaluation gives a prime ideal. The target is the existing cone scheme, without choosing a scheme point as an input.
-/
def schemePointOfSemigroupPoint (k : Type*) [Field k] {C : Cone n}
    (hC : RationalPolyhedral C) (p : SemigroupPoint k (dualSemigroup C)) : coneScheme k hC :=
  ⟨RingHom.ker (pointEquiv p).toRingHom, RingHom.ker_isPrime (pointEquiv p).toRingHom⟩

/-- The same torus orbit represented inside the actual affine scheme.

[source] CLS2011
[locator] Definition of O(sigma), p.118; Theorem 3.2.6, pp.119-121.
[relation] scheme_point_definition
[status] definition; actual subset of the cone scheme.
[scope] Uses field-valued evaluations. Over the complex numbers these are the classical points used in the source, and their Zariski closure is compared with the generic prime below.
-/
def orbitRationalSchemePoints (k : Type*) [Field k] {C F : Cone n}
    (hC : RationalPolyhedral C) (hFC : F ≤ C) : Set (coneScheme k hC) :=
  schemePointOfSemigroupPoint k hC '' orbitPointSet k hFC

/-- The explicit monomial ideal equals the kernel of the constructed algebra projection.

[source] CLS2011
[locator] Lemma 3.2.5, pp.118-119; Theorem 3.2.6(d), pp.119-121.
[relation] derived_monomial_kernel_formula_and_coefficient_generalization
[status] statement; target proposition defined, no proof supplied.
[scope] Uses the correct non-annihilating exponents and an equality of actual ideals. Arbitrary commutative coefficients are allowed; the proof is a coefficientwise monomial-algebra argument.
-/
def orbitMonomialKernelStatement (k : Type*) [CommRing k] {C F : Cone n} (hFC : F ≤ C) : Prop :=
  orbitMonomialIdeal k C F = orbitKernel k hFC

/-- The specified quotient comparison is an algebra isomorphism at the level of its actual map.

[source] CLS2011
[locator] Theorem 3.2.6(d), proof on p.121; Proposition 3.2.7, p.121, affine orbit-closure coordinate algebra.
[relation] derived_affine_presentation_and_coefficient_generalization
[status] statement; target proposition defined, no proof supplied.
[scope] Bijectivity concerns orbitQuotientComparison itself, so an unrelated abstract isomorphism cannot satisfy the target. This identifies both the original equations and the prescribed remaining exponents.
-/
def orbitQuotientPresentationStatement (k : Type*) [CommRing k] {C F : Cone n}
    (hFC : F ≤ C) : Prop :=
  Function.Bijective (orbitQuotientComparison k hFC)

/-- The actual orbit-closure morphism is a closed immersion.

[source] CLS2011
[locator] Theorem 3.2.6(d), proof on p.121; Proposition 3.2.7, p.121.
[relation] derived_closed_embedding_and_coefficient_generalization
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Morphisms/ClosedImmersion.lean, AlgebraicGeometry.IsClosedImmersion.spec_of_surjective.
[relation] existing_geometric_predicate_reuse
[status] statement; target proposition defined, no proof supplied.
[scope] This follows from surjectivity of the actual projection, not from an assumed embedding certificate. The target is valid over any commutative coefficient ring.
-/
def orbitClosureClosedImmersionStatement (k : Type*) [CommRing k] {C F : Cone n}
    (hC : RationalPolyhedral C) (hFC : F ≤ C) : Prop :=
  IsClosedImmersion (orbitClosureInclusion k hC hFC)

/-- The generic prime defines exactly the image of the constructed closed orbit-closure chart.

[source] CLS2011
[locator] Theorem 3.2.6(d), proof on p.121; Proposition 3.2.7, p.121.
[relation] derived_generic_point_formulation_and_coefficient_generalization
[status] statement; target proposition defined, no proof supplied.
[scope] Relates the actual scheme map to the Zariski closure of the actual prime point. A domain coefficient ring ensures irreducibility of the semigroup algebra.
-/
def orbitClosureGenericImageStatement (k : Type*) [CommRing k] [IsDomain k] {C F : Cone n}
    (hC : RationalPolyhedral C) (hFC : F ≤ C) : Prop :=
  Set.range (orbitClosureInclusion k hC hFC) =
    closure ({orbitSchemePoint k hC hFC} : Set (coneScheme k hC))

/-- The torus orbit is characterized by exactly which original characters are nonzero.

[source] CLS2011
[locator] Lemma 3.2.5, pp.118-119; Theorem 3.2.6(c), p.119, restriction to an ambient affine chart.
[relation] affine_face_reformulation
[status] statement; target proposition defined, no proof supplied.
[scope] Uses complex coefficients, rational polyhedrality and a genuine face of a strongly convex cone. The left side is the orbit constructed from the action, rather than a definition by the right-hand condition.
-/
def orbitCharacterCriterionStatement {C F : Cone n} (_hC : RationalPolyhedral C)
    (hFC : F.IsFaceOf C) (p : SemigroupPoint ℂ (dualSemigroup C)) : Prop :=
  StronglyConvex C →
    (p ∈ orbitPointSet ℂ hFC.le ↔
      ∀ u : dualSemigroup C,
        p (Multiplicative.ofAdd u) ≠ 0 ↔ (u : Lattice n) ∈ annihilatorLattice F)

/-- The complex torus orbit is Zariski dense in the closure determined by the constructed generic prime.

[source] CLS2011
[locator] Theorem 3.2.6(d), pp.119-121, classical and Zariski orbit closures; Proposition 3.2.7, p.121.
[relation] scheme_reformulation_of_orbit_closure
[status] statement; target proposition defined, no proof supplied.
[scope] This is the substantive identification between the previously constructed algebraic prime and the orbit of rational points. The result is not built into either definition.
-/
def orbitRationalClosureStatement {C F : Cone n} (hC : RationalPolyhedral C)
    (hFC : F.IsFaceOf C) : Prop :=
  StronglyConvex C →
    closure (orbitRationalSchemePoints ℂ hC hFC.le) =
      closure ({orbitSchemePoint ℂ hC hFC.le} : Set (coneScheme ℂ hC))

/-- Face containment is recovered from the containment of the actual monomial prime kernels.

[source] CLS2011
[locator] Theorem 3.2.6(d), p.119, proved pp.120-121.
[relation] affine_prime_ideal_reformulation
[status] statement; target proposition defined, no proof supplied.
[scope] Both input cones must be faces of the same strongly convex rational polyhedral cone. Kernel order is the reverse of containment of their zero loci, matching the orbit-closure order in the source.
-/
def orbitFaceOrderStatement {C F G : Cone n} (_hC : RationalPolyhedral C)
    (hFC : F.IsFaceOf C) (hGC : G.IsFaceOf C) : Prop :=
  StronglyConvex C →
    (orbitKernel ℂ hFC.le ≤ orbitKernel ℂ hGC.le ↔ F ≤ G)

/-- The actual generic scheme point has the codimension prescribed by its cone.

[source] CLS2011
[locator] Theorem 3.2.6(b), p.119; Proposition 3.2.7, p.121.
[relation] derived_codimension_reformulation
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Properties.lean, AlgebraicGeometry.idealHeight_eq_coheight.
[relation] existing_scheme_codimension_bridge
[status] statement; target proposition defined, no proof supplied.
[scope] The source gives orbit dimension n minus dim F. The target uses Mathlib's actual scheme-point coheight and requires the affine dimension/codimension bridge; it does not define codimension to be dim F.
-/
def orbitCodimensionStatement {C F : Cone n} (hC : RationalPolyhedral C)
    (hFC : F.IsFaceOf C) : Prop :=
  StronglyConvex C →
    Order.coheight (orbitSchemePoint ℂ hC hFC.le) = (coneDimension F : ℕ∞)

/-- The same orbit prime is preserved when the affine cone chart is enlarged.

[source] CLS2011
[locator] Equation (1.3.4), p.43; Theorem 3.2.6(c), p.119, compatibility with affine charts.
[relation] derived_chart_compatibility_and_coefficient_generalization
[status] statement; target proposition defined, no proof supplied.
[scope] An equality of actual scheme points under the already constructed faceSchemeMap. Its algebraic proof is compatibility of the explicit monomial kernels with restriction; no glued orbit point is assumed.
-/
def orbitChartCompatibilityStatement (k : Type*) [CommRing k] [IsDomain k]
    {C D F : Cone n} (hC : RationalPolyhedral C) (hD : RationalPolyhedral D)
    (hFD : F ≤ D) (hDC : D ≤ C) : Prop :=
  faceSchemeMap k hD hC hDC (orbitSchemePoint k hD hFD) =
    orbitSchemePoint k hC (hFD.trans hDC)

/-- The retained exponents lie in the actual annihilator character lattice.

[source] CLS2011
[locator] Lemma 3.2.4(a) and Lemma 3.2.5, p.118.
[relation] auxiliary_lattice_map_construction
[status] definition; actual additive homomorphism.
[scope] Keeps the original integer exponent and proves annihilator membership from orbitClosureSemigroup. No basis of the quotient lattice is chosen.
-/
def orbitExponentToAnnihilator (C F : Cone n) :
    orbitClosureSemigroup C F →+ annihilatorLattice F where
  toFun u := ⟨u, u.property.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Points of the orbit torus described by the actual annihilator lattice.

[source] CLS2011
[locator] Lemma 3.2.4(b) and Lemma 3.2.5, p.118, Hom_Z(sigma-perp intersect M, C-star).
[relation] definition_implementation_and_coefficient_generalization
[status] definition; actual type of multiplicative homomorphisms from the integral annihilator group.
[scope] This is a torus point model, not a claim that arbitrary homomorphisms between groups of complex torus points are algebraic. It is defined over any commutative ring using units.
-/
abbrev OrbitCharacterTorus (k : Type*) [CommRing k] (F : Cone n) :=
  Multiplicative (annihilatorLattice F) →* kˣ

/-- The orbit point obtained from a character of the annihilator lattice by the actual zero extension.

[source] CLS2011
[locator] Lemma 3.2.5, proof, pp.118-119, extension by zero outside the annihilator.
[relation] definition_implementation_and_coefficient_generalization
[source] Mathlib401d
[locator] Mathlib/Algebra/MonoidAlgebra/Basic.lean, AddMonoidAlgebra.lift; Mathlib/Algebra/Group/Units/Hom.lean, Units.coeHom.
[relation] existing_universal_property_construction
[status] definition; actual semigroup point.
[scope] The same constructed orbitClosureProjection enforces vanishing, and the supplied lattice character controls the retained exponents. Orbit membership and completeness of the parametrization are not assumed.
-/
def orbitPointOfCharacter (k : Type*) [CommRing k] {C F : Cone n} (hFC : F ≤ C)
    (t : OrbitCharacterTorus k F) : SemigroupPoint k (dualSemigroup C) :=
  pointEquiv.symm ((AddMonoidAlgebra.lift k k (orbitClosureSemigroup C F)
    ((Units.coeHom k).comp (t.comp (orbitExponentToAnnihilator C F).toMultiplicative))).comp
      (orbitClosureProjection k hFC))

/-- The orbit-closure semigroup is finitely generated in its original lattice.

[source] CLS2011
[locator] Distinguished-point semigroup-face argument, p.116; Proposition 3.2.7, p.121, affine orbit closure.
[relation] derived_finite_generation_generalization
[source] ToricBaseline20261106
[locator] Toric/DualGordan.lean, declaration Toric.RationalPolyhedral.dual_latticePoints_fg.
[relation] existing_theorem_input
[status] statement; target proposition defined, no proof supplied.
[scope] Retain the generators of the existing finite dual-semigroup generating set that annihilate F; annihilator_add_iff makes them generate the retained semigroup. This works for any subcone F <= C, beyond the source face case.
-/
def orbitClosureFiniteGenerationStatement {C F : Cone n} (_hC : RationalPolyhedral C)
    (_hFC : F ≤ C) : Prop :=
  (orbitClosureSemigroup C F).FG

/-- The retained semigroup generates exactly the character lattice of the orbit torus.

[source] CLS2011
[locator] Lemma 3.2.4(a), Lemma 3.2.5, pp.118-119; Proposition 3.2.7, p.121.
[relation] derived_character_lattice_identification
[status] statement; target proposition defined, no proof supplied.
[scope] Requires an actual face of a strongly convex rational polyhedral cone. The result can fail for an arbitrary interior subcone, so F <= C alone is deliberately insufficient here.
-/
def orbitCharacterGenerationStatement {C F : Cone n} (_hC : RationalPolyhedral C)
    (_hFC : F.IsFaceOf C) : Prop :=
  StronglyConvex C →
    AddSubgroup.closure (orbitClosureSemigroup C F : Set (Lattice n)) = annihilatorLattice F

/-- The specified character map parametrizes the torus orbit bijectively.

[source] CLS2011
[locator] Lemma 3.2.5, pp.118-119; Theorem 3.2.6(c), p.119, compatibility with the ambient affine chart.
[relation] affine_face_parametrization_reformulation
[status] statement; target proposition defined, no proof supplied.
[scope] Injectivity and the exact image concern orbitPointOfCharacter itself. The target identifies a concrete parametrization with the orbit defined from the original torus action, without replacing either construction by a desired conclusion.
-/
def orbitPointParametrizationStatement {C F : Cone n} (_hC : RationalPolyhedral C)
    (hFC : F.IsFaceOf C) : Prop :=
  StronglyConvex C →
    Function.Injective (orbitPointOfCharacter ℂ hFC.le) ∧
      Set.range (orbitPointOfCharacter ℂ hFC.le) = orbitPointSet ℂ hFC.le

end Toric.OrbitConeStatements
