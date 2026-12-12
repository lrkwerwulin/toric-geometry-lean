module
public import Toric.ProjectiveLineLGPresentationStatements
public import Toric.DifferentialStatements
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.Algebra.CharP.Two

/-!
# Actual relative differential and Jacobian data for the algebraic P1 potential

The source is the whole affine scheme Spec k[z,z^{-1}] and W=z+q/z.
For arbitrary commutative k and arbitrary q, the actual Euler derivation
z*d/dz gives delta(W)=z-q/z. Its principal ideal equals (z^2-q), and this
file constructs the quotient ring, its affine scheme, and its proved closed
immersion into the Laurent source. The equation W^2=4q holds in that
actual quotient. Evaluation at a unit z vanishes on delta(W) exactly when
z^2=q. These are algebraic statements, including over nonfields.

The actual Kaehler differential module relative to k[t], with t acting by W,
is constructed using the explicitly selected potentialAlgebra. The actual
span map 1 |-> z^{-1} dz is specified. Its surjectivity and kernel, and the
identification of the actual prime-local formally-unramified locus with
D(delta(W)), are two named targets in this module. Their independent proofs
and an explicit Jacobian-quotient/relative-differential linear equivalence
are in ProjectiveLineLGDifferentialProofs. This is an algebraic module and
prime-locus comparison; no analytic critical-locus identification is claimed.

For q a unit, the previously proved finite potential morphism is now also
proved proper using Mathlib's finite-implies-proper instance. This assertion
concerns the entire algebraic source, and does not assert properness of the
analytic annulus restriction. In characteristic two the square identity
z^2-a^2=(z-a)^2 is proved, so a two-distinct-reduced-critical-points claim is
not made in arbitrary characteristic. The characteristic-two Prop target
is discharged here; the two differential/locus targets are discharged in
ProjectiveLineLGDifferentialProofs.

Every declaration identifies the primary source or pinned source API and
whether it is a direct construction, a derived consequence, or a target
stated here with an independent proof in the named companion module. The ring generalization of the complex Laurent mirror formula is
explicit. There are no axioms or sorry proofs in this module.
-/

open CategoryTheory AlgebraicGeometry
open scoped Polynomial LaurentPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
@[expose] public noncomputable section
namespace Toric.ProjectiveLineLGDifferentialStatements
open Toric.ProjectiveLineLGAlgebraStatements Toric.ProjectiveLineLGPresentationStatements
universe u
variable (k : Type u) [CommRing k]

/-- The actual Euler derivation z*d/dz of the Laurent coordinate ring.

[source] CLS2011
[locator] Exercise 8.1.1(a), p.364: Euler action on a lattice character.
[relation] rank-one specialization of the previously constructed weightDerivation; arbitrary-ring generalization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Derivation/Basic.lean, Derivation.leibniz and Derivation.map_algebraMap; Mathlib/Algebra/MonoidAlgebra/Defs.lean, AddMonoidAlgebra.smul_single.
[relation] existing derivation and monomial APIs
[status] definition
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated.
-/
def eulerDerivation : Derivation k (LaurentCoordinateAlgebra k) (LaurentCoordinateAlgebra k) :=
  Toric.DifferentialStatements.weightDerivation k (AddMonoidHom.id ℤ)

/-- The Euler derivation acts on each Laurent monomial by its integral exponent.

[source] CLS2011
[locator] Exercise 8.1.1(a), p.364: Euler action on a lattice character.
[relation] rank-one specialization of the previously constructed weightDerivation; arbitrary-ring generalization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Derivation/Basic.lean, Derivation.leibniz and Derivation.map_algebraMap; Mathlib/Algebra/MonoidAlgebra/Defs.lean, AddMonoidAlgebra.smul_single.
[relation] existing derivation and monomial APIs
[status] proved
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated.
-/
theorem eulerDerivation_T (m : ℤ) :
    eulerDerivation k (LaurentPolynomial.T m) = (m : k) • LaurentPolynomial.T m := by
  change Toric.DifferentialStatements.weightOperator k (AddMonoidHom.id ℤ)
    (AddMonoidAlgebra.single m 1) = _
  rw [Toric.DifferentialStatements.weightOperator_single]
  change AddMonoidAlgebra.single m (1 * (m : k)) = (m : k) • AddMonoidAlgebra.single m 1
  rw [AddMonoidAlgebra.smul_single]
  simp only [one_mul, smul_eq_mul, mul_one]

/-- The logarithmic derivative of the actual Laurent potential.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived rank-one algebraic consequence; arbitrary commutative coefficient rings are an explicit generalization
[source] CLS2011
[locator] Exercise 8.1.1(a), p.364: Euler action on a lattice character.
[relation] rank-one specialization of the previously constructed weightDerivation; arbitrary-ring generalization
[status] definition
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated.
-/
def logarithmicDerivative (q : k) : LaurentCoordinateAlgebra k :=
  eulerDerivation k (potential k q)

/-- The logarithmic derivative is z-q/z.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived rank-one algebraic consequence; arbitrary commutative coefficient rings are an explicit generalization
[source] CLS2011
[locator] Exercise 8.1.1(a), p.364: Euler action on a lattice character.
[relation] rank-one specialization of the previously constructed weightDerivation; arbitrary-ring generalization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Derivation/Basic.lean, Derivation.leibniz and Derivation.map_algebraMap; Mathlib/Algebra/MonoidAlgebra/Defs.lean, AddMonoidAlgebra.smul_single.
[relation] existing derivation and monomial APIs
[status] proved
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated.
-/
theorem logarithmicDerivative_formula (q : k) :
    logarithmicDerivative k q = coordinate k - LaurentPolynomial.C q * inverseCoordinate k := by
  unfold logarithmicDerivative potential
  rw [map_add, Derivation.leibniz]
  have hc : eulerDerivation k (LaurentPolynomial.C q) = 0 :=
    (eulerDerivation k).map_algebraMap q
  rw [hc]
  simp only [coordinate, inverseCoordinate, eulerDerivation_T, Int.cast_one,
    one_smul, Int.cast_neg, neg_smul, smul_eq_mul]
  ring

/-- The explicit polynomial z^2-q in the Laurent coordinate ring.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived rank-one algebraic consequence; arbitrary commutative coefficient rings are an explicit generalization
[status] definition
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated.
-/
def jacobianPolynomial (q : k) : LaurentCoordinateAlgebra k :=
  coordinate k ^ 2 - LaurentPolynomial.C q

/-- Multiplication by the invertible coordinate transforms the logarithmic derivative to z^2-q.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived rank-one algebraic consequence; arbitrary commutative coefficient rings are an explicit generalization
[status] proved
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated.
-/
theorem coordinate_mul_logarithmicDerivative (q : k) :
    coordinate k * logarithmicDerivative k q = jacobianPolynomial k q := by
  rw [logarithmicDerivative_formula, jacobianPolynomial]
  calc
    _ = coordinate k ^ 2 - LaurentPolynomial.C q * (coordinate k * inverseCoordinate k) := by ring
    _ = _ := by rw [coordinate_mul_inverse, mul_one]

/-- The actual principal ideal generated by the logarithmic derivative.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived rank-one algebraic consequence; arbitrary commutative coefficient rings are an explicit generalization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Ideal/Span.lean, Ideal.span and Ideal.span_singleton_mul_left_unit; Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial.isUnit_T.
[relation] actual ideal and equality under multiplication by the Laurent coordinate unit
[status] definition
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated.
-/
def jacobianIdeal (q : k) : Ideal (LaurentCoordinateAlgebra k) :=
  Ideal.span {logarithmicDerivative k q}

/-- The Jacobian ideal equals the actual ideal (z^2-q).

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived rank-one algebraic consequence; arbitrary commutative coefficient rings are an explicit generalization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Ideal/Span.lean, Ideal.span and Ideal.span_singleton_mul_left_unit; Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial.isUnit_T.
[relation] actual ideal and equality under multiplication by the Laurent coordinate unit
[status] proved
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated.
-/
theorem jacobianIdeal_equation (q : k) :
    jacobianIdeal k q = Ideal.span {jacobianPolynomial k q} := by
  rw [← coordinate_mul_logarithmicDerivative]
  exact (Ideal.span_singleton_mul_left_unit (LaurentPolynomial.isUnit_T 1)
    (logarithmicDerivative k q)).symm

/-- The actual quotient of the Laurent algebra by the Jacobian ideal.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived rank-one algebraic consequence; arbitrary commutative coefficient rings are an explicit generalization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Ideal/Quotient/Defs.lean, Ideal.Quotient.mk, mk_surjective and eq_zero_iff_mem.
[relation] actual quotient ring and universal quotient map
[status] definition
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated. This is the displayed Jacobian quotient object. The equality of its underlying prime locus with the support of relative differentials is proved independently by ProjectiveLineLGDifferentialProofs.relativeDifferentialSupport.
-/
abbrev JacobianAlgebra (q : k) := LaurentCoordinateAlgebra k ⧸ jacobianIdeal k q

/-- The actual quotient homomorphism to the Jacobian algebra.

[source] Mathlib401d
[locator] Mathlib/RingTheory/Ideal/Quotient/Defs.lean, Ideal.Quotient.mk, mk_surjective and eq_zero_iff_mem.
[relation] actual quotient ring and universal quotient map
[status] definition
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated.
-/
def jacobianQuotientMap (q : k) : LaurentCoordinateAlgebra k →+* JacobianAlgebra k q :=
  Ideal.Quotient.mk _

/-- The affine scheme of the actual Jacobian quotient algebra.

[source] Mathlib401d
[locator] Mathlib/RingTheory/Ideal/Quotient/Defs.lean, Ideal.Quotient.mk, mk_surjective and eq_zero_iff_mem.
[relation] actual quotient ring and universal quotient map
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Scheme.lean, Scheme.Spec and Spec.map; Mathlib/AlgebraicGeometry/Morphisms/ClosedImmersion.lean, IsClosedImmersion.spec_of_surjective.
[relation] actual affine scheme and proved closed immersion
[status] definition
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated. This is the displayed Jacobian quotient object. The equality of its underlying prime locus with the support of relative differentials is proved independently by ProjectiveLineLGDifferentialProofs.relativeDifferentialSupport.
-/
def jacobianScheme (q : k) : Scheme := Spec (CommRingCat.of (JacobianAlgebra k q))

/-- The actual scheme morphism induced by the quotient map.

[source] Mathlib401d
[locator] Mathlib/RingTheory/Ideal/Quotient/Defs.lean, Ideal.Quotient.mk, mk_surjective and eq_zero_iff_mem.
[relation] actual quotient ring and universal quotient map
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Scheme.lean, Scheme.Spec and Spec.map; Mathlib/AlgebraicGeometry/Morphisms/ClosedImmersion.lean, IsClosedImmersion.spec_of_surjective.
[relation] actual affine scheme and proved closed immersion
[status] definition
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated. This is the displayed Jacobian quotient object. The equality of its underlying prime locus with the support of relative differentials is proved independently by ProjectiveLineLGDifferentialProofs.relativeDifferentialSupport.
-/
def jacobianInclusion (q : k) : jacobianScheme k q ⟶ mirrorScheme k :=
  Spec.map (CommRingCat.ofHom (jacobianQuotientMap k q))

/-- The Jacobian scheme inclusion is a closed immersion.

[source] Mathlib401d
[locator] Mathlib/RingTheory/Ideal/Quotient/Defs.lean, Ideal.Quotient.mk, mk_surjective and eq_zero_iff_mem.
[relation] actual quotient ring and universal quotient map
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Scheme.lean, Scheme.Spec and Spec.map; Mathlib/AlgebraicGeometry/Morphisms/ClosedImmersion.lean, IsClosedImmersion.spec_of_surjective.
[relation] actual affine scheme and proved closed immersion
[status] proved
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated. This is the displayed Jacobian quotient object. The equality of its underlying prime locus with the support of relative differentials is proved independently by ProjectiveLineLGDifferentialProofs.relativeDifferentialSupport.
-/
theorem jacobianInclusion_closed (q : k) : IsClosedImmersion (jacobianInclusion k q) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- The actual restriction of the potential morphism to the Jacobian scheme.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived rank-one algebraic consequence; arbitrary commutative coefficient rings are an explicit generalization
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Scheme.lean, Scheme.Spec and Spec.map; Mathlib/AlgebraicGeometry/Morphisms/ClosedImmersion.lean, IsClosedImmersion.spec_of_surjective.
[relation] actual affine scheme and proved closed immersion
[status] definition
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated. This is the displayed Jacobian quotient object. The equality of its underlying prime locus with the support of relative differentials is proved independently by ProjectiveLineLGDifferentialProofs.relativeDifferentialSupport.
-/
def jacobianPotentialMorphism (q : k) : jacobianScheme k q ⟶ potentialTarget k :=
  jacobianInclusion k q ≫ potentialMorphism k q

/-- The Laurent identity W^2-4q=(delta W)^2.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived rank-one algebraic consequence; arbitrary commutative coefficient rings are an explicit generalization
[status] proved
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated.
-/
theorem branchIdentity (q : k) :
    potential k q ^ 2 - 4 * LaurentPolynomial.C q = logarithmicDerivative k q ^ 2 := by
  rw [potential, logarithmicDerivative_formula]
  calc
    _ = (coordinate k - LaurentPolynomial.C q * inverseCoordinate k) ^ 2 +
      4 * LaurentPolynomial.C q * (coordinate k * inverseCoordinate k - 1) := by ring
    _ = _ := by rw [coordinate_mul_inverse]; ring

/-- The logarithmic derivative vanishes in its actual quotient algebra.

[source] Mathlib401d
[locator] Mathlib/RingTheory/Ideal/Quotient/Defs.lean, Ideal.Quotient.mk, mk_surjective and eq_zero_iff_mem.
[relation] actual quotient ring and universal quotient map
[source] Mathlib401d
[locator] Mathlib/RingTheory/Ideal/Span.lean, Ideal.span and Ideal.span_singleton_mul_left_unit; Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial.isUnit_T.
[relation] actual ideal and equality under multiplication by the Laurent coordinate unit
[status] proved
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated.
-/
theorem quotient_logarithmicDerivative (q : k) :
    jacobianQuotientMap k q (logarithmicDerivative k q) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

/-- The critical-value equation W^2=4q holds in the actual Jacobian algebra.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived rank-one algebraic consequence; arbitrary commutative coefficient rings are an explicit generalization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Ideal/Quotient/Defs.lean, Ideal.Quotient.mk, mk_surjective and eq_zero_iff_mem.
[relation] actual quotient ring and universal quotient map
[status] proved
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated.
-/
theorem quotient_branchEquation (q : k) :
    jacobianQuotientMap k q (potential k q) ^ 2 =
      4 * algebraMap k (JacobianAlgebra k q) q := by
  have h := congrArg (jacobianQuotientMap k q) (branchIdentity k q)
  simp only [map_sub, map_pow, map_mul, map_ofNat, quotient_logarithmicDerivative,
    zero_pow (by decide : 2 ≠ 0)] at h
  exact sub_eq_zero.mp h

/-- The actual relative Kaehler module for k[t] acting by the potential.

[source] Stacks00RS
[locator] Lemma 10.131.7, exact transitivity sequence and its proof.
[relation] derived relative differential presentation after the Laurent basis and dW calculation
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential and KaehlerDifferential.D; Mathlib/Algebra/Algebra/Defs.lean, RingHom.toAlgebra.
[relation] actual relative differential module for the explicitly selected potential algebra structure
[status] definition
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated. The k[t]-algebra structure is explicitly potentialAlgebra, so t acts by W. No default Laurent polynomial action t acting by z is substituted.
-/
abbrev RelativeDifferentials (q : k) :=
  letI := potentialAlgebra k q
  KaehlerDifferential (Polynomial k) (LaurentCoordinateAlgebra k)

/-- The actual element z^{-1} dz in the relative Kaehler module.

[source] Stacks00RX
[locator] Lemma 10.131.14, polynomial differential basis.
[relation] rank-one polynomial basis transported to the Laurent localization
[source] Stacks00RT
[locator] Lemma 10.131.8(2), localization of the target algebra.
[relation] Laurent localization and localization at a prime in the derived differential calculation
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential and KaehlerDifferential.D; Mathlib/Algebra/Algebra/Defs.lean, RingHom.toAlgebra.
[relation] actual relative differential module for the explicitly selected potential algebra structure
[status] definition
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated. The k[t]-algebra structure is explicitly potentialAlgebra, so t acts by W. No default Laurent polynomial action t acting by z is substituted.
-/
def relativeDlog (q : k) : RelativeDifferentials k q := by
  letI := potentialAlgebra k q
  exact inverseCoordinate k • KaehlerDifferential.D (Polynomial k)
    (LaurentCoordinateAlgebra k) (coordinate k)

/-- The actual linear map sending one to the specified relative logarithmic differential.

[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential and KaehlerDifferential.D; Mathlib/Algebra/Algebra/Defs.lean, RingHom.toAlgebra.
[relation] actual relative differential module for the explicitly selected potential algebra structure
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Span/Basic.lean, LinearMap.toSpanSingleton.
[relation] actual linear map from the specified relative logarithmic differential
[status] definition
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated. The k[t]-algebra structure is explicitly potentialAlgebra, so t acts by W. No default Laurent polynomial action t acting by z is substituted.
-/
def relativeDlogSpan (q : k) :
    letI := potentialAlgebra k q
    LaurentCoordinateAlgebra k →ₗ[LaurentCoordinateAlgebra k] RelativeDifferentials k q := by
  letI := potentialAlgebra k q
  exact LinearMap.toSpanSingleton _ _ (relativeDlog k q)

/-- The target that the logarithmic differential spans the relative module with kernel exactly the Jacobian ideal.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived rank-one algebraic consequence; arbitrary commutative coefficient rings are an explicit generalization
[source] Stacks00RX
[locator] Lemma 10.131.14, polynomial differential basis.
[relation] rank-one polynomial basis transported to the Laurent localization
[source] Stacks00RT
[locator] Lemma 10.131.8(2), localization of the target algebra.
[relation] Laurent localization and localization at a prime in the derived differential calculation
[source] Stacks00RS
[locator] Lemma 10.131.7, exact transitivity sequence and its proof.
[relation] derived relative differential presentation after the Laurent basis and dW calculation
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential and KaehlerDifferential.D; Mathlib/Algebra/Algebra/Defs.lean, RingHom.toAlgebra.
[relation] actual relative differential module for the explicitly selected potential algebra structure
[status] statement
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated. The k[t]-algebra structure is explicitly potentialAlgebra, so t acts by W. No default Laurent polynomial action t acting by z is substituted. Target proposition stated without proof in this module; its independent proof is in ProjectiveLineLGDifferentialProofs and indexed in discharged_targets. No hypothesis supplies the conclusion.
-/
def relativeDifferentialPresentationStatement (q : k) : Prop :=
  letI := potentialAlgebra k q
  Function.Surjective (relativeDlogSpan k q) ∧
    LinearMap.ker (relativeDlogSpan k q) = jacobianIdeal k q

/-- The actual prime-local formally-unramified locus of the potential algebra.

[source] Stacks00UO
[locator] Lemma 10.148.3, equivalence of formal unramifiedness and vanishing of the differential module.
[relation] derived identification of the prime-local formally-unramified locus
[source] Mathlib401d
[locator] Mathlib/RingTheory/Unramified/Locus.lean, Algebra.IsUnramifiedAt and Algebra.unramifiedLocus; Mathlib/RingTheory/Spectrum/Prime/Topology.lean, PrimeSpectrum.basicOpen.
[relation] existing actual locus and principal-open definitions
[status] definition
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated. The k[t]-algebra structure is explicitly potentialAlgebra, so t acts by W. No default Laurent polynomial action t acting by z is substituted.
-/
def potentialUnramifiedLocus (q : k) : Set (PrimeSpectrum (LaurentCoordinateAlgebra k)) :=
  letI := potentialAlgebra k q
  Algebra.unramifiedLocus (Polynomial k) (LaurentCoordinateAlgebra k)

/-- The target identifying the actual unramified locus with the complement of the Jacobian equation.

[source] Stacks00UO
[locator] Lemma 10.148.3, equivalence of formal unramifiedness and vanishing of the differential module.
[relation] derived identification of the prime-local formally-unramified locus
[source] Stacks00RX
[locator] Lemma 10.131.14, polynomial differential basis.
[relation] rank-one polynomial basis transported to the Laurent localization
[source] Stacks00RT
[locator] Lemma 10.131.8(2), localization of the target algebra.
[relation] Laurent localization and localization at a prime in the derived differential calculation
[source] Stacks00RS
[locator] Lemma 10.131.7, exact transitivity sequence and its proof.
[relation] derived relative differential presentation after the Laurent basis and dW calculation
[source] Mathlib401d
[locator] Mathlib/RingTheory/Unramified/Locus.lean, Algebra.IsUnramifiedAt and Algebra.unramifiedLocus; Mathlib/RingTheory/Spectrum/Prime/Topology.lean, PrimeSpectrum.basicOpen.
[relation] existing actual locus and principal-open definitions
[status] statement
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated. The k[t]-algebra structure is explicitly potentialAlgebra, so t acts by W. No default Laurent polynomial action t acting by z is substituted. Target proposition stated without proof in this module; its independent proof is in ProjectiveLineLGDifferentialProofs and indexed in discharged_targets. No hypothesis supplies the conclusion.
-/
def unramifiedLocusStatement (q : k) : Prop :=
  potentialUnramifiedLocus k q = PrimeSpectrum.basicOpen (logarithmicDerivative k q)

/-- A unit-valued point annihilates the logarithmic derivative exactly when z^2=q.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived rank-one algebraic consequence; arbitrary commutative coefficient rings are an explicit generalization
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial.eval2_C and eval2_T (Lean identifiers eval₂_C and eval₂_T); Mathlib/Algebra/Group/Units/Basic.lean, IsUnit.mul_left_inj.
[relation] actual evaluation and cancellation by a unit
[status] proved
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated. The point is a unit of k; this is an equation criterion, not a count of distinct geometric critical points.
-/
theorem pointJacobianCriterion (q : k) (z : kˣ) :
    pointEvaluation k z (logarithmicDerivative k q) = 0 ↔ (z : k) ^ 2 = q := by
  have hz : IsUnit (z : k) := z.isUnit
  have h := congrArg (pointEvaluation k z) (coordinate_mul_logarithmicDerivative k q)
  simp only [map_mul, jacobianPolynomial, map_sub, map_pow] at h
  have hcoord : pointEvaluation k z (coordinate k) = (z : k) := by
    simp [pointEvaluation, coordinate, LaurentPolynomial.eval₂_T]
  have hconst : pointEvaluation k z (LaurentPolynomial.C q) = q := by
    simp [pointEvaluation]
  rw [hcoord,hconst] at h
  constructor
  · intro he
    rw [he,mul_zero] at h
    exact sub_eq_zero.mp h.symm
  · intro he
    rw [he,sub_self] at h
    exact (hz.mul_left_inj).mp (by simpa using h)

/-- The whole algebraic potential morphism is proper when q is a unit.

[source] Stacks01WN
[locator] Lemma 29.45.11, implication finite implies affine and proper.
[relation] direct consequence of the already proved finite potential morphism
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Morphisms/Proper.lean, IsProper and the IsFinite-to-IsProper instances; IsFinite.iff_isProper_and_isAffineHom.
[relation] existing proved scheme properness interface
[status] proved
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated. Here q is required to be a unit. Properness is proved for the whole algebraic Laurent source, not for an analytic annulus restriction.
-/
theorem potentialMorphism_proper (q : kˣ) : IsProper (potentialMorphism k (q : k)) := by
  let : IsFinite (potentialMorphism k (q : k)) := potentialFiniteMorphism k q
  infer_instance

/-- The characteristic-two square identity as an explicit target proposition.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived rank-one algebraic consequence; arbitrary commutative coefficient rings are an explicit generalization
[source] Mathlib401d
[locator] Mathlib/Algebra/CharP/Two.lean, CharTwo.two_eq_zero; ordinary commutative-ring square identity.
[relation] proved characteristic-two algebraic specialization
[status] statement
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated. Assumes CharP k 2 and q=a^2. It does not assert reducedness or two distinct critical points. Discharged in this module by characteristicTwoSquare.
-/
def characteristicTwoSquareStatement [CharP k 2] (a : k) : Prop :=
  jacobianPolynomial k (a ^ 2) = (coordinate k - LaurentPolynomial.C a) ^ 2

/-- The characteristic-two square identity is proved.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived rank-one algebraic consequence; arbitrary commutative coefficient rings are an explicit generalization
[source] Mathlib401d
[locator] Mathlib/Algebra/CharP/Two.lean, CharTwo.two_eq_zero; ordinary commutative-ring square identity.
[relation] proved characteristic-two algebraic specialization
[status] proved
[proves] Toric.ProjectiveLineLGDifferentialStatements.characteristicTwoSquareStatement
[scope] The coefficient ring is an arbitrary commutative ring; q need not be a unit unless explicitly stated. Assumes CharP k 2 and q=a^2. It does not assert reducedness or two distinct critical points.
-/
theorem characteristicTwoSquare [CharP k 2] (a : k) :
    characteristicTwoSquareStatement k a := by
  have htwo : (2 : LaurentCoordinateAlgebra k) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg LaurentPolynomial.C (CharTwo.two_eq_zero (R := k))
  have hneg : -(LaurentPolynomial.C a ^ 2) = LaurentPolynomial.C a ^ 2 := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← two_mul, htwo, zero_mul]
  unfold characteristicTwoSquareStatement jacobianPolynomial
  rw [map_pow, sub_sq, htwo, zero_mul, zero_mul, sub_zero, sub_eq_add_neg, hneg]

end Toric.ProjectiveLineLGDifferentialStatements
