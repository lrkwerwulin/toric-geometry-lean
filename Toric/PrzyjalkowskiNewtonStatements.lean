module
public import Toric.FanoMirrorStatements

/-!
# Newton polytopes and polar data for Przyjalkowski's toric LG models

The principal source is Przyjalkowski, `Toric Landau--Ginzburg models`,
arXiv:1809.09230v2, Section 2.2 and Definition 3.5. The lattice-polytope
background is Cox--Little--Schenck, `Toric Varieties`, Sections 2.2 and 8.3.

This module reuses the project's actual lattice, realization, pairing, finite
rational fans and primitive-ray enumerations. It constructs finite supports,
convex hulls, Minkowski sums and negative polars. It does not replace a toric
degeneration or a Calabi--Yau compactification by a combinatorial certificate.

The negative polar uses the inequality `<m,v> >= -1`. Reflexivity explicitly
requires the origin to be an interior point in the full ambient real space.
The zero polynomial has empty support and therefore empty Newton polytope.
Multiplication statements use complex coefficients, which have no zero
divisors. Positive powers and positive-dimensional complete fans carry the
necessary boundary-case hypotheses.

Every name ending in `Statement` is a proposition-valued definition. No proof
of that proposition, axiom, or admitted theorem is introduced here. Locators
label elementary derived targets as such rather than assigning them invented
theorem numbers in the source.
-/

@[expose] public noncomputable section

namespace Toric.PrzyjalkowskiNewtonStatements

open FanoMirrorStatements

variable {n : ℕ}

/-- The actual finite set of exponents with nonzero Laurent coefficient.

[source] Przyjalkowski2018v2; MathlibPinned
[locator] Section 3, paragraph preceding Definition 3.1, arXiv p.10; AddMonoidAlgebra.coeff and Finsupp.support.
[relation] implementation_of_laurent_support
[status] definition; actual finite support.
[scope] Complex Laurent polynomials in the existing coordinate lattice; the zero polynomial is allowed.
-/
def laurentSupport (f : AddMonoidAlgebra ℂ (Lattice n)) : Finset (Lattice n) :=
  f.coeff.support

/-- The Newton polytope is the real convex hull of the actual exponent support.

[source] Przyjalkowski2018v2; CLS2011
[locator] Definition 3.5, arXiv pp.10-11, Newton polytope N(f); Chapter 2, Section 2.2, lattice polytopes.
[relation] coordinate_implementation
[status] definition; actual subset of the real lattice space.
[scope] The empty-support convention gives an empty Newton polytope for f=0; no full-dimension or origin-interiority assertion is built in.
-/
def newtonPolytope (f : AddMonoidAlgebra ℂ (Lattice n)) : Set (RealSpace n) :=
  convexHull ℝ (realize '' (laurentSupport f : Set (Lattice n)))

/-- The fan polytope is the convex hull of the enumerated primitive ray vectors.

[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Section 2.2, arXiv p.9, definition of F(T); Toric.FanoMirrorStatements.RayEnumeration.
[relation] coordinate_implementation
[status] definition; actual finite convex hull.
[scope] Uses every actual one-dimensional cone through RayEnumeration, not arbitrary cone semigroup generators. No completeness or Fano property is asserted.
-/
def fanPolytope (fan : FiniteRationalFan n) (R : RayEnumeration fan) :
    Set (RealSpace n) :=
  convexHull ℝ (Set.range (fun i => realize (R.vector i)))

/-- Polar duality with the source's negative-one inequality convention.

[source] Przyjalkowski2018v2; CLS2011
[locator] Section 2.2, arXiv p.9, displayed definition of the dual polytope; Section 8.3, polar duality and reflexive polytopes.
[relation] coordinate_implementation_extended_to_sets
[status] definition; actual intersection of closed linear half-spaces.
[scope] Defined for any subset, without presupposing boundedness, convexity or the origin-interiority needed for polytope duality.
-/
def negativePolar (P : Set (RealSpace n)) : Set (RealSpace n) :=
  {m | ∀ v ∈ P, -1 ≤ realPairing m v}

/-- Minkowski sum represented by actual sums of pairs of points.

[source] CLS2011
[locator] Chapter 2, Section 2.2, Minkowski sums of polytopes.
[relation] set_theoretic_implementation
[status] definition; actual image of the Cartesian product under addition.
[scope] Defined for arbitrary subsets, including empty sets, in the existing real coordinate space.
-/
def minkowskiSum (P Q : Set (RealSpace n)) : Set (RealSpace n) :=
  {z | ∃ x ∈ P, ∃ y ∈ Q, z = x + y}

/-- Reflexivity with all boundedness, lattice and ambient-interiority data explicit.

[source] Przyjalkowski2018v2; CLS2011; ToricLocal20261125
[locator] Definition 2.7 and its preceding dual-polytope construction, arXiv p.9; CLS Section 8.3; Toric.FanoMirrorStatements.IsLatticePolytope.
[relation] hypothesis_explicit_coordinate_restatement
[status] definition; conjunction of concrete geometric predicates.
[scope] Both P and its negative polar have finite lattice convex-hull presentations, and zero lies in the full ambient interior of P. This does not construct a toric variety.
-/
def IsReflexivePolytope (P : Set (RealSpace n)) : Prop :=
  IsLatticePolytope P ∧ (0 : RealSpace n) ∈ interior P ∧
    IsLatticePolytope (negativePolar P)

/-- Finite Laurent support supplies a lattice-polytope presentation.

[source] Przyjalkowski2018v2; CLS2011; MathlibPinned
[locator] Definition 3.5, arXiv pp.10-11; CLS Section 2.2; Finsupp.support.
[relation] derived_finite_support_well_definedness
[status] statement; proposition defined, no proof supplied.
[scope] Includes the zero polynomial using the existing IsLatticePolytope convention allowing an empty finite presentation.
-/
def newtonLatticePolytopeStatement (f : AddMonoidAlgebra ℂ (Lattice n)) : Prop :=
  IsLatticePolytope (newtonPolytope f)

/-- The convex hull of finite realized support is compact and convex.

[source] CLS2011; MathlibPinned
[locator] Chapter 2, Section 2.2, polytopes as finite convex hulls; convexHull and finite-dimensional real topology.
[relation] derived_topological_well_definedness
[status] statement; proposition defined, no proof supplied.
[scope] Compactness and convexity hold also for the empty Newton polytope; nonemptiness is a separate target.
-/
def newtonCompactConvexStatement (f : AddMonoidAlgebra ℂ (Lattice n)) : Prop :=
  IsCompact (newtonPolytope f) ∧ Convex ℝ (newtonPolytope f)

/-- A Laurent polynomial has nonempty Newton polytope precisely when nonzero.

[source] CLS2011; MathlibPinned
[locator] Chapter 2, Section 2.2, convex-hull description; Finsupp.support and convexHull of the empty set.
[relation] derived_boundary_case
[status] statement; proposition defined, no proof supplied.
[scope] Makes the zero-polynomial convention explicit instead of silently treating every Newton polytope as nonempty.
-/
def newtonNonemptyStatement (f : AddMonoidAlgebra ℂ (Lattice n)) : Prop :=
  (newtonPolytope f).Nonempty ↔ f ≠ 0

/-- Each nonzero coefficient contributes its exponent to the Newton polytope.

[source] Przyjalkowski2018v2; MathlibPinned
[locator] Definition 3.5, arXiv pp.10-11; subset_convexHull applied to Laurent support.
[relation] derived_support_bridge
[status] statement; proposition defined, no proof supplied.
[scope] Uses actual nonzero coefficients; an exponent occurring in a cancelled presentation is not necessarily in support.
-/
def newtonContainsSupportStatement (f : AddMonoidAlgebra ℂ (Lattice n)) : Prop :=
  ∀ m : Lattice n, m ∈ laurentSupport f → realize m ∈ newtonPolytope f

/-- Containment in a convex set is equivalent to containment of every exponent.

[source] CLS2011; MathlibPinned
[locator] Chapter 2, Section 2.2, convex-hull characterization; convexHull_min.
[relation] derived_convex_hull_universal_property
[status] statement; proposition defined, no proof supplied.
[scope] The target set must be convex; the statement remains valid for zero Laurent polynomials.
-/
def newtonContainmentStatement (f : AddMonoidAlgebra ℂ (Lattice n))
    (P : Set (RealSpace n)) : Prop :=
  Convex ℝ P →
    (newtonPolytope f ⊆ P ↔ ∀ m ∈ laurentSupport f, realize m ∈ P)

/-- A nonzero complex coefficient rescaling preserves the Newton polytope.

[source] CLS2011; MathlibPinned
[locator] Chapter 2, Section 2.2, exponent-support description; coefficientwise scalar multiplication in AddMonoidAlgebra.
[relation] derived_algebraic_identity
[status] statement; proposition defined, no proof supplied.
[scope] Nonzero scaling is necessary; complex coefficients ensure multiplication by that scalar does not kill nonzero coefficients.
-/
def newtonScalarStatement (f : AddMonoidAlgebra ℂ (Lattice n)) (c : ℂ) : Prop :=
  c ≠ 0 → newtonPolytope (c • f) = newtonPolytope f

/-- A nonzero monomial has the singleton Newton polytope of its exponent.

[source] CLS2011; ToricLocal20261125
[locator] Chapter 2, Section 2.2, exponent-support description; Toric/Semigroup.lean, Toric.chi.
[relation] derived_monomial_case
[status] statement; proposition defined, no proof supplied.
[scope] Uses the existing monomial character element chi and requires its complex coefficient to be nonzero.
-/
def newtonMonomialStatement (m : Lattice n) (c : ℂ) : Prop :=
  c ≠ 0 →
    newtonPolytope (c • chi (k := ℂ) m) = {realize m}

/-- Multiplication by a character translates the Newton polytope by its exponent.

[source] CLS2011; ToricLocal20261125
[locator] Chapter 2, Section 2.2, lattice polytopes and monomial translation; Toric/Semigroup.lean, Toric.chi.
[relation] derived_algebraic_identity
[status] statement; proposition defined, no proof supplied.
[scope] Multiplication by a Laurent monomial is invertible. The equality also holds for f=0 because translation preserves the empty set.
-/
def newtonMonomialTranslationStatement (m : Lattice n)
    (f : AddMonoidAlgebra ℂ (Lattice n)) : Prop :=
  newtonPolytope (chi (k := ℂ) m * f) =
    (fun x => realize m + x) '' newtonPolytope f

/-- Addition can cancel support, hence only a convex-hull inclusion is claimed.

[source] CLS2011; MathlibPinned
[locator] Chapter 2, Section 2.2, Newton exponent sets; support inclusion for addition in Finsupp.
[relation] derived_algebraic_inclusion
[status] statement; proposition defined, no proof supplied.
[scope] No disjoint-support or sign condition is imposed, and equality is not asserted.
-/
def newtonAdditionStatement (f g : AddMonoidAlgebra ℂ (Lattice n)) : Prop :=
  newtonPolytope (f + g) ⊆
    convexHull ℝ (newtonPolytope f ∪ newtonPolytope g)

/-- Laurent multiplication adds Newton polytopes by Minkowski sum.

[source] CLS2011; Przyjalkowski2018v2
[locator] CLS Chapter 2, Section 2.2, Minkowski sums and Laurent exponent sets; Przyjalkowski Section 5.1, Definition 5.3, arXiv p.20, factorization along Minkowski decompositions.
[relation] derived_algebraic_identity
[status] statement; proposition defined, no proof supplied.
[scope] Over complex coefficients the exposed leading terms cannot disappear as in a coefficient ring with zero divisors. The empty-set cases f=0 or g=0 are included.
-/
def newtonMultiplicationStatement (f g : AddMonoidAlgebra ℂ (Lattice n)) : Prop :=
  newtonPolytope (f * g) = minkowskiSum (newtonPolytope f) (newtonPolytope g)

/-- A positive power dilates the Newton polytope by its exponent.

[source] CLS2011; MathlibPinned
[locator] Chapter 2, Section 2.2, Minkowski sums of a convex polytope; derived from Laurent multiplication.
[relation] derived_power_identity
[status] statement; proposition defined, no proof supplied.
[scope] The exponent is strictly positive; this avoids the false image-of-empty-set formula at f=0 and exponent zero.
-/
def newtonPositivePowerStatement (f : AddMonoidAlgebra ℂ (Lattice n))
    (d : ℕ) : Prop :=
  0 < d → newtonPolytope (f ^ d) =
    (fun x => (d : ℝ) • x) '' newtonPolytope f

/-- Any negative polar is a closed convex set.

[source] CLS2011; MathlibPinned
[locator] Section 8.3, polar inequalities; closed convex half-spaces for continuous linear functionals.
[relation] derived_half_space_property
[status] statement; proposition defined, no proof supplied.
[scope] Applies to arbitrary input subsets; it makes no boundedness or integrality claim for the polar.
-/
def negativePolarClosedConvexStatement (P : Set (RealSpace n)) : Prop :=
  IsClosed (negativePolar P) ∧ Convex ℝ (negativePolar P)

/-- Compactness of the input gives a neighborhood of zero in its negative polar.

[source] CLS2011; MathlibPinned
[locator] Section 8.3, polar-polytope construction; finite-dimensional boundedness and continuity of the coordinate pairing.
[relation] derived_uniform_pairing_bound
[status] statement; proposition defined, no proof supplied.
[scope] The input need not contain zero; compactness alone gives a uniform bound. Empty input and zero-dimensional space are allowed.
-/
def negativePolarOriginInteriorStatement (P : Set (RealSpace n)) : Prop :=
  IsCompact P → (0 : RealSpace n) ∈ interior (negativePolar P)

/-- Reversing containment reverses the direction of the polar inequalities.

[source] Przyjalkowski2018v2
[locator] Section 2.2, arXiv p.9, displayed definition of the dual polytope.
[relation] derived_order_property
[status] statement; proposition defined, no proof supplied.
[scope] Purely set-theoretic implication for the concrete negativePolar definition; no compactness hypothesis is needed.
-/
def negativePolarAntitoneStatement (P Q : Set (RealSpace n)) : Prop :=
  P ⊆ Q → negativePolar Q ⊆ negativePolar P

/-- Inequalities on a finite lattice set suffice on its entire convex hull.

[source] Przyjalkowski2018v2; CLS2011
[locator] Section 2.2, arXiv p.9, dual-polytope inequalities; CLS Section 2.2, finite convex hulls.
[relation] derived_finite_inequality_bridge
[status] statement; proposition defined, no proof supplied.
[scope] The finite input is allowed to be empty, in which case both sides are the whole real space.
-/
def negativePolarFiniteHullStatement (A : Finset (Lattice n)) : Prop :=
  negativePolar (convexHull ℝ (realize '' (A : Set (Lattice n)))) =
    {m | ∀ v ∈ A, -1 ≤ realPairing m (realize v)}

/-- Double negative polarity recovers a lattice polytope containing zero inside.

[source] CLS2011; Przyjalkowski2018v2
[locator] CLS Section 8.3, polar duality; Przyjalkowski Section 2.2, arXiv p.9, dual-polytope construction.
[relation] hypothesis_explicit_bipolar_statement
[status] statement; proposition defined, no proof supplied.
[scope] The lattice-polytope and ambient-interiority hypotheses ensure closedness, boundedness and the correct full-dimensional polar setting.
-/
def negativePolarInvolutionStatement (P : Set (RealSpace n)) : Prop :=
  IsLatticePolytope P → (0 : RealSpace n) ∈ interior P →
    negativePolar (negativePolar P) = P

/-- The negative polar of a reflexive lattice polytope is again reflexive.

[source] CLS2011; Przyjalkowski2018v2
[locator] CLS Section 8.3, reflexive-polytopes duality; Przyjalkowski Definition 2.7 and following notation, arXiv p.9.
[relation] derived_reflexive_duality
[status] statement; proposition defined, no proof supplied.
[scope] Uses the explicit origin-interiority and integral dual in IsReflexivePolytope; no toric-variety construction is used.
-/
def reflexiveDualStatement (P : Set (RealSpace n)) : Prop :=
  IsReflexivePolytope P → IsReflexivePolytope (negativePolar P)

/-- Zero is the only interior lattice point of a reflexive polytope.

[source] CLS2011; Przyjalkowski2018v2
[locator] CLS Section 8.3, reflexive lattice polytopes; Przyjalkowski Section 5.2, arXiv p.21, interior lattice points of a reflexive polytope and its dual.
[relation] coordinate_restatement
[status] statement; proposition defined, no proof supplied.
[scope] Tests actual lattice points via realize. The conclusion concerns the full ambient interior, not relative interior in a proper affine subspace.
-/
def reflexiveInteriorLatticePointStatement (P : Set (RealSpace n)) : Prop :=
  IsReflexivePolytope P →
    ∀ m : Lattice n, realize m ∈ interior P ↔ m = 0

/-- Every finite primitive-ray fan polytope has a lattice presentation.

[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Section 2.2, arXiv p.9, definition of F(T); Toric.FanoMirrorStatements.RayEnumeration and IsLatticePolytope.
[relation] derived_finiteness_bridge
[status] statement; proposition defined, no proof supplied.
[scope] Allows a rayless fan, whose fan polytope is empty under the chosen convention.
-/
def fanPolytopeLatticeStatement (fan : FiniteRationalFan n)
    (R : RayEnumeration fan) : Prop :=
  IsLatticePolytope (fanPolytope fan R)

/-- The fan-polytope polar is exactly the existing anticanonical inequality set.

[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Section 2.2, arXiv p.9, fan and dual polytopes; Toric.FanoMirrorStatements.anticanonicalPolytope.
[relation] derived_definition_bridge
[status] statement; proposition defined, no proof supplied.
[scope] Identifies actual subsets using the same ray enumeration and pairing. It does not identify a global canonical divisor.
-/
def fanNegativePolarStatement (fan : FiniteRationalFan n)
    (R : RayEnumeration fan) : Prop :=
  negativePolar (fanPolytope fan R) = anticanonicalPolytope fan R

/-- Nonzero coefficients make the ray potential's Newton polytope the fan polytope.

[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Introduction, arXiv p.3, Newton/fan-polytope comparison for a toric potential; Toric.FanoMirrorStatements.fanPotential and potentialSupportStatement.
[relation] derived_algebraic_combinatorial_bridge
[status] statement; proposition defined, no proof supplied.
[scope] RayEnumeration supplies distinct primitive exponents. The coefficient condition prevents missing rays; no period, compactification or toric degeneration follows from this equality alone.
-/
def fanPotentialNewtonStatement (fan : FiniteRationalFan n)
    (R : RayEnumeration fan) (c : Fin R.count → ℂ) : Prop :=
  (∀ i, c i ≠ 0) →
    newtonPolytope (fanPotential fan R c) = fanPolytope fan R

/-- The fan polytope does not depend on the finite primitive-ray enumeration.

[source] CLS2011; ToricLocal20261125
[locator] Section 1.2, unique primitive generator of a rational ray, p.29; Toric.FanoMirrorStatements.RayEnumeration.
[relation] derived_choice_independence
[status] statement; proposition defined, no proof supplied.
[scope] Both enumerations refer to the same actual fan. Uniqueness is for the positive primitive ray generator, not arbitrary semigroup generators.
-/
def fanPolytopeEnumerationIndependentStatement (fan : FiniteRationalFan n)
    (R S : RayEnumeration fan) : Prop :=
  fanPolytope fan R = fanPolytope fan S

/-- A positive-dimensional complete fan surrounds zero by its primitive rays.

[source] CLS2011; Przyjalkowski2018v2
[locator] CLS Theorem 3.4.1(c), completeness via the fan support; Section 1.2, generation of strongly convex polyhedral cones by rays; Przyjalkowski Section 2.2, fan polytope.
[relation] derived_complete_fan_convexity
[status] statement; proposition defined, no proof supplied.
[scope] Requires 0<n: in dimension zero a complete fan has no rays and its fan polytope, as defined here, is empty. This is not a Fano or reflexivity criterion.
-/
def completeFanOriginInteriorStatement (fan : FiniteRationalFan n)
    (R : RayEnumeration fan) : Prop :=
  0 < n → IsComplete fan →
    (0 : RealSpace n) ∈ interior (fanPolytope fan R)

end Toric.PrzyjalkowskiNewtonStatements

