module
public import Toric.PrzyjalkowskiNewtonStatements
public import Toric.PrzyjalkowskiPeriodStatements
public import Toric.PrzyjalkowskiQuantumPeriodStatements
public import Toric.PrzyjalkowskiAnalyticPeriodStatements
public import Toric.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# General-rank Givental coordinate models and the Givental integral

Definition 7.4 is implemented as an actual parameter Laurent algebra, a quotient
by the charge and nef-partition coordinate equations, its affine spectrum and
its residual superpotential. The model-to-variety association still requires
the toric divisor exact sequence and a geometric nef-partition; the coordinate
partition alone is not advertised as that geometric assertion.
Definition 7.7 is an actual normalized angular Bochner integral. Its convergence,
coefficient formula, and independence of radii are explicit unproved targets.
No Gromov--Witten invariant or virtual fundamental class is postulated.
All Statement declarations are definitions of propositions, not axioms.
-/

@[expose] public noncomputable section

namespace Toric.PrzyjalkowskiGiventalStatements

open FanoMirrorStatements PrzyjalkowskiNewtonStatements PrzyjalkowskiPeriodStatements
open CategoryTheory
open MeasureTheory
open scoped BigOperators

variable {n : ℕ}

/-- The actual parameter torus coordinate ring.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Section 7.1, before Definition 7.4.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] A free Picard lattice basis has rank rho. This coordinate presentation does not assert the existence of that basis for an arbitrary variety.
-/
abbrev GiventalParameterRing (ρ : ℕ) := LaurentAlgebra ℂ ρ

/-- The ambient Laurent ring over the parameter ring.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.4, ambient torus.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] There are s torus variables and rho invertible parameters.
-/
abbrev GiventalAmbientRing (ρ s : ℕ) := LaurentAlgebra (GiventalParameterRing ρ) s

/-- A chosen coordinate character.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.4, variables u_j.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Works over any commutative coefficient ring.
-/
def coordinateCharacter {k : Type*} [CommRing k] {s : ℕ} (j : Fin s) :
    LaurentAlgebra k s := chi (Pi.single j 1)

/-- The integer map whose kernel is the relation lattice among fan rays.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Section 7.1, dual divisor exact sequence preceding Definition 7.4.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Actual integer linear combination of specified ray vectors.
-/
def rayRelationMap {N s : ℕ} (v : Fin s → Lattice N) : Lattice s →ₗ[ℤ] Lattice N :=
  ∑ j, (LinearMap.proj j).smulRight (v j)

/-- The charge rows form an integral basis of all ray relations.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Section 7.1, dual exact sequence.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] This condition records the relation-lattice source of monomial exponents. It does not identify this lattice with the Picard lattice without the toric divisor sequence.
-/
def IsChargeBasis {N ρ s : ℕ} (v : Fin s → Lattice N)
    (R : Fin ρ → Lattice s) : Prop :=
  LinearIndependent ℤ R ∧ Submodule.span ℤ (Set.range R) = LinearMap.ker (rayRelationMap v)

/-- A labelled partition of ambient torus variables.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Section 7.1, nef-partition data E_0,...,E_l.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The geometric nef and divisor-class conditions are separate; this is the exact combinatorial partition supplied to the construction.
-/
structure CoordinatePartition (s l : ℕ) where
  block : Fin (l + 1) → Finset (Fin s)
  disjoint : ∀ i j, i ≠ j → Disjoint (block i) (block j)
  cover : ∀ j : Fin s, ∃ i, j ∈ block i

/-- Sum of the variables in a specified block.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.4, partition equations.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] A genuine Laurent polynomial, including the empty-block sum zero.
-/
def blockSum {k : Type*} [CommRing k] {s : ℕ} (E : Finset (Fin s)) :
    LaurentAlgebra k s := ∑ j ∈ E, coordinateCharacter j

/-- The monomial relation R_i=q_i as a polynomial equation.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.4, equation (7.5).
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Negative exponents in the charge matrix are permitted.
-/
def universalChargeEquation {ρ s : ℕ} (R : Fin ρ → Lattice s) (i : Fin ρ) :
    GiventalAmbientRing ρ s :=
  chi (R i) - algebraMap (GiventalParameterRing ρ) (GiventalAmbientRing ρ s)
    (coordinateCharacter i)

/-- The ideal of the universal Givental model.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.4.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] It is generated by all monomial relations and the l non-residual block equations.
-/
def universalGiventalIdeal {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) : Ideal (GiventalAmbientRing ρ s) :=
  Ideal.span (Set.range (universalChargeEquation R) ∪
    Set.range (fun j : Fin l => (blockSum (E.block j.succ) : GiventalAmbientRing ρ s) - 1))

/-- The actual quotient coordinate ring of the universal model.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.4.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Quotients are defined without assuming reducedness, smoothness or nonemptiness.
-/
abbrev UniversalGiventalRing {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) := GiventalAmbientRing ρ s ⧸ universalGiventalIdeal R E

/-- The universal model as an affine scheme.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.4.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Actual Spec of the quotient ring.
-/
def universalGiventalScheme {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) : AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Spec (CommRingCat.of (UniversalGiventalRing R E))

/-- The family map to the parameter torus.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.4.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Induced by the actual coefficient algebra map into the quotient.
-/
def universalGiventalBaseMap {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) :
    universalGiventalScheme R E ⟶ AlgebraicGeometry.Spec (CommRingCat.of (GiventalParameterRing ρ)) :=
  AlgebraicGeometry.Spec.map (CommRingCat.ofHom
    ((Ideal.Quotient.mk (universalGiventalIdeal R E)).comp
      (algebraMap (GiventalParameterRing ρ) (GiventalAmbientRing ρ s))))

/-- The residual-block superpotential in the universal coordinate ring.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.4.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] This is the quotient class of the actual sum, not an independent symbol.
-/
def universalGiventalPotential {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) : UniversalGiventalRing R E :=
  Ideal.Quotient.mk (universalGiventalIdeal R E) (blockSum (E.block 0))

/-- Parameter values associated with a complex divisor coordinate vector.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.4, q_i=exp(r_i).
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The exponential is packaged as a unit using its established nonvanishing theorem.
-/
def divisorParameterPoint {ρ : ℕ} (r : Fin ρ → ℂ) : Torus ℂ ρ :=
  fun i => Units.mk0 (Complex.exp (r i)) (Complex.exp_ne_zero _)

/-- The specialized monomial equation.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.4.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Every parameter q_i is nonzero, as required by the parameter torus.
-/
def specializedChargeEquation {ρ s : ℕ} (R : Fin ρ → Lattice s)
    (q : Torus ℂ ρ) (i : Fin ρ) : LaurentAlgebra ℂ s :=
  chi (R i) - algebraMap ℂ (LaurentAlgebra ℂ s) (q i : ℂ)

/-- The ideal of a fixed-parameter Givental model.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.4, LG(Y,D).
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The same partition equations are retained after specialization.
-/
def specializedGiventalIdeal {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) (q : Torus ℂ ρ) : Ideal (LaurentAlgebra ℂ s) :=
  Ideal.span (Set.range (specializedChargeEquation R q) ∪
    Set.range (fun j : Fin l => (blockSum (E.block j.succ) : LaurentAlgebra ℂ s) - 1))

/-- The specialized quotient ring.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.4.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] No geometric regularity assertion is built into the abbreviation.
-/
abbrev SpecializedGiventalRing {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) (q : Torus ℂ ρ) :=
  LaurentAlgebra ℂ s ⧸ specializedGiventalIdeal R E q

/-- The specialized affine scheme.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.4.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Actual Spec of the specialized quotient ring.
-/
def specializedGiventalScheme {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) (q : Torus ℂ ρ) : AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Spec (CommRingCat.of (SpecializedGiventalRing R E q))

/-- The specialized residual-block superpotential.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.4.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] It is an actual quotient-ring element.
-/
def specializedGiventalPotential {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) (q : Torus ℂ ρ) : SpecializedGiventalRing R E q :=
  Ideal.Quotient.mk (specializedGiventalIdeal R E q) (blockSum (E.block 0))

/-- Specialization of all Laurent coefficients by evaluating the parameter torus.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.4.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] A ring homomorphism preserves each ambient u character.
-/
def giventalCoefficientSpecialization {ρ s : ℕ} (q : Torus ℂ ρ) :
    GiventalAmbientRing ρ s →+* LaurentAlgebra ℂ s :=
  AddMonoidAlgebra.mapRingHom (Lattice s) (evaluateLaurent q).toRingHom

/-- Kernel condition needed for specialization to descend to the quotient.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.4; Ideal.Quotient.lift.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] This precise proposition is an explicit argument of the descended map below.
-/
def giventalSpecializationKernelStatement {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) (q : Torus ℂ ρ) : Prop :=
  ∀ x ∈ universalGiventalIdeal R E,
    Ideal.Quotient.mk (specializedGiventalIdeal R E q) (giventalCoefficientSpecialization q x) = 0

/-- The descended specialization homomorphism with its kernel proof explicit.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.4; Ideal.Quotient.lift.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] No axiom supplies the kernel theorem; constructing this homomorphism requires a proof of the preceding statement.
-/
def giventalSpecialization {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) (q : Torus ℂ ρ)
    (h : giventalSpecializationKernelStatement R E q) :
    UniversalGiventalRing R E →+* SpecializedGiventalRing R E q :=
  Ideal.Quotient.lift (universalGiventalIdeal R E)
    ((Ideal.Quotient.mk (specializedGiventalIdeal R E q)).comp (giventalCoefficientSpecialization q)) h

/-- Specialization commutes with the actual potential.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.4.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] The required well-definedness witness remains explicit.
-/
def giventalPotentialSpecializationStatement {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) (q : Torus ℂ ρ)
    (h : giventalSpecializationKernelStatement R E q) : Prop :=
  giventalSpecialization R E q h (universalGiventalPotential R E) =
    specializedGiventalPotential R E q

/-- Specialized models are scheme-theoretic fibres of the universal family.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.4; Stacks 01JQ affine fibre products.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] Actual categorical pullback over the parameter torus; the statement does not replace fibres by complex-point sets.
-/
def giventalFiberComparisonStatement {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) (q : Torus ℂ ρ) : Prop :=
  Nonempty (CategoryTheory.Limits.pullback (universalGiventalBaseMap R E)
    (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (evaluateLaurent q).toRingHom)) ≅
      specializedGiventalScheme R E q)

/-- The two standard potentials differ by the number of defining equations.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Remark 7.6.
[relation] literature_statement
[status] statement; proposition defined without a proof.
[scope] Partition disjointness and coverage are part of CoordinatePartition.
-/
def giventalPotentialShiftStatement {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) (q : Torus ℂ ρ) : Prop :=
  Ideal.Quotient.mk (specializedGiventalIdeal R E q)
    (∑ j : Fin s, coordinateCharacter j) = specializedGiventalPotential R E q + (l : ℕ)

/-- The analytic denominator from the partition equations.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.7 and equation (7.8).
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The residual block E_0 is included, as in the displayed integral.
-/
def giventalBlockDenominator {s l : ℕ} (E : CoordinatePartition s l)
    (u : Torus ℂ s) : ℂ :=
  ∏ j, (1 - evaluateLaurent u (blockSum (E.block j)))

/-- The actual parametrized Givental integrand.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.7 and equation (7.8).
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The normalized logarithmic volume form becomes the unit-cube measure under the existing angular parametrization.
-/
def giventalIntegrand {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) (r : PrzyjalkowskiAnalyticPeriodStatements.PositiveRadii s)
    (q : Fin ρ → ℂ) (θ : Fin s → ℝ) : ℂ :=
  let u := PrzyjalkowskiAnalyticPeriodStatements.angularTorusPoint r θ
  ((∏ i, (1 - q i / (character (R i) u : ℂ))) * giventalBlockDenominator E u)⁻¹

/-- Givental integral as an actual complex Bochner integral.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.7 and equation (7.8).
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The total integral is defined everywhere; its period interpretation requires the explicit nonvanishing and convergence conditions below.
-/
def giventalIntegral {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) (r : PrzyjalkowskiAnalyticPeriodStatements.PositiveRadii s)
    (q : Fin ρ → ℂ) : ℂ :=
  ∫ θ, giventalIntegrand R E r q θ ∂(PrzyjalkowskiAnalyticPeriodStatements.angularMeasure s)

/-- A sufficient small-polycircle condition for block denominators.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.7; geometric-series justification of equation (7.8).
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Every sum of coordinate radii in a partition block is strictly less than one.
-/
def GiventalRadiusCondition {s l : ℕ} (E : CoordinatePartition s l)
    (r : PrzyjalkowskiAnalyticPeriodStatements.PositiveRadii s) : Prop :=
  ∀ j, (∑ v ∈ E.block j, (r v).val) < 1

/-- A sufficient parameter polydisc for all charge denominators.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.7; geometric-series expansion of (1-q_i/R_i)^(-1).
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The character evaluated at positive radii is a nonzero complex unit.
-/
def giventalParameterDomain {ρ s : ℕ} (R : Fin ρ → Lattice s)
    (r : PrzyjalkowskiAnalyticPeriodStatements.PositiveRadii s) : Set (Fin ρ → ℂ) :=
  {q | ∀ i, ‖q i‖ < ‖(character (R i)
    (fun j => PrzyjalkowskiAnalyticPeriodStatements.radiusUnit (r j)) : ℂ)‖}

/-- The exponent vector determined by a nonnegative parameter multidegree.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.7; expansion of the charge denominators.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] An actual finite integer linear combination of the charge rows.
-/
def giventalDegreeVector {ρ s : ℕ} (R : Fin ρ → Lattice s) (β : Fin ρ →₀ ℕ) : Lattice s :=
  ∑ i, (β i : ℤ) • R i

/-- Actual integral coefficients of the multivariate Givental series.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.7 and equation (7.8).
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The coefficient is constructed from the integral before any combinatorial formula is asserted.
-/
def giventalIntegralCoefficient {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) (r : PrzyjalkowskiAnalyticPeriodStatements.PositiveRadii s)
    (β : Fin ρ →₀ ℕ) : ℂ :=
  ∫ θ, ((character (-(giventalDegreeVector R β))
    (PrzyjalkowskiAnalyticPeriodStatements.angularTorusPoint r θ) : ℂ) /
    giventalBlockDenominator E (PrzyjalkowskiAnalyticPeriodStatements.angularTorusPoint r θ))
    ∂(PrzyjalkowskiAnalyticPeriodStatements.angularMeasure s)

/-- The actual multivariate formal series of the integral coefficients.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.7.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The index is the finite-support multidegree used by mathlib MvPowerSeries.
-/
def giventalIntegralSeries {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) (r : PrzyjalkowskiAnalyticPeriodStatements.PositiveRadii s) :
    MvPowerSeries (Fin ρ) ℂ := giventalIntegralCoefficient R E r

/-- The factorial coefficient expression supplied by blockwise multinomial expansion.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.7; derived coefficient computation.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] A negative ambient exponent gives zero. All factorial denominators are genuine positive integers embedded in C.
-/
def giventalFactorialCoefficient {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) (β : Fin ρ →₀ ℕ) : ℂ :=
  let d := giventalDegreeVector R β
  if ∀ v, 0 ≤ d v then
    (∏ j, (Nat.factorial (∑ v ∈ E.block j, (d v).toNat) : ℂ)) /
      (∏ v, (Nat.factorial (d v).toNat : ℂ)) else 0

/-- Nonvanishing of the actual Givental denominator along the polycircle.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.7; geometric-series sufficient bounds.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] Both kinds of denominator are controlled by explicit strict norm bounds.
-/
def giventalDenominatorNonzeroStatement {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) (r : PrzyjalkowskiAnalyticPeriodStatements.PositiveRadii s)
    (q : Fin ρ → ℂ) : Prop :=
  GiventalRadiusCondition E r → q ∈ giventalParameterDomain R r →
    ∀ θ, let u := PrzyjalkowskiAnalyticPeriodStatements.angularTorusPoint r θ
      (∏ i, (1 - q i / (character (R i) u : ℂ))) * giventalBlockDenominator E u ≠ 0

/-- Integrability on an allowed polycircle.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.7; compact-cube continuity and nonvanishing denominator.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] This theorem is needed to interpret the total Bochner integral as the intended period.
-/
def giventalIntegrableStatement {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) (r : PrzyjalkowskiAnalyticPeriodStatements.PositiveRadii s)
    (q : Fin ρ → ℂ) : Prop :=
  GiventalRadiusCondition E r → q ∈ giventalParameterDomain R r →
    MeasureTheory.Integrable (giventalIntegrand R E r q)
      (PrzyjalkowskiAnalyticPeriodStatements.angularMeasure s)

/-- Integral coefficient equals the exact multinomial factorial expression.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.7; derived geometric and multinomial series calculation.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] This is a statement about the Givental integral, not a claim that Gromov--Witten invariants have been constructed.
-/
def giventalCoefficientFormulaStatement {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) (r : PrzyjalkowskiAnalyticPeriodStatements.PositiveRadii s)
    (β : Fin ρ →₀ ℕ) : Prop :=
  GiventalRadiusCondition E r →
    giventalIntegralCoefficient R E r β = giventalFactorialCoefficient R E β

/-- Convergent multivariate power-series expansion of the actual integral.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.7.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] Summation is over all finite-support nonnegative parameter multidegrees.
-/
def giventalIntegralExpansionStatement {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) (r : PrzyjalkowskiAnalyticPeriodStatements.PositiveRadii s)
    (q : Fin ρ → ℂ) : Prop :=
  GiventalRadiusCondition E r → q ∈ giventalParameterDomain R r →
    HasSum (fun β : Fin ρ →₀ ℕ => giventalIntegralCoefficient R E r β *
      ∏ i, q i ^ β i) (giventalIntegral R E r q)

/-- Coefficient-series independence from the chosen sufficiently small radii.

[source] Przyjalkowski2018v2; MathlibPinned; ToricLocal20261125
[locator] Definition 7.7.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] Only admissible radii are compared; no contour is moved through a pole.
-/
def giventalRadiusIndependentStatement {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l)
    (r r' : PrzyjalkowskiAnalyticPeriodStatements.PositiveRadii s) : Prop :=
  GiventalRadiusCondition E r → GiventalRadiusCondition E r' →
    giventalIntegralSeries R E r = giventalIntegralSeries R E r' 

/-- Analytic specialization along an anticanonical direction and divisor coordinates.
[source] Przyjalkowski2018v2
[locator] Definition 7.7, paragraph after equation (7.8).
[relation] actual_analytic_substitution
[status] definition; actual complex-valued integral after substitution.
[scope] This follows the positive exponential sign printed in Section 7.1. It is not silently identified with the negative divisor-twist convention of Definition 2.4.
-/
def specializedGiventalIntegral {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) (r : PrzyjalkowskiAnalyticPeriodStatements.PositiveRadii s)
    (κ : Fin ρ → ℕ) (D : Fin ρ → ℂ) (t : ℂ) : ℂ :=
  giventalIntegral R E r (fun i => Complex.exp (D i) * t ^ κ i)

/-- Formal specialization with finite anticanonical degree fibres.
[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Definition 7.7, after equation (7.8); QuantumPeriodStatements.degreeFiberMembershipStatement.
[relation] actual_finite_coefficient_construction
[status] definition; actual one-variable power series.
[scope] Every kappa_i is positive, so each degree fibre is finite. The minus D argument compensates for the negative sign in the separately named numerical divisorWeight operation.
-/
def specializedGiventalSeries {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) (r : PrzyjalkowskiAnalyticPeriodStatements.PositiveRadii s)
    (κ : Fin ρ → ℕ) (_hκ : ∀ i, 0 < κ i) (D : Fin ρ → ℂ) : PowerSeries ℂ :=
  PrzyjalkowskiQuantumPeriodStatements.anticanonicalSpecialization κ (-D)
    (fun β => giventalIntegralCoefficient R E r (Finsupp.equivFunOnFinite.symm β))

/-- The coefficient of the specialized Givental series.
[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Definition 7.7, anticanonical specialization; QuantumPeriodStatements.degreeFiber.
[relation] derived_well_definedness
[status] statement; proposition defined without proof.
[scope] The explicit positive exponential weight permits checking the divisor sign.
-/
def specializedGiventalCoefficientStatement {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) (r : PrzyjalkowskiAnalyticPeriodStatements.PositiveRadii s)
    (κ : Fin ρ → ℕ) (hκ : ∀ i, 0 < κ i) (D : Fin ρ → ℂ) (d : ℕ) : Prop :=
  PowerSeries.coeff d (specializedGiventalSeries R E r κ hκ D) =
    ∑ β ∈ PrzyjalkowskiQuantumPeriodStatements.degreeFiber κ d,
      (∏ i, Complex.exp (D i) ^ β i) *
        giventalIntegralCoefficient R E r (Finsupp.equivFunOnFinite.symm β)

/-- Convergence after the actual one-variable substitution.
[source] Przyjalkowski2018v2
[locator] Definition 7.7, after equation (7.8).
[relation] derived_analytic_well_definedness
[status] statement; proposition defined without proof.
[scope] The positive-degree hypothesis and the parameter-polydisc condition justify regrouping the absolutely convergent multivariate series by total anticanonical degree.
-/
def specializedGiventalExpansionStatement {ρ s l : ℕ} (R : Fin ρ → Lattice s)
    (E : CoordinatePartition s l) (r : PrzyjalkowskiAnalyticPeriodStatements.PositiveRadii s)
    (κ : Fin ρ → ℕ) (hκ : ∀ i, 0 < κ i) (D : Fin ρ → ℂ) (t : ℂ) : Prop :=
  GiventalRadiusCondition E r →
    (fun i => Complex.exp (D i) * t ^ κ i) ∈ giventalParameterDomain R r →
      HasSum (fun d : ℕ => PowerSeries.coeff d (specializedGiventalSeries R E r κ hκ D) * t ^ d)
        (specializedGiventalIntegral R E r κ D t)

end Toric.PrzyjalkowskiGiventalStatements
