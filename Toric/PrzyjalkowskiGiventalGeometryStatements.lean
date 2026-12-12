module
public import Toric.PrzyjalkowskiGiventalStatements
public import Toric.ToricCartierStatements
public import Toric.PrzyjalkowskiPositivityStatements
public import Toric.PrzyjalkowskiLineBundleStatements
public import Toric.PrzyjalkowskiK3PicardStatements
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Geometric divisor input for the Givental construction

Invariant Cartier divisors are assembled from their actual character equations
on the actual fan scheme. Charge rows are computed from their classes in an
actual Cartier-class basis. Nefness and nef-partition conditions use actual
Cartier divisors and actual linear equivalence. The Cartier/Picard comparison,
toric divisor exact sequence, and charge-kernel comparison remain separately
stated theorems, never arbitrary isomorphisms supplied as model fields.
The coordinate model is defined for this geometric data without asserting a
Gromov--Witten mirror theorem. Complex divisor parameters use actual scalar
extensions of Cartier classes. Classes on the intersection itself are mapped
through the constructed inverse of actual line-bundle restriction; its
surjectivity, injectivity, descent and additive laws remain named prerequisites.
The low-dimensional case does not silently identify all Pic(Y) with ambient Picard classes.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace Toric.PrzyjalkowskiGiventalGeometryStatements
open FanoMirrorStatements PolytopeSupportStatements FanSchemeStatements
open ToricBoundaryStatements ToricCartierStatements CartierDivisorStatements
open CartierSheafStatements CartierWeilStatements CartierAmplenessStatements
open PrzyjalkowskiGiventalStatements PrzyjalkowskiPositivityStatements
open PrzyjalkowskiLineBundleStatements PrzyjalkowskiGeometryStatements PrzyjalkowskiTameStatements
variable {n : ℕ} (fan : FiniteRationalFan n)
variable (h : HasColimit (chartDiagram ℂ fan)) (R : RayEnumeration fan)
variable [IsIntegral (gluedFanScheme ℂ fan h)] [IsOpenImmersion (fanTorusInclusion ℂ fan h)]

/-- The coefficient vector of one actual invariant prime divisor.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] definition
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
def rayCoefficient (j : Fin R.count) : DivisorCoefficients R := Pi.single j 1

/-- Local character data and named gluing proofs for every invariant ray divisor.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] definition
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
structure RayCartierRealization where
  openCharts : chartOpenImmersionStatement ℂ fan h
  coverCharts : chartCoverStatement ℂ fan h
  localParts : ∀ j : Fin R.count, LocalCartierData fan R (rayCoefficient fan R j)
  overlapUnits : ∀ j, localEquationsUnitOnOverlapStatement ℂ fan h R
    (rayCoefficient fan R j) (localParts j) openCharts

/-- The actual invariant Cartier divisor assembled from its prescribed character equations.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] definition
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
def invariantRayCartier (P : RayCartierRealization fan h R) (j : Fin R.count) :
    CartierDivisor (gluedFanScheme ℂ fan h) :=
  toricCartierDivisor ℂ fan h R (rayCoefficient fan R j) (P.localParts j)
    P.openCharts P.coverCharts (P.overlapUnits j)

/-- The actual invariant Cartier divisor with an integer coefficient vector.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] definition
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
def invariantCartierSum (P : RayCartierRealization fan h R) (a : DivisorCoefficients R) :
    CartierDivisor (gluedFanScheme ℂ fan h) := ∑ j, a j • invariantRayCartier fan h R P j

/-- The actual integral linear map from invariant coefficients to Cartier classes.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] definition
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
def invariantCartierClassMap (P : RayCartierRealization fan h R) :
    (Fin R.count → ℤ) →ₗ[ℤ] CartierClassGroup (gluedFanScheme ℂ fan h) :=
  ∑ j, (LinearMap.proj j).smulRight
    (cartierClassMap (gluedFanScheme ℂ fan h) (invariantRayCartier fan h R P j))

/-- The exact divisor-sequence condition in the actual Cartier class group.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] definition
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
def ToricDivisorExactness (P : RayCartierRealization fan h R) : Prop :=
  Function.Surjective (invariantCartierClassMap fan h R P) ∧
    ∀ a : DivisorCoefficients R,
      invariantCartierClassMap fan h R P a = 0 ↔
        ∃ m : Lattice n, a = principalCoefficients R m

/-- The charge rows are computed from the actual ray classes in a chosen Cartier-class basis.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] definition
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
def geometricChargeRows {ρ : ℕ} (P : RayCartierRealization fan h R)
    (b : Module.Basis (Fin ρ) ℤ (CartierClassGroup (gluedFanScheme ℂ fan h))) : Fin ρ → Lattice R.count :=
  fun i j => b.repr (cartierClassMap (gluedFanScheme ℂ fan h) (invariantRayCartier fan h R P j)) i

/-- A nef Cartier-class basis with actual nef representatives.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] definition
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
structure NefCartierBasis (ρ : ℕ) where
  basis : Module.Basis (Fin ρ) ℤ (CartierClassGroup (gluedFanScheme ℂ fan h))
  representative : Fin ρ → CartierDivisor (gluedFanScheme ℂ fan h)
  represents : ∀ i, cartierClassMap (gluedFanScheme ℂ fan h) (representative i) = basis i
  nef : ∀ i, IsNefCartier (gluedFanScheme ℂ fan h) (representative i)

/-- The actual invariant Cartier divisor attached to a block of the partition.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] definition
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
def blockCartierDivisor (P : RayCartierRealization fan h R) (E : Finset (Fin R.count)) :
    CartierDivisor (gluedFanScheme ℂ fan h) := ∑ j ∈ E, invariantRayCartier fan h R P j

/-- A geometric nef-partition condition, including actual linear equivalence to the cutting divisors.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] definition
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
def IsGeometricNefPartition {l : ℕ} (P : RayCartierRealization fan h R)
    (Y : Fin l → CartierDivisor (gluedFanScheme ℂ fan h)) (E : CoordinatePartition R.count l) : Prop :=
  (∀ i, IsNefCartier (gluedFanScheme ℂ fan h) (Y i)) ∧
  ∀ i, CartierLinearlyEquivalent (gluedFanScheme ℂ fan h)
    (blockCartierDivisor fan h R P (E.block i.succ)) (Y i)

/-- Actual complexified ambient Cartier classes.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] definition
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
abbrev ComplexCartierClasses := ℂ ⊗[ℤ] CartierClassGroup (gluedFanScheme ℂ fan h)

/-- The coordinates of an actual complexified ambient divisor class.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] definition
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
def complexDivisorCoordinates {ρ : ℕ} (b : Module.Basis (Fin ρ) ℤ (CartierClassGroup (gluedFanScheme ℂ fan h)))
    (D : ComplexCartierClasses fan h) : Fin ρ → ℂ :=
  fun i => (b.baseChange ℂ).repr D i

/-- The actual parameter-torus point associated with that divisor class.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] definition
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
def geometricDivisorParameter {ρ : ℕ} (b : Module.Basis (Fin ρ) ℤ (CartierClassGroup (gluedFanScheme ℂ fan h)))
    (D : ComplexCartierClasses fan h) : Torus ℂ ρ :=
  divisorParameterPoint (complexDivisorCoordinates fan h b D)

/-- The universal Givental scheme with charge rows derived from actual divisor classes.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] definition
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
def geometricUniversalGiventalScheme {ρ l : ℕ} (P : RayCartierRealization fan h R)
    (b : Module.Basis (Fin ρ) ℤ (CartierClassGroup (gluedFanScheme ℂ fan h))) (E : CoordinatePartition R.count l) : Scheme :=
  universalGiventalScheme (geometricChargeRows fan h R P b) E

/-- The specialized scheme with an actual complexified divisor-class parameter.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] definition
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
def geometricGiventalScheme {ρ l : ℕ} (P : RayCartierRealization fan h R)
    (b : Module.Basis (Fin ρ) ℤ (CartierClassGroup (gluedFanScheme ℂ fan h))) (E : CoordinatePartition R.count l)
    (D : ComplexCartierClasses fan h) : Scheme :=
  specializedGiventalScheme (geometricChargeRows fan h R P b) E
    (geometricDivisorParameter fan h b D)

/-- The specialized potential is still the actual residual-block class.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] definition
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
def geometricGiventalPotential {ρ l : ℕ} (P : RayCartierRealization fan h R)
    (b : Module.Basis (Fin ρ) ℤ (CartierClassGroup (gluedFanScheme ℂ fan h))) (E : CoordinatePartition R.count l)
    (D : ComplexCartierClasses fan h) :
    SpecializedGiventalRing (geometricChargeRows fan h R P b) E
      (geometricDivisorParameter fan h b D) :=
  specializedGiventalPotential (geometricChargeRows fan h R P b) E
    (geometricDivisorParameter fan h b D)

/-- Invariant ray divisors have their specified actual geometric cycle coefficients.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] statement; proposition defined, no proof supplied
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
def invariantRayCoefficientStatement [IsLocallyNoetherian (gluedFanScheme ℂ fan h)]
    (P : RayCartierRealization fan h R) (j : Fin R.count) : Prop :=
  ∀ x : (gluedFanScheme ℂ fan h), cartierCoefficient (gluedFanScheme ℂ fan h) (invariantRayCartier fan h R P j) x =
    coefficientCycle ℂ fan h R (rayCoefficient fan R j) x

/-- The divisor exact sequence is an actual theorem about the constructed class map.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] statement; proposition defined, no proof supplied
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
def toricDivisorExactnessStatement (P : RayCartierRealization fan h R)
    (_hc : IsComplete fan) : Prop := ToricDivisorExactness fan h R P

/-- The actual geometric charge rows form the integral basis of all ray relations.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] statement; proposition defined, no proof supplied
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
def geometricChargeBasisStatement {ρ : ℕ} (P : RayCartierRealization fan h R)
    (_hc : IsComplete fan) (_he : ToricDivisorExactness fan h R P)
    (b : Module.Basis (Fin ρ) ℤ (CartierClassGroup (gluedFanScheme ℂ fan h))) : Prop :=
  IsChargeBasis R.vector (geometricChargeRows fan h R P b)

/-- The actual Picard rank and ray count satisfy the complete-toric rank identity.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] statement; proposition defined, no proof supplied
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
def toricRayCountStatement {ρ : ℕ} (P : RayCartierRealization fan h R)
    (_hc : IsComplete fan) (_he : ToricDivisorExactness fan h R P)
    (_b : Module.Basis (Fin ρ) ℤ (CartierClassGroup (gluedFanScheme ℂ fan h))) : Prop := R.count = n + ρ

/-- The charge matrix gives the actual class coordinates of every invariant divisor.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] statement; proposition defined, no proof supplied
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
def invariantDivisorCoordinatesStatement {ρ : ℕ} (P : RayCartierRealization fan h R)
    (b : Module.Basis (Fin ρ) ℤ (CartierClassGroup (gluedFanScheme ℂ fan h))) (a : DivisorCoefficients R) (i : Fin ρ) : Prop :=
  b.repr (cartierClassMap (gluedFanScheme ℂ fan h) (invariantCartierSum fan h R P a)) i =
    ∑ j, a j * geometricChargeRows fan h R P b i j

/-- Nef block equations imply the expected class-coordinate degrees.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] statement; proposition defined, no proof supplied
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
def nefPartitionChargeDegreeStatement {ρ l : ℕ} (P : RayCartierRealization fan h R)
    (b : Module.Basis (Fin ρ) ℤ (CartierClassGroup (gluedFanScheme ℂ fan h))) (Y : Fin l → CartierDivisor (gluedFanScheme ℂ fan h))
    (E : CoordinatePartition R.count l) (_hE : IsGeometricNefPartition fan h R P Y E)
    (i : Fin l) (a : Fin ρ) : Prop :=
  b.repr (cartierClassMap (gluedFanScheme ℂ fan h) (Y i)) a =
    ∑ j ∈ E.block i.succ, geometricChargeRows fan h R P b a j

/-- The actual residual block is the invariant boundary minus the cutting-divisor classes.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] statement; proposition defined, no proof supplied
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
def residualBlockClassStatement {l : ℕ} (P : RayCartierRealization fan h R)
    (Y : Fin l → CartierDivisor (gluedFanScheme ℂ fan h)) (E : CoordinatePartition R.count l)
    (_hE : IsGeometricNefPartition fan h R P Y E) : Prop :=
  cartierClassMap (gluedFanScheme ℂ fan h) (blockCartierDivisor fan h R P (E.block 0)) =
    cartierClassMap (gluedFanScheme ℂ fan h) (∑ j, invariantRayCartier fan h R P j) -
      ∑ i, cartierClassMap (gluedFanScheme ℂ fan h) (Y i)

/-- Zero divisor specializes every exponential parameter to one.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] statement; proposition defined, no proof supplied
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
def zeroGeometricDivisorParameterStatement {ρ : ℕ}
    (b : Module.Basis (Fin ρ) ℤ (CartierClassGroup (gluedFanScheme ℂ fan h))) : Prop :=
  geometricDivisorParameter fan h b 0 = fun _ => 1

/-- Actual complexified divisor classes are recovered from their coordinates.
[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; CLS Theorems 4.1.3 and 4.2.8, toric divisor sequence and Cartier character equations; Stacks Definition 111.49.1.
[relation] actual_geometric_divisor_input_and_derived_charge_matrix
[status] statement; proposition defined, no proof supplied
[scope] Actual fan scheme, Cartier divisors/classes, local character equations, and nefness. Missing geometric comparison theorems are separately stated, not axioms.
-/
def complexDivisorCoordinateRecoveryStatement {ρ : ℕ}
    (b : Module.Basis (Fin ρ) ℤ (CartierClassGroup (gluedFanScheme ℂ fan h))) (D : ComplexCartierClasses fan h) : Prop :=
  D = ∑ i, complexDivisorCoordinates fan h b D i ⊗ₜ[ℤ] b i

/-- The actual quasicoherent ideal of an effective Cartier divisor, characterized by germ divisibility.
[source] Przyjalkowski2018v2; Stacks01WQ; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; Stacks tag 01WQ, Definition 31.14.1 and Lemma 31.14.2, effective Cartier divisors, and Definition 111.49.1; Mathlib Scheme.IdealSheafData.subscheme.
[relation] actual_cartier_cutting_ideal_and_complete_intersection_scheme
[status] definition
[scope] Cutting ideals are tied pointwise to the actual Cartier local equations. Intersections use the actual sum of quasicoherent ideals, preserving scheme structure and multiplicities.
-/
def IsEffectiveCartierIdeal (X : Scheme.{0}) [IsIntegral X]
    (D : CartierDivisor X) (I : X.IdealSheafData) : Prop :=
  IsEffectiveCartier X D ∧ ∀ (U : X.affineOpens) (a : Γ(X, U)),
    a ∈ I.ideal U ↔ ∀ x : U.val,
      ((localEquationAt X D x.val).equation : X.functionField)⁻¹ *
        sectionGermFunction X U a x ∈ regularGermRange X x.val

/-- An effective Cartier divisor determines an actual quasicoherent cutting ideal.
[source] Przyjalkowski2018v2; Stacks01WQ; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; Stacks tag 01WQ, Definition 31.14.1 and Lemma 31.14.2, effective Cartier divisors, and Definition 111.49.1; Mathlib Scheme.IdealSheafData.subscheme.
[relation] actual_cartier_cutting_ideal_and_complete_intersection_scheme
[status] statement; proposition defined, no proof supplied
[scope] Cutting ideals are tied pointwise to the actual Cartier local equations. Intersections use the actual sum of quasicoherent ideals, preserving scheme structure and multiplicities.
-/
def effectiveCartierIdealExistsStatement (X : Scheme.{0}) [IsIntegral X]
    (D : CartierDivisor X) (_hD : IsEffectiveCartier X D) : Prop :=
  ∃ I : X.IdealSheafData, IsEffectiveCartierIdeal X D I

/-- The actual cutting ideal is independent of all local-equation choices.
[source] Przyjalkowski2018v2; Stacks01WQ; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; Stacks tag 01WQ, Definition 31.14.1 and Lemma 31.14.2, effective Cartier divisors, and Definition 111.49.1; Mathlib Scheme.IdealSheafData.subscheme.
[relation] actual_cartier_cutting_ideal_and_complete_intersection_scheme
[status] statement; proposition defined, no proof supplied
[scope] Cutting ideals are tied pointwise to the actual Cartier local equations. Intersections use the actual sum of quasicoherent ideals, preserving scheme structure and multiplicities.
-/
def effectiveCartierIdealUniqueStatement (X : Scheme.{0}) [IsIntegral X]
    (D : CartierDivisor X) (I J : X.IdealSheafData)
    (_hI : IsEffectiveCartierIdeal X D I) (_hJ : IsEffectiveCartierIdeal X D J) : Prop := I = J

/-- A family of actual effective Cartier cutting divisors with their exact ideals.
[source] Przyjalkowski2018v2; Stacks01WQ; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; Stacks tag 01WQ, Definition 31.14.1 and Lemma 31.14.2, effective Cartier divisors, and Definition 111.49.1; Mathlib Scheme.IdealSheafData.subscheme.
[relation] actual_cartier_cutting_ideal_and_complete_intersection_scheme
[status] definition
[scope] Cutting ideals are tied pointwise to the actual Cartier local equations. Intersections use the actual sum of quasicoherent ideals, preserving scheme structure and multiplicities.
-/
structure CartierCuttingData (X : Scheme.{0}) [IsIntegral X] (l : ℕ) where
  divisor : Fin l → CartierDivisor X
  ideal : Fin l → X.IdealSheafData
  identifies : ∀ i, IsEffectiveCartierIdeal X (divisor i) (ideal i)

/-- The actual scheme-theoretic intersection ideal.
[source] Przyjalkowski2018v2; Stacks01WQ; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; Stacks tag 01WQ, Definition 31.14.1 and Lemma 31.14.2, effective Cartier divisors, and Definition 111.49.1; Mathlib Scheme.IdealSheafData.subscheme.
[relation] actual_cartier_cutting_ideal_and_complete_intersection_scheme
[status] definition
[scope] Cutting ideals are tied pointwise to the actual Cartier local equations. Intersections use the actual sum of quasicoherent ideals, preserving scheme structure and multiplicities.
-/
def cartierIntersectionIdeal {X : Scheme.{0}} [IsIntegral X] {l : ℕ}
    (C : CartierCuttingData X l) : X.IdealSheafData := ⨆ i, C.ideal i

/-- The actual complete-intersection candidate cut out by the Cartier ideals.
[source] Przyjalkowski2018v2; Stacks01WQ; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; Stacks tag 01WQ, Definition 31.14.1 and Lemma 31.14.2, effective Cartier divisors, and Definition 111.49.1; Mathlib Scheme.IdealSheafData.subscheme.
[relation] actual_cartier_cutting_ideal_and_complete_intersection_scheme
[status] definition
[scope] Cutting ideals are tied pointwise to the actual Cartier local equations. Intersections use the actual sum of quasicoherent ideals, preserving scheme structure and multiplicities.
-/
def cartierIntersectionScheme {X : Scheme.{0}} [IsIntegral X] {l : ℕ}
    (C : CartierCuttingData X l) : Scheme.{0} := (cartierIntersectionIdeal C).subscheme

/-- The actual closed-subscheme inclusion of the Cartier intersection.
[source] Przyjalkowski2018v2; Stacks01WQ; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; Stacks tag 01WQ, Definition 31.14.1 and Lemma 31.14.2, effective Cartier divisors, and Definition 111.49.1; Mathlib Scheme.IdealSheafData.subscheme.
[relation] actual_cartier_cutting_ideal_and_complete_intersection_scheme
[status] definition
[scope] Cutting ideals are tied pointwise to the actual Cartier local equations. Intersections use the actual sum of quasicoherent ideals, preserving scheme structure and multiplicities.
-/
def cartierIntersectionInclusion {X : Scheme.{0}} [IsIntegral X] {l : ℕ}
    (C : CartierCuttingData X l) : cartierIntersectionScheme C ⟶ X :=
  (cartierIntersectionIdeal C).subschemeι

/-- The actual complex structure map on the cutting scheme.
[source] Przyjalkowski2018v2; Stacks01WQ; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; Stacks tag 01WQ, Definition 31.14.1 and Lemma 31.14.2, effective Cartier divisors, and Definition 111.49.1; Mathlib Scheme.IdealSheafData.subscheme.
[relation] actual_cartier_cutting_ideal_and_complete_intersection_scheme
[status] definition
[scope] Cutting ideals are tied pointwise to the actual Cartier local equations. Intersections use the actual sum of quasicoherent ideals, preserving scheme structure and multiplicities.
-/
def cartierIntersectionStructureMap {X : Scheme.{0}} [IsIntegral X] {l : ℕ}
    (sX : X ⟶ Spec (CommRingCat.of ℂ)) (C : CartierCuttingData X l) :
    cartierIntersectionScheme C ⟶ Spec (CommRingCat.of ℂ) :=
  cartierIntersectionInclusion C ≫ sX

/-- Smooth Fano complete-intersection input is a property of the actual intersection scheme.
[source] Przyjalkowski2018v2; Stacks01WQ; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; Stacks tag 01WQ, Definition 31.14.1 and Lemma 31.14.2, effective Cartier divisors, and Definition 111.49.1; Mathlib Scheme.IdealSheafData.subscheme.
[relation] actual_cartier_cutting_ideal_and_complete_intersection_scheme
[status] definition
[scope] Cutting ideals are tied pointwise to the actual Cartier local equations. Intersections use the actual sum of quasicoherent ideals, preserving scheme structure and multiplicities.
-/
def IsSmoothFanoCartierIntersection {X : Scheme.{0}} [IsIntegral X] {l : ℕ}
    (sX : X ⟶ Spec (CommRingCat.of ℂ)) (C : CartierCuttingData X l) (dimX : ℕ) : Prop :=
  l ≤ dimX ∧ (∀ i, CartierAffineBasisAmple X (C.divisor i)) ∧
    IsIntegral (cartierIntersectionScheme C) ∧
    SmoothOfRelativeDimension (dimX-l) (cartierIntersectionStructureMap sX C) ∧
    ∃ (hi : IsIntegral (cartierIntersectionScheme C))
      (hs : SmoothOfRelativeDimension (dimX-l) (cartierIntersectionStructureMap sX C)),
      @IsSmoothProjectiveFano (cartierIntersectionScheme C) hi
        (cartierIntersectionStructureMap sX C) (dimX-l) hs

/-- The complete geometric input ties an actual nef-partition to the actual cutting scheme.
[source] Przyjalkowski2018v2; Stacks01WQ; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; Stacks tag 01WQ, Definition 31.14.1 and Lemma 31.14.2, effective Cartier divisors, and Definition 111.49.1; Mathlib Scheme.IdealSheafData.subscheme.
[relation] actual_cartier_cutting_ideal_and_complete_intersection_scheme
[status] definition
[scope] Cutting ideals are tied pointwise to the actual Cartier local equations. Intersections use the actual sum of quasicoherent ideals, preserving scheme structure and multiplicities.
-/
def IsGeometricGiventalInput {ρ l : ℕ} (P : RayCartierRealization fan h R)
    (b : NefCartierBasis fan h ρ)
    (C : CartierCuttingData (gluedFanScheme ℂ fan h) l)
    (E : CoordinatePartition R.count l) : Prop :=
  IsComplete fan ∧ ToricDivisorExactness fan h R P ∧
    IsGeometricNefPartition fan h R P C.divisor E ∧
    IsSmoothFanoCartierIntersection (gluedStructureMap ℂ fan h) C n ∧
    R.count = n + ρ

/-- The intersection inclusion is a closed immersion of actual schemes.
[source] Przyjalkowski2018v2; Stacks01WQ; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; Stacks tag 01WQ, Definition 31.14.1 and Lemma 31.14.2, effective Cartier divisors, and Definition 111.49.1; Mathlib Scheme.IdealSheafData.subscheme.
[relation] actual_cartier_cutting_ideal_and_complete_intersection_scheme
[status] statement; proposition defined, no proof supplied
[scope] Cutting ideals are tied pointwise to the actual Cartier local equations. Intersections use the actual sum of quasicoherent ideals, preserving scheme structure and multiplicities.
-/
def cartierIntersectionClosedImmersionStatement {X : Scheme.{0}} [IsIntegral X] {l : ℕ}
    (C : CartierCuttingData X l) : Prop := IsClosedImmersion (cartierIntersectionInclusion C)

/-- Changing cutting-ideal witnesses leaves the actual intersection ideal unchanged.
[source] Przyjalkowski2018v2; Stacks01WQ; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; Stacks tag 01WQ, Definition 31.14.1 and Lemma 31.14.2, effective Cartier divisors, and Definition 111.49.1; Mathlib Scheme.IdealSheafData.subscheme.
[relation] actual_cartier_cutting_ideal_and_complete_intersection_scheme
[status] statement; proposition defined, no proof supplied
[scope] Cutting ideals are tied pointwise to the actual Cartier local equations. Intersections use the actual sum of quasicoherent ideals, preserving scheme structure and multiplicities.
-/
def cartierCuttingIdealIndependenceStatement {X : Scheme.{0}} [IsIntegral X] {l : ℕ}
    (C D : CartierCuttingData X l) (_h : C.divisor = D.divisor) : Prop :=
  cartierIntersectionIdeal C = cartierIntersectionIdeal D

/-- An actual divisor on the complete intersection obtained by restricting an ambient Cartier line bundle.
[source] Przyjalkowski2018v2; Stacks01WQ; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; Stacks tag 01WQ, Definition 31.14.1 and Lemma 31.14.2, effective Cartier divisors, and Definition 111.49.1; Mathlib Scheme.IdealSheafData.subscheme.
[relation] actual_cartier_cutting_ideal_and_complete_intersection_scheme
[status] definition
[scope] Cutting ideals are tied pointwise to the actual Cartier local equations. Intersections use the actual sum of quasicoherent ideals, preserving scheme structure and multiplicities.
-/
def restrictedAmbientDivisorLineBundle {l : ℕ}
    (C : CartierCuttingData (gluedFanScheme ℂ fan h) l)
    (D : CartierDivisor (gluedFanScheme ℂ fan h)) :
    (cartierIntersectionScheme C).Modules :=
  lineBundlePullbackSheaf (cartierIntersectionInclusion C)
    (cartierLineBundle (gluedFanScheme ℂ fan h) D)

/-- The restricted divisor sheaf is actually a line bundle on the complete intersection.
[source] Przyjalkowski2018v2; Stacks01WQ; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; Stacks tag 01WQ, Definition 31.14.1 and Lemma 31.14.2, effective Cartier divisors, and Definition 111.49.1; Mathlib Scheme.IdealSheafData.subscheme.
[relation] actual_cartier_cutting_ideal_and_complete_intersection_scheme
[status] statement; proposition defined, no proof supplied
[scope] Cutting ideals are tied pointwise to the actual Cartier local equations. Intersections use the actual sum of quasicoherent ideals, preserving scheme structure and multiplicities.
-/
def restrictedAmbientDivisorRankOneStatement {l : ℕ}
    (C : CartierCuttingData (gluedFanScheme ℂ fan h) l)
    (D : CartierDivisor (gluedFanScheme ℂ fan h)) : Prop :=
  IsLocallyRankOne (cartierIntersectionScheme C) (restrictedAmbientDivisorLineBundle fan h C D)

/-- An actual geometric Givental model of the cutting scheme and an ambient complex divisor class.
[source] Przyjalkowski2018v2; Stacks01WQ; Stacks02AR; Mathlib401d
[locator] Section 7.1 before Definition 7.4; Stacks tag 01WQ, Definition 31.14.1 and Lemma 31.14.2, effective Cartier divisors, and Definition 111.49.1; Mathlib Scheme.IdealSheafData.subscheme.
[relation] actual_cartier_cutting_ideal_and_complete_intersection_scheme
[status] definition
[scope] Cutting ideals are tied pointwise to the actual Cartier local equations. Intersections use the actual sum of quasicoherent ideals, preserving scheme structure and multiplicities.
-/
def giventalModelOfCartierIntersection {ρ l : ℕ} (P : RayCartierRealization fan h R)
    (b : NefCartierBasis fan h ρ)
    (C : CartierCuttingData (gluedFanScheme ℂ fan h) l)
    (E : CoordinatePartition R.count l) (_hG : IsGeometricGiventalInput fan h R P b C E)
    (D : ComplexCartierClasses fan h) : Scheme :=
  geometricGiventalScheme fan h R P b.basis E D

/-- Integral local character equations yield actual simultaneous ray Cartier realizations.
[source] Przyjalkowski2018v2; CLS2011; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Section 7.1 and Definition 7.4; CLS Theorems 4.1.3 and 4.2.8; actual Cartier/Picard quotient comparison.
[relation] geometric_givental_well_definedness
[status] statement; proposition defined, no proof supplied
[scope] Every comparison refers to the constructed fan scheme, Cartier sheaves/classes and quotient-ring model. No unspecified isomorphism is used as a substitute for these maps.
-/
def rayCartierRealizationExistsStatement
    (_hC : ∀ j : Fin R.count, HasIntegralLocalEquations fan R (rayCoefficient fan R j)) : Prop :=
  Nonempty (RayCartierRealization fan h R)

/-- The actual invariant ray divisor is independent of local character/gluing choices.
[source] Przyjalkowski2018v2; CLS2011; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Section 7.1 and Definition 7.4; CLS Theorems 4.1.3 and 4.2.8; actual Cartier/Picard quotient comparison.
[relation] geometric_givental_well_definedness
[status] statement; proposition defined, no proof supplied
[scope] Every comparison refers to the constructed fan scheme, Cartier sheaves/classes and quotient-ring model. No unspecified isomorphism is used as a substitute for these maps.
-/
def invariantRayChoiceIndependenceStatement (P Q : RayCartierRealization fan h R)
    (j : Fin R.count) : Prop := invariantRayCartier fan h R P j = invariantRayCartier fan h R Q j

/-- The charge matrix is independent of the realization of the same actual ray divisors.
[source] Przyjalkowski2018v2; CLS2011; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Section 7.1 and Definition 7.4; CLS Theorems 4.1.3 and 4.2.8; actual Cartier/Picard quotient comparison.
[relation] geometric_givental_well_definedness
[status] statement; proposition defined, no proof supplied
[scope] Every comparison refers to the constructed fan scheme, Cartier sheaves/classes and quotient-ring model. No unspecified isomorphism is used as a substitute for these maps.
-/
def geometricChargeChoiceIndependenceStatement {ρ : ℕ}
    (P Q : RayCartierRealization fan h R)
    (b : Module.Basis (Fin ρ) ℤ (CartierClassGroup (gluedFanScheme ℂ fan h))) : Prop :=
  geometricChargeRows fan h R P b = geometricChargeRows fan h R Q b

/-- The universal quotient scheme is independent of the local character realization.
[source] Przyjalkowski2018v2; CLS2011; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Section 7.1 and Definition 7.4; CLS Theorems 4.1.3 and 4.2.8; actual Cartier/Picard quotient comparison.
[relation] geometric_givental_well_definedness
[status] statement; proposition defined, no proof supplied
[scope] Every comparison refers to the constructed fan scheme, Cartier sheaves/classes and quotient-ring model. No unspecified isomorphism is used as a substitute for these maps.
-/
def geometricUniversalSchemeChoiceIndependenceStatement {ρ l : ℕ}
    (P Q : RayCartierRealization fan h R)
    (b : Module.Basis (Fin ρ) ℤ (CartierClassGroup (gluedFanScheme ℂ fan h)))
    (E : CoordinatePartition R.count l) : Prop :=
  geometricUniversalGiventalScheme fan h R P b E = geometricUniversalGiventalScheme fan h R Q b E

/-- The actual Picard classes associated with the chosen nef basis.
[source] Przyjalkowski2018v2; CLS2011; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Section 7.1 and Definition 7.4; CLS Theorems 4.1.3 and 4.2.8; actual Cartier/Picard quotient comparison.
[relation] geometric_givental_well_definedness
[status] definition
[scope] Every comparison refers to the constructed fan scheme, Cartier sheaves/classes and quotient-ring model. No unspecified isomorphism is used as a substitute for these maps.
-/
def nefBasisPicardClasses {ρ : ℕ} (b : NefCartierBasis fan h ρ) :
    Fin ρ → LineBundleClasses (gluedFanScheme ℂ fan h) :=
  fun i => lineBundleClass (gluedFanScheme ℂ fan h)
    (cartierLineBundle (gluedFanScheme ℂ fan h) (b.representative i))

/-- The actual Cartier/Picard map sends the basis vectors to their actual nef line bundles.
[source] Przyjalkowski2018v2; CLS2011; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Section 7.1 and Definition 7.4; CLS Theorems 4.1.3 and 4.2.8; actual Cartier/Picard quotient comparison.
[relation] geometric_givental_well_definedness
[status] statement; proposition defined, no proof supplied
[scope] Every comparison refers to the constructed fan scheme, Cartier sheaves/classes and quotient-ring model. No unspecified isomorphism is used as a substitute for these maps.
-/
def nefBasisPicardComparisonStatement {ρ : ℕ} (b : NefCartierBasis fan h ρ)
    (hd : cartierPicardDescentStatement (gluedFanScheme ℂ fan h)) (i : Fin ρ) : Prop :=
  cartierClassToLineBundleClass (gluedFanScheme ℂ fan h) hd (b.basis i) =
    nefBasisPicardClasses fan h b i

/-- Every line bundle on the actual intersection is the restriction of an ambient Cartier line bundle.
[source] Przyjalkowski2018v2; CLS2011; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Section 7.1 and Definition 7.4; CLS Theorems 4.1.3 and 4.2.8; actual Cartier/Picard quotient comparison.
[relation] geometric_givental_well_definedness
[status] definition
[scope] Every comparison refers to the constructed fan scheme, Cartier sheaves/classes and quotient-ring model. No unspecified isomorphism is used as a substitute for these maps.
-/
def AmbientPicardRestrictionSurjective {l : ℕ}
    (C : CartierCuttingData (gluedFanScheme ℂ fan h) l) : Prop :=
  ∀ L : LineBundle (cartierIntersectionScheme C),
    ∃ D : CartierDivisor (gluedFanScheme ℂ fan h),
      Nonempty (restrictedAmbientDivisorLineBundle fan h C D ≅ L.sheaf)

/-- Equality after restricting actual ambient line bundles implies equality of their Cartier classes.
[source] Przyjalkowski2018v2; CLS2011; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Section 7.1 and Definition 7.4; CLS Theorems 4.1.3 and 4.2.8; actual Cartier/Picard quotient comparison.
[relation] geometric_givental_well_definedness
[status] definition
[scope] Every comparison refers to the constructed fan scheme, Cartier sheaves/classes and quotient-ring model. No unspecified isomorphism is used as a substitute for these maps.
-/
def AmbientPicardRestrictionInjective {l : ℕ}
    (C : CartierCuttingData (gluedFanScheme ℂ fan h) l) : Prop :=
  ∀ D E : CartierDivisor (gluedFanScheme ℂ fan h),
    Nonempty (restrictedAmbientDivisorLineBundle fan h C D ≅
      restrictedAmbientDivisorLineBundle fan h C E) →
    cartierClassMap (gluedFanScheme ℂ fan h) D = cartierClassMap (gluedFanScheme ℂ fan h) E

/-- An actual lift of a specified line bundle on the cutting scheme.
[source] Przyjalkowski2018v2; CLS2011; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Section 7.1 and Definition 7.4; CLS Theorems 4.1.3 and 4.2.8; actual Cartier/Picard quotient comparison.
[relation] geometric_givental_well_definedness
[status] definition
[scope] Every comparison refers to the constructed fan scheme, Cartier sheaves/classes and quotient-ring model. No unspecified isomorphism is used as a substitute for these maps.
-/
def ambientCartierLift {l : ℕ}
    (C : CartierCuttingData (gluedFanScheme ℂ fan h) l)
    (hs : AmbientPicardRestrictionSurjective fan h C)
    (L : LineBundle (cartierIntersectionScheme C)) : CartierDivisor (gluedFanScheme ℂ fan h) :=
  Classical.choose (hs L)

/-- The chosen ambient lift restricts to precisely the specified actual line bundle.
[source] Przyjalkowski2018v2; CLS2011; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Section 7.1 and Definition 7.4; CLS Theorems 4.1.3 and 4.2.8; actual Cartier/Picard quotient comparison.
[relation] geometric_givental_well_definedness
[status] statement; proposition defined, no proof supplied
[scope] Every comparison refers to the constructed fan scheme, Cartier sheaves/classes and quotient-ring model. No unspecified isomorphism is used as a substitute for these maps.
-/
def ambientCartierLiftComparisonStatement {l : ℕ}
    (C : CartierCuttingData (gluedFanScheme ℂ fan h) l)
    (hs : AmbientPicardRestrictionSurjective fan h C)
    (L : LineBundle (cartierIntersectionScheme C)) : Prop :=
  Nonempty (restrictedAmbientDivisorLineBundle fan h C (ambientCartierLift fan h C hs L) ≅ L.sheaf)

/-- The complexified class of an actual line bundle on the cutting scheme, through its geometric ambient lift.
[source] Przyjalkowski2018v2; CLS2011; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Section 7.1 and Definition 7.4; CLS Theorems 4.1.3 and 4.2.8; actual Cartier/Picard quotient comparison.
[relation] geometric_givental_well_definedness
[status] definition
[scope] Every comparison refers to the constructed fan scheme, Cartier sheaves/classes and quotient-ring model. No unspecified isomorphism is used as a substitute for these maps.
-/
def complexClassOfIntersectionLineBundle {l : ℕ}
    (C : CartierCuttingData (gluedFanScheme ℂ fan h) l)
    (hs : AmbientPicardRestrictionSurjective fan h C)
    (L : LineBundle (cartierIntersectionScheme C)) : ComplexCartierClasses fan h :=
  (1 : ℂ) ⊗ₜ[ℤ] cartierClassMap (gluedFanScheme ℂ fan h) (ambientCartierLift fan h C hs L)

/-- The class parameter is independent of the ambient lift under the exact restriction-injectivity theorem.
[source] Przyjalkowski2018v2; CLS2011; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Section 7.1 and Definition 7.4; CLS Theorems 4.1.3 and 4.2.8; actual Cartier/Picard quotient comparison.
[relation] geometric_givental_well_definedness
[status] statement; proposition defined, no proof supplied
[scope] Every comparison refers to the constructed fan scheme, Cartier sheaves/classes and quotient-ring model. No unspecified isomorphism is used as a substitute for these maps.
-/
def ambientLiftClassChoiceIndependenceStatement {l : ℕ}
    (C : CartierCuttingData (gluedFanScheme ℂ fan h) l)
    (hs hs' : AmbientPicardRestrictionSurjective fan h C)
    (_hi : AmbientPicardRestrictionInjective fan h C)
    (L : LineBundle (cartierIntersectionScheme C)) : Prop :=
  complexClassOfIntersectionLineBundle fan h C hs L =
    complexClassOfIntersectionLineBundle fan h C hs' L

/-- The precise Lefschetz restriction theorem needed to pass from ambient classes to all hypersurface divisor classes.
[source] SGA2; Przyjalkowski2018v2; Stacks01CR; Mathlib401d
[locator] SGA 2, Expose XII, Corollary 3.6, retypeset 2005 edition p.121 (PDF page129); smooth projective characteristic-zero ample-hypersurface specialization, using Kodaira vanishing. Przyjalkowski Section 7.1.
[relation] stated_geometric_Picard_restriction_dependency_in_a_precise_special_case
[status] statement; proposition defined, no proof supplied
[scope] A single ample hypersurface in a smooth projective ambient variety, with intersection dimension at least three. No claim for arbitrary low-dimensional or singular-ambient intersections.
-/
def hypersurfacePicardRestrictionStatement
    (C : CartierCuttingData (gluedFanScheme ℂ fan h) 1)
    (_hs : SmoothOfRelativeDimension n (gluedStructureMap ℂ fan h))
    (_hp : IsProjectiveOverComplex (gluedStructureMap ℂ fan h))
    (_hY : IsSmoothFanoCartierIntersection (gluedStructureMap ℂ fan h) C n)
    (_hdim : 3 ≤ n-1) : Prop :=
  AmbientPicardRestrictionSurjective fan h C ∧ AmbientPicardRestrictionInjective fan h C

/-- The actual ambient Cartier class associated with a Cartier divisor on the intersection.
[source] Przyjalkowski2018v2; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Definition 7.4, D in complexified Pic(Y); quotient descent of actual Cartier sheaves and actual pullback.
[relation] actual_Picard_restriction_inverse_and_scalar_extension
[status] definition
[scope] The ambient lift is chosen from actual sheaf pullback isomorphisms. Descent, additivity and restriction injectivity are separate named well-definedness targets; no arbitrary Picard isomorphism is assumed.
-/
def ambientClassOfIntersectionDivisor {l : ℕ} (C : CartierCuttingData (gluedFanScheme ℂ fan h) l)
    [IsIntegral (cartierIntersectionScheme C)]
    (hs : AmbientPicardRestrictionSurjective fan h C)
    (D : CartierDivisor (cartierIntersectionScheme C)) : CartierClassGroup (gluedFanScheme ℂ fan h) :=
  cartierClassMap (gluedFanScheme ℂ fan h)
    (ambientCartierLift fan h C hs (cartierLineBundle (cartierIntersectionScheme C) D))

/-- The precise respectfulness condition for descending the actual ambient-lift operation.
[source] Przyjalkowski2018v2; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Definition 7.4, D in complexified Pic(Y); quotient descent of actual Cartier sheaves and actual pullback.
[relation] actual_Picard_restriction_inverse_and_scalar_extension
[status] statement; proposition defined, no proof supplied
[scope] The ambient lift is chosen from actual sheaf pullback isomorphisms. Descent, additivity and restriction injectivity are separate named well-definedness targets; no arbitrary Picard isomorphism is assumed.
-/
def ambientClassLiftDescentStatement {l : ℕ} (C : CartierCuttingData (gluedFanScheme ℂ fan h) l)
    [IsIntegral (cartierIntersectionScheme C)]
    (hs : AmbientPicardRestrictionSurjective fan h C) : Prop :=
  ∀ D E : CartierDivisor (cartierIntersectionScheme C),
    cartierClassMap (cartierIntersectionScheme C) D = cartierClassMap (cartierIntersectionScheme C) E →
    ambientClassOfIntersectionDivisor fan h C hs D = ambientClassOfIntersectionDivisor fan h C hs E

/-- The actual pullback-injectivity comparison supplies the required descent theorem.
[source] Przyjalkowski2018v2; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Definition 7.4, D in complexified Pic(Y); quotient descent of actual Cartier sheaves and actual pullback.
[relation] actual_Picard_restriction_inverse_and_scalar_extension
[status] statement; proposition defined, no proof supplied
[scope] The ambient lift is chosen from actual sheaf pullback isomorphisms. Descent, additivity and restriction injectivity are separate named well-definedness targets; no arbitrary Picard isomorphism is assumed.
-/
def ambientClassLiftDescentFromRestrictionStatement {l : ℕ} (C : CartierCuttingData (gluedFanScheme ℂ fan h) l)
    [IsIntegral (cartierIntersectionScheme C)]
    (hs : AmbientPicardRestrictionSurjective fan h C)
    (_hi : AmbientPicardRestrictionInjective fan h C) : Prop :=
  ambientClassLiftDescentStatement fan h C hs

/-- The actual inverse restriction map on Cartier class sets.
[source] Przyjalkowski2018v2; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Definition 7.4, D in complexified Pic(Y); quotient descent of actual Cartier sheaves and actual pullback.
[relation] actual_Picard_restriction_inverse_and_scalar_extension
[status] definition
[scope] The ambient lift is chosen from actual sheaf pullback isomorphisms. Descent, additivity and restriction injectivity are separate named well-definedness targets; no arbitrary Picard isomorphism is assumed.
-/
def ambientClassLift {l : ℕ} (C : CartierCuttingData (gluedFanScheme ℂ fan h) l)
    [IsIntegral (cartierIntersectionScheme C)]
    (hs : AmbientPicardRestrictionSurjective fan h C)
    (hq : ambientClassLiftDescentStatement fan h C hs) :
    CartierClassGroup (cartierIntersectionScheme C) → CartierClassGroup (gluedFanScheme ℂ fan h) :=
  Quotient.lift (ambientClassOfIntersectionDivisor fan h C hs)
    (fun D E hDE => hq D E (Quotient.sound hDE))

/-- The exact additive laws needed for scalar extension of the actual class lift.
[source] Przyjalkowski2018v2; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Definition 7.4, D in complexified Pic(Y); quotient descent of actual Cartier sheaves and actual pullback.
[relation] actual_Picard_restriction_inverse_and_scalar_extension
[status] statement; proposition defined, no proof supplied
[scope] The ambient lift is chosen from actual sheaf pullback isomorphisms. Descent, additivity and restriction injectivity are separate named well-definedness targets; no arbitrary Picard isomorphism is assumed.
-/
def ambientClassLiftAdditiveStatement {l : ℕ} (C : CartierCuttingData (gluedFanScheme ℂ fan h) l)
    [IsIntegral (cartierIntersectionScheme C)]
    (hs : AmbientPicardRestrictionSurjective fan h C)
    (hq : ambientClassLiftDescentStatement fan h C hs) : Prop :=
  ambientClassLift fan h C hs hq 0 = 0 ∧
    ∀ a b, ambientClassLift fan h C hs hq (a+b) =
      ambientClassLift fan h C hs hq a + ambientClassLift fan h C hs hq b

/-- Actual restriction injectivity gives additivity of the constructed class lift.
[source] Przyjalkowski2018v2; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Definition 7.4, D in complexified Pic(Y); quotient descent of actual Cartier sheaves and actual pullback.
[relation] actual_Picard_restriction_inverse_and_scalar_extension
[status] statement; proposition defined, no proof supplied
[scope] The ambient lift is chosen from actual sheaf pullback isomorphisms. Descent, additivity and restriction injectivity are separate named well-definedness targets; no arbitrary Picard isomorphism is assumed.
-/
def ambientClassLiftAdditiveFromRestrictionStatement {l : ℕ} (C : CartierCuttingData (gluedFanScheme ℂ fan h) l)
    [IsIntegral (cartierIntersectionScheme C)]
    (hs : AmbientPicardRestrictionSurjective fan h C)
    (hq : ambientClassLiftDescentStatement fan h C hs)
    (_hi : AmbientPicardRestrictionInjective fan h C) : Prop :=
  ambientClassLiftAdditiveStatement fan h C hs hq

/-- The actual integral linear map used for complexification.
[source] Przyjalkowski2018v2; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Definition 7.4, D in complexified Pic(Y); quotient descent of actual Cartier sheaves and actual pullback.
[relation] actual_Picard_restriction_inverse_and_scalar_extension
[status] definition
[scope] The ambient lift is chosen from actual sheaf pullback isomorphisms. Descent, additivity and restriction injectivity are separate named well-definedness targets; no arbitrary Picard isomorphism is assumed.
-/
def ambientClassLiftLinearMap {l : ℕ} (C : CartierCuttingData (gluedFanScheme ℂ fan h) l)
    [IsIntegral (cartierIntersectionScheme C)]
    (hs : AmbientPicardRestrictionSurjective fan h C)
    (hq : ambientClassLiftDescentStatement fan h C hs)
    (ha : ambientClassLiftAdditiveStatement fan h C hs hq) :
    CartierClassGroup (cartierIntersectionScheme C) →ₗ[ℤ] CartierClassGroup (gluedFanScheme ℂ fan h) :=
  ({ toFun := ambientClassLift fan h C hs hq
     map_zero' := ha.1
     map_add' := ha.2 } :
      CartierClassGroup (cartierIntersectionScheme C) →+ CartierClassGroup (gluedFanScheme ℂ fan h)).toIntLinearMap

/-- Actual complexified Cartier classes of the intersection.
[source] Przyjalkowski2018v2; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Definition 7.4, D in complexified Pic(Y); quotient descent of actual Cartier sheaves and actual pullback.
[relation] actual_Picard_restriction_inverse_and_scalar_extension
[status] definition
[scope] The ambient lift is chosen from actual sheaf pullback isomorphisms. Descent, additivity and restriction injectivity are separate named well-definedness targets; no arbitrary Picard isomorphism is assumed.
-/
abbrev ComplexIntersectionCartierClasses {l : ℕ} (C : CartierCuttingData (gluedFanScheme ℂ fan h) l)
    [IsIntegral (cartierIntersectionScheme C)] :=
  ℂ ⊗[ℤ] CartierClassGroup (cartierIntersectionScheme C)

/-- Scalar extension of the actual class lift, with no free coordinate change.
[source] Przyjalkowski2018v2; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Definition 7.4, D in complexified Pic(Y); quotient descent of actual Cartier sheaves and actual pullback.
[relation] actual_Picard_restriction_inverse_and_scalar_extension
[status] definition
[scope] The ambient lift is chosen from actual sheaf pullback isomorphisms. Descent, additivity and restriction injectivity are separate named well-definedness targets; no arbitrary Picard isomorphism is assumed.
-/
def complexAmbientClassLift {l : ℕ} (C : CartierCuttingData (gluedFanScheme ℂ fan h) l)
    [IsIntegral (cartierIntersectionScheme C)]
    (hs : AmbientPicardRestrictionSurjective fan h C)
    (hq : ambientClassLiftDescentStatement fan h C hs)
    (ha : ambientClassLiftAdditiveStatement fan h C hs hq) :
    ComplexIntersectionCartierClasses fan h C →ₗ[ℤ] ComplexCartierClasses fan h :=
  LinearMap.lTensor ℂ (ambientClassLiftLinearMap fan h C hs hq ha)

/-- The model associated with an actual complexified divisor class on the intersection itself.
[source] Przyjalkowski2018v2; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Definition 7.4, D in complexified Pic(Y); quotient descent of actual Cartier sheaves and actual pullback.
[relation] actual_Picard_restriction_inverse_and_scalar_extension
[status] definition
[scope] The ambient lift is chosen from actual sheaf pullback isomorphisms. Descent, additivity and restriction injectivity are separate named well-definedness targets; no arbitrary Picard isomorphism is assumed.
-/
def giventalModelForIntersectionDivisor {ρ l : ℕ} (P : RayCartierRealization fan h R)
    (b : NefCartierBasis fan h ρ) (C : CartierCuttingData (gluedFanScheme ℂ fan h) l)
    [IsIntegral (cartierIntersectionScheme C)] (E : CoordinatePartition R.count l)
    (_hG : IsGeometricGiventalInput fan h R P b C E)
    (hs : AmbientPicardRestrictionSurjective fan h C)
    (hq : ambientClassLiftDescentStatement fan h C hs)
    (ha : ambientClassLiftAdditiveStatement fan h C hs hq)
    (D : ComplexIntersectionCartierClasses fan h C) : Scheme :=
  geometricGiventalScheme fan h R P b.basis E (complexAmbientClassLift fan h C hs hq ha D)

/-- The complexified class lift is independent of the actual geometric lifts chosen.
[source] Przyjalkowski2018v2; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Definition 7.4, D in complexified Pic(Y); quotient descent of actual Cartier sheaves and actual pullback.
[relation] actual_Picard_restriction_inverse_and_scalar_extension
[status] statement; proposition defined, no proof supplied
[scope] The ambient lift is chosen from actual sheaf pullback isomorphisms. Descent, additivity and restriction injectivity are separate named well-definedness targets; no arbitrary Picard isomorphism is assumed.
-/
def complexAmbientLiftChoiceIndependenceStatement {l : ℕ} (C : CartierCuttingData (gluedFanScheme ℂ fan h) l)
    [IsIntegral (cartierIntersectionScheme C)]
    (hs hs' : AmbientPicardRestrictionSurjective fan h C)
    (hq : ambientClassLiftDescentStatement fan h C hs)
    (hq' : ambientClassLiftDescentStatement fan h C hs')
    (ha : ambientClassLiftAdditiveStatement fan h C hs hq)
    (ha' : ambientClassLiftAdditiveStatement fan h C hs' hq')
    (_hi : AmbientPicardRestrictionInjective fan h C) : Prop :=
  complexAmbientClassLift fan h C hs hq ha = complexAmbientClassLift fan h C hs' hq' ha' 

end Toric.PrzyjalkowskiGiventalGeometryStatements
