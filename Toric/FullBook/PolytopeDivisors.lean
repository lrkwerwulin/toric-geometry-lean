module

public import Toric.FullBook.ToricDivisors
public import Toric.CLS.Chapter02.NormalFans

/-!
# CLS 4.2.10 and 4.2.14: the divisor and minimum support function of a polytope

The data describe actual primitive facet inequalities and the normal fan.
Neither Cartierness nor nontriviality is part of the data. Nontriviality is
stated for positive dimension: the rank-zero point would have zero divisor.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.PolytopeSupportStatements
open Toric.FanSchemeStatements Toric.ToricBoundaryStatements
open Toric.CLS.Chapter02.Polytopes
open Toric.FullBook.WeilDivisors Toric.FullBook.ToricSupportFunctions

namespace Toric.FullBook.PolytopeDivisors

variable {n : ℕ}

/-- [source] CLS2011 [locator] primitive facet presentation (4.2.6) and normal fan, pp.182--183.
[relation] actual normal fan, all primitive rays and the facet offsets defining the given lattice polytope.
[status] structure definition [scope] no divisor-class or support-function conclusion is supplied. -/
structure Data (P : Set (RealSpace n)) where
  lattice : LatticePolytope P
  full : FullDimensional P
  fan : FiniteRationalFan n
  rays : RayEnumeration fan
  coefficients : DivisorCoefficients rays
  normal_fan : (fan.cones : Set (Cone n)) = CLS.Chapter02.NormalFans.normalFan P
  halfspaces : P = coefficientPolyhedron rays coefficients
  facet : ∀ i : Fin rays.count, ∃ F : Set (RealSpace n),
    FacetNormalData P F (realize (rays.vector i)) (coefficients i : ℝ)

/-- [source] CLS2011 [locator] the primitive facet presentation preceding Proposition 4.2.10.
[relation] every full-dimensional lattice polytope has the specified presentation data.
[status] statement; unproved [scope] existence of the data is not silently assumed for an arbitrary input polytope. -/
def dataExistsStatement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → FullDimensional P → Nonempty (Data P)

/-- [source] CLS2011 [locator] the minimum defining phi_P, Proposition 4.2.14.
[relation] the actual infimum of the pairing on P.
[status] construction [scope] attainment and agreement with a minimum are stated below; the total function also exists for an empty set. -/
def minimumFunction (P : Set (RealSpace n)) (u : RealSpace n) : ℝ :=
  sInf ((fun m : RealSpace n => realPairing m u) '' P)

/-- [source] CLS2011 [locator] the compactness argument in Proposition 4.2.14.
[relation] the constructed infimum is attained and bounds all pairings on the actual polytope.
[status] statement; unproved [scope] nonemptiness comes from full dimensionality. -/
def minimumAttainedStatement {P : Set (RealSpace n)} (_A : Data P) : Prop :=
  ∀ u : RealSpace n, ∃ m ∈ P,
    minimumFunction P u = realPairing m u ∧
    ∀ m' ∈ P, minimumFunction P u ≤ realPairing m' u

/-- [source] CLS2011 [locator] support lattice points and rays in Definition 4.2.11.
[relation] every enumerated primitive ray vector belongs to the actual fan support.
[status] proved construction [scope] derived from the ray enumeration and cone generator, not assumed. -/
theorem ray_mem_support {fan : FiniteRationalFan n} (R : RayEnumeration fan) (i : Fin R.count) :
    realize (R.vector i) ∈ fanSupport fan := by
  refine ⟨ConeFaceStatements.rayOf (R.vector i), ?_, ?_⟩
  · exact ((R.ray_iff _).mpr ⟨i,rfl⟩).1
  · exact realize_mem_coneOf (fun _ : Fin 1 => R.vector i) 0

/-- [source] CLS2011 [locator] D=-sum phi(u_rho)D_rho, Theorem 4.2.12(b).
[relation] actual integer ray coefficients recovered from an integral support function.
[status] construction [scope] integrality supplies the integer, with the required negative sign. -/
def supportCoefficients {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (f : integralFunctions fan) : DivisorCoefficients R :=
  fun i => -Classical.choose (f.property (R.vector i) (ray_mem_support R i))

/-- [source] CLS2011 [locator] Theorem 4.2.12(b).
[relation] the recovered integer coefficient has exactly the prescribed real ray value.
[status] proved construction [scope] independent of an arbitrary rounding convention. -/
theorem supportCoefficients_value {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (f : integralFunctions fan) (i : Fin R.count) :
    -(supportCoefficients R f i : ℝ) = f.val.val ⟨realize (R.vector i),ray_mem_support R i⟩ := by
  dsimp only [supportCoefficients]
  rw [Int.cast_neg,neg_neg]
  exact (Classical.choose_spec (f.property (R.vector i) (ray_mem_support R i))).symm

variable {P : Set (RealSpace n)} (A : Data P)
variable (h : HasColimit (chartDiagram ℂ A.fan))
variable [IsIntegral (gluedFanScheme ℂ A.fan h)]
variable [IsLocallyNoetherian (gluedFanScheme ℂ A.fan h)]
variable (hρ : rayCodimensionStatement ℂ A.fan h A.rays)
local notation "XP" => gluedFanScheme ℂ A.fan h

/-- [source] CLS2011 [locator] D_P, equation (4.2.7).
[relation] the actual Weil divisor from the primitive facet offsets on the actual normal-fan scheme.
[status] construction [scope] Cartierness and nontriviality are separate conclusions. -/
def divisor : Divisor XP := ToricDivisors.invariantDivisorMap ℂ A.fan h A.rays hρ A.coefficients

/-- [source] CLS2011 [locator] Proposition 4.2.10, Cartier clause.
[relation] the actual primitive-facet divisor is locally principal.
[status] statement; unproved [scope] includes the rank-zero case, where this Cartier divisor is zero. -/
def cartierStatement : Prop := WeilDivisors.IsCartier XP (divisor A h hρ)

/-- [source] CLS2011 [locator] Proposition 4.2.10, nontriviality clause.
[relation] the actual divisor has nonzero class in positive dimension.
[status] statement; unproved [scope] positive dimension excludes the rank-zero point; the source does not discuss this edge convention. -/
def nontrivialStatement
    (hLF : ∀ f : (gluedFanScheme ℂ A.fan h).functionFieldˣ,
      LocallyFiniteSupport (Toric.PrincipalDivisorStatements.orderFunction f)) : Prop :=
  0 < n → classMap XP hLF (divisor A h hρ) ≠ 0

/-- [source] CLS2011 [locator] Proposition 4.2.14(a).
[relation] the actual minimum function is an integer-valued support function on the normal fan.
[status] statement; unproved [scope] the function is fixed before the support-function witness is introduced. -/
def minimumSupportStatement : Prop :=
  ∃ f : integralFunctions A.fan,
    ∀ x : fanSupport A.fan, f.val.val x = minimumFunction P x.val

/-- [source] CLS2011 [locator] Proposition 4.2.14(b).
[relation] the divisor recovered from the actual minimum support function equals D_P.
[status] statement; unproved [scope] the comparison uses the explicit coefficient recovery and actual Weil divisors. -/
def minimumDivisorStatement : Prop :=
  ∃ f : integralFunctions A.fan,
    (∀ x : fanSupport A.fan, f.val.val x = minimumFunction P x.val) ∧
    ToricDivisors.invariantDivisorMap ℂ A.fan h A.rays hρ (supportCoefficients A.rays f) =
      divisor A h hρ

end Toric.FullBook.PolytopeDivisors
