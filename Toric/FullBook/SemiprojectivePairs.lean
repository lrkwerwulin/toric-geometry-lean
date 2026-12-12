module

public import Toric.FullBook.Semiprojective
public import Toric.FullBook.ToricRelativeAmpleness

/-! # The corrected polyhedron/divisor correspondence in CLS 7.2.10

The source set contains lattice polyhedra, as corrected by the author.
Pairs retain the fixed lattice, actual fan scheme and actual invariant
Cartier divisor. No choice of a ray enumeration is part of equality of pairs.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ToricBoundaryStatements
open Toric.PolytopeSupportStatements Toric.ToricCartierStatements

namespace Toric.FullBook.SemiprojectivePairs

variable (n : ℕ)

/-- [source] CLS2011; author errata [locator] set preceding Theorem 7.2.10; p.332, line -5.
[relation] full-dimensional lattice polyhedra, including unbounded ones.
[status] definition [scope] the author corrects polytope to polyhedron; the raw TeX is preserved separately. -/
abbrev Polyhedra := {P : Set (RealSpace n) //
  Toric.FullBook.Polyhedra.LatticePolyhedron P ∧ Toric.CLS.Chapter02.Polytopes.FullDimensional P}

/-- [source] CLS2011 [locator] torus-invariant Cartier divisors in Theorem 7.2.10.
[relation] the actual divisor is constructed from some integral invariant ray data with compatible local equations.
[status] definition [scope] ray enumeration is only an existential witness, avoiding duplicate pairs from relabeling. -/
def IsInvariant (fan : FiniteRationalFan n) (hX : HasColimit (chartDiagram ℂ fan))
    [IsIntegral (gluedFanScheme ℂ fan hX)] [IsOpenImmersion (fanTorusInclusion ℂ fan hX)]
    (ho : chartOpenImmersionStatement ℂ fan hX) (hc : chartCoverStatement ℂ fan hX)
    (D : CartierDivisorStatements.CartierDivisor (gluedFanScheme ℂ fan hX)) : Prop :=
  ∃ (R : RayEnumeration fan) (a : DivisorCoefficients R) (d : LocalCartierData fan R a)
    (hu : localEquationsUnitOnOverlapStatement ℂ fan hX R a d ho),
      toricCartierDivisor ℂ fan hX R a d ho hc hu = D

/-- [source] CLS2011 [locator] the pairs (X_Sigma,D) preceding Theorem 7.2.10.
[relation] a lattice-framed semiprojective fan scheme with an actual invariant, relatively ample Cartier divisor.
[status] structure definition [scope] auxiliary geometric fields are proofs; the divisor and fan are genuine mathematical data. -/
structure Pair where
  fan : FiniteRationalFan n
  colimit : HasColimit (chartDiagram ℂ fan)
  integral : IsIntegral (gluedFanScheme ℂ fan colimit)
  torusOpen : IsOpenImmersion (fanTorusInclusion ℂ fan colimit)
  chartOpen : chartOpenImmersionStatement ℂ fan colimit
  chartCover : chartCoverStatement ℂ fan colimit
  divisor : letI := integral
    CartierDivisorStatements.CartierDivisor (gluedFanScheme ℂ fan colimit)
  invariant : letI := integral
    letI := torusOpen
    IsInvariant n fan colimit chartOpen chartCover divisor
  semiprojective : Semiprojective.IsSemiprojective fan colimit
  ample : letI := integral
    RelativeAmpleness.IsAmpleDivisor (FanGlobalFunctions.affinization fan colimit)
      (FanGlobalFunctions.affinizationBase fan colimit) divisor

/-- [source] CLS2011 [locator] both maps in Theorem 7.2.10.
[relation] the fan is the actual normal fan of P, and the actual invariant Cartier divisor has ray polyhedron P.
[status] definition [scope] fixes the given ambient lattice and divisor, rather than comparing only abstract isomorphism types. -/
def Associated (P : Polyhedra n) (B : Pair n) : Prop :=
  (B.fan.cones : Set (Cone n)) = Toric.FullBook.Polyhedra.normalFan P.val ∧
  letI := B.integral
  letI := B.torusOpen
  ∃ (R : RayEnumeration B.fan) (a : DivisorCoefficients R) (d : LocalCartierData B.fan R a)
    (hu : localEquationsUnitOnOverlapStatement ℂ B.fan B.colimit R a d B.chartOpen),
      toricCartierDivisor ℂ B.fan B.colimit R a d B.chartOpen B.chartCover hu = B.divisor ∧
        coefficientPolyhedron R a = P.val

/-- [source] CLS2011; author errata [locator] Theorem 7.2.10; p.332 correction.
[relation] each full-dimensional lattice polyhedron corresponds to a unique framed pair and vice versa.
[status] statement; unproved [scope] the relation prescribes the normal fan and the actual divisor's polyhedron; it is not an arbitrary bijection. -/
def correspondenceStatement : Prop :=
  (∀ P : Polyhedra n, ∃! B : Pair n, Associated n P B) ∧
  (∀ B : Pair n, ∃! P : Polyhedra n, Associated n P B)

variable (h : correspondenceStatement n)

/-- [source] CLS2011 [locator] P maps to (X_P,D_P), Theorem 7.2.10.
[relation] select the uniquely prescribed actual pair, conditional on the correspondence theorem.
[status] construction [scope] theorem existence and uniqueness remain unproved. -/
def toPair (P : Polyhedra n) : Pair n := Classical.choose (h.1 P)

/-- [source] CLS2011 [locator] (X_Sigma,D) maps to P_D, Theorem 7.2.10.
[relation] select the uniquely prescribed full-dimensional lattice polyhedron.
[status] construction [scope] conditional on the same explicit correspondence theorem. -/
def toPolyhedron (B : Pair n) : Polyhedra n := Classical.choose (h.2 B)

/-- [source] CLS2011 [locator] the two maps of Theorem 7.2.10 are inverse.
[relation] uniqueness of the prescribed polyhedron proves the first inverse identity.
[status] proved [scope] conditional on correspondenceStatement, not a proof of that theorem. -/
theorem toPolyhedron_toPair (P : Polyhedra n) : toPolyhedron n h (toPair n h P) = P := by
  exact ((Classical.choose_spec (h.2 (toPair n h P))).2 P (Classical.choose_spec (h.1 P)).1).symm

/-- [source] CLS2011 [locator] the two maps of Theorem 7.2.10 are inverse.
[relation] uniqueness of the prescribed pair proves the second inverse identity.
[status] proved [scope] conditional on the explicit correspondence statement. -/
theorem toPair_toPolyhedron (B : Pair n) : toPair n h (toPolyhedron n h B) = B := by
  exact ((Classical.choose_spec (h.1 (toPolyhedron n h B))).2 B (Classical.choose_spec (h.2 B)).1).symm

/-- [source] CLS2011 [locator] the bijection of Theorem 7.2.10.
[relation] the actual equivalence formed by the prescribed maps and their verified inverse laws.
[status] construction [scope] conditional on the separate existence/uniqueness theorem, which remains unproved. -/
def equiv : Polyhedra n ≃ Pair n where
  toFun := toPair n h
  invFun := toPolyhedron n h
  left_inv := toPolyhedron_toPair n h
  right_inv := toPair_toPolyhedron n h

end Toric.FullBook.SemiprojectivePairs
