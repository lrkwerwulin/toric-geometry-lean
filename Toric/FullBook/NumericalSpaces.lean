module

public import Toric.FullBook.NumericalEquivalence
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Dual.Defs

/-! # The actual numerical real vector spaces and the prescribed intersection pairing -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open AlgebraicGeometry
open Toric.CartierDivisorStatements
open scoped TensorProduct

namespace Toric.FullBook.NumericalSpaces

variable (X : CompleteCurves.Ambient) (K : NumericalEquivalence.Context X)
local instance : IsIntegral X.scheme := X.integral

/-- [source] CLS2011 [locator] N^1(X) in Definition 6.3.17.
[relation] scalar extension of the ACTUAL Cartier numerical quotient from Z to R.
[status] construction [scope] the R factor is placed first by the canonical tensor symmetry, giving its standard R-module instance. No replacement vector space or supplied rank is used. -/
abbrev DivisorSpace := ℝ ⊗[ℤ] NumericalEquivalence.DivisorGroup X K

/-- [source] CLS2011 [locator] N_1(X) in Definition 6.3.17.
[relation] scalar extension of the ACTUAL proper-cycle numerical quotient from Z to R.
[status] construction [scope] the original finite complete-curve cycles and their actual numerical kernel determine the tensor factor. -/
abbrev CurveSpace := ℝ ⊗[ℤ] NumericalEquivalence.CurveGroup X K

/-- [source] CLS2011 [locator] real numerical divisor classes following Definition 6.3.17.
[relation] send the original Cartier divisor through the actual numerical quotient and its tensor-unit inclusion.
[status] construction [scope] this map is fixed, rather than an abstract vector-space identification. -/
def divisorClass (D : CartierDivisor X.scheme) : DivisorSpace X K :=
  (1 : ℝ) ⊗ₜ[ℤ] QuotientAddGroup.mk' (NumericalEquivalence.divisorSubgroup X K) D

/-- [source] CLS2011 [locator] real numerical cycle classes following Definition 6.3.17.
[relation] send the original finite proper 1-cycle through the actual numerical quotient and tensor-unit inclusion.
[status] construction [scope] no curve is replaced by an arbitrary vector coordinate. -/
def cycleClass (z : NumericalEquivalence.Cycle X) : CurveSpace X K :=
  (1 : ℝ) ⊗ₜ[ℤ] QuotientAddGroup.mk' (NumericalEquivalence.cycleSubgroup X K) z

/-- [source] CLS2011 [locator] the generating curve classes in Definition 6.3.18(b).
[relation] the real numerical class of the single ORIGINAL complete curve with coefficient one.
[status] construction [scope] its generator is the canonical reduced closed curve, not an arbitrary parametrization. -/
def curveClass (C : CompleteCurves.Curve X) : CurveSpace X K :=
  cycleClass X K (Finsupp.single C 1)

/-- [source] CLS2011 [locator] the bilinear intersection pairing after Definition 6.3.17.
[relation] a real bilinear map on the TWO actual numerical tensor spaces whose value on EVERY original divisor/finite-cycle pair is the actual integer intersection cast to R.
[status] structure definition [scope] existence is a separate target; no arbitrary bilinear map without this full representative formula meets the definition. -/
structure Pairing where
  map : DivisorSpace X K →ₗ[ℝ] CurveSpace X K →ₗ[ℝ] ℝ
  on_representatives : ∀ (D : CartierDivisor X.scheme) (z : NumericalEquivalence.Cycle X),
    map (divisorClass X K D) (cycleClass X K z) = (NumericalEquivalence.intersection X K D z : ℝ)

variable (P : Pairing X K)

/-- [source] CLS2011 [locator] well-defined nondegenerate pairing after Definition 6.3.17.
[relation] the specified actual pairing has zero left and right radicals.
[status] definition [scope] tests ALL vectors of each actual numerical tensor space, not just the original integral classes. -/
def Nondegenerate : Prop :=
  (∀ d : DivisorSpace X K, (∀ c : CurveSpace X K, P.map d c = 0) → d = 0) ∧
  (∀ c : CurveSpace X K, (∀ d : DivisorSpace X K, P.map d c = 0) → c = 0)

/-- [source] CLS2011 [locator] intersection on irreducible curve classes after Definition 6.3.17.
[relation] the specified real pairing recovers the ORIGINAL geometric normalization-pullback value on every original curve generator.
[status] proved conditional on the precise pairing realization [scope] does not prove existence of the pairing. -/
theorem on_curve (D : CartierDivisor X.scheme) (C : CompleteCurves.Curve X) :
    P.map (divisorClass X K D) (curveClass X K C) =
      (CurveIntersections.number X C (K.normalization C) D : ℝ) := by
  rw [curveClass, P.on_representatives, NumericalEquivalence.intersection_single]

/-- [source] CLS2011 [locator] the well-defined nondegenerate real pairing after Definition 6.3.17.
[relation] an actual bilinear map with the prescribed values on EVERY original divisor/cycle pair exists and is nondegenerate; all such maps agree on ALL real vectors.
[status] statement; unproved [scope] the representative formula fixes the intended pairing, rather than merely asking for some abstract perfect pairing. -/
def pairingStatement : Prop :=
  (∃ P : Pairing X K, Nondegenerate X K P) ∧
    ∀ P Q : Pairing X K, P.map = Q.map

/-- [source] CLS2011 [locator] the deeper finite-dimensionality fact following Definition 6.3.17.
[relation] BOTH actual numerical real vector spaces are finite-dimensional over R.
[status] statement; unproved [scope] does not assume a supplied dimension, basis, Picard number or replacement finite vector space. -/
def finiteDimensionStatement : Prop :=
  Module.Finite ℝ (DivisorSpace X K) ∧ Module.Finite ℝ (CurveSpace X K)

/-- [source] CLS2011 [locator] N^1(X) and N_1(X) are dual via intersection, following Definition 6.3.17.
[relation] actual linear equivalences to BOTH full algebraic duals have values EXACTLY given by the specified original intersection pairing.
[status] statement; unproved [scope] arbitrary dimension equality or an unrelated vector-space equivalence is not substituted for duality via intersection. -/
def dualityStatement : Prop :=
  (∃ e : DivisorSpace X K ≃ₗ[ℝ] Module.Dual ℝ (CurveSpace X K),
    ∀ d c, e d c = P.map d c) ∧
  (∃ e : CurveSpace X K ≃ₗ[ℝ] Module.Dual ℝ (DivisorSpace X K),
    ∀ c d, e c d = P.map d c)

/-- [source] CLS2011 [locator] the unnumbered pairing, finite-dimensionality and duality assertions after Definition 6.3.17.
[relation] the prescribed intersection descends to the actual finite-dimensional numerical tensor spaces and realizes their duality.
[status] statement; unproved [scope] geometric context existence is retained as a separate original-input target, never an axiom. -/
def fullStatement : Prop := pairingStatement X K ∧ finiteDimensionStatement X K ∧
  ∀ P : Pairing X K, dualityStatement X K P

end Toric.FullBook.NumericalSpaces
