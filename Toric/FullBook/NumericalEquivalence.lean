module

public import Toric.FullBook.CurveIntersections
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Numerical divisor and proper-curve quotients from the actual intersection formula -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory AlgebraicGeometry
open Toric.CartierDivisorStatements

namespace Toric.FullBook.NumericalEquivalence

variable (X : CompleteCurves.Ambient)
local instance : IsIntegral X.scheme := X.integral

/-- [source] CLS2011 [locator] the actual intersection construction of 6.3.6 and its laws 6.3.7, used in 6.3.14-6.3.17.
[relation] select the FIXED native normalization for each actual reduced closed curve, with proofs of the separately stated geometric addition and linear-equivalence laws.
[status] structure definition [scope] contains no arbitrary numerical function or bilinear pairing. Existence is concluded from the original-input geometric statement below. -/
structure Context where
  normalization : ∀ C : CompleteCurves.Curve X, CompleteCurves.Normalization X C
  additivity : ∀ C : CompleteCurves.Curve X,
    CurveIntersections.additivityStatement X C (normalization C)
  linearEquivalence : ∀ C : CompleteCurves.Curve X,
    CurveIntersections.linearEquivalenceStatement X C (normalization C)

/-- [source] CLS2011 [locator] Definitions 6.3.14-6.3.17 use the previously stated 6.3.6-6.3.7 construction.
[relation] the original curve-by-curve geometric statements construct the precise context with actual normalization maps and their laws.
[status] proved conditional on those explicit statements [scope] no degree or pairing is chosen independently of the original cohomological construction. -/
theorem ofStatements (h : ∀ C : CompleteCurves.Curve X, CurveIntersections.fullStatement X C) :
    Context X where
  normalization C := Classical.choice (h C).1
  additivity C := ((h C).2 _).2.1
  linearEquivalence C := ((h C).2 _).2.2.1

/-- [source] CLS2011 [locator] existence implicit in the definitions after Proposition 6.3.7.
[relation] the original ambient variety has actual normalization choices and the prescribed geometric laws for every original curve.
[status] statement; unproved [scope] this is not installed as an axiom or instance. -/
def contextExistenceStatement : Prop := Nonempty (Context X)

variable (K : Context X)

/-- [source] CLS2011 [locator] the pairing used in Definition 6.3.14.
[relation] evaluate the already constructed normalization-pullback cohomological intersection for each ORIGINAL complete curve.
[status] construction [scope] no externally supplied numerical pairing is accepted. -/
def divisorEvaluation : CartierDivisor X.scheme →+ (CompleteCurves.Curve X → ℤ) where
  toFun D C := CurveIntersections.number X C (K.normalization C) D
  map_zero' := by
    funext C
    have h := K.additivity C 0 0
    apply add_left_cancel (a := CurveIntersections.number X C (K.normalization C) 0)
    simpa only [zero_add, add_zero, Pi.zero_apply] using h.symm
  map_add' D E := by
    funext C
    exact K.additivity C D E

/-- [source] CLS2011 [locator] Definition 6.3.14(a).
[relation] the ORIGINAL divisor has zero actual intersection with every irreducible complete reduced closed curve.
[status] definition [scope] quantifies over all such curves, including non-toric ones; ambient completeness is not imposed. -/
def DivisorTrivial (D : CartierDivisor X.scheme) : Prop := ∀ C : CompleteCurves.Curve X,
  divisorEvaluation X K D C = 0

/-- [source] CLS2011 [locator] Definition 6.3.14(b).
[relation] the original difference D-E has zero actual intersection with all complete curves.
[status] definition [scope] numerical equivalence uses the original Cartier group difference. -/
def DivisorEquivalent (D E : CartierDivisor X.scheme) : Prop := DivisorTrivial X K (D - E)

/-- [source] CLS2011 [locator] the numerically trivial subgroup in Definition 6.3.17.
[relation] the kernel of the actual all-curve evaluation homomorphism.
[status] construction [scope] closure uses the specified original geometric addition law, never an assumed arbitrary pairing. -/
abbrev divisorSubgroup : AddSubgroup (CartierDivisor X.scheme) := (divisorEvaluation X K).ker

/-- [source] CLS2011; Mathlib401d [locator] numerical divisor quotient in Definition 6.3.17; additive homomorphism kernels.
[relation] the ACTUAL numerical kernel is normal, so the original quotient carries its additive group.
[status] proved [scope] exposes the kernel's native normality across module boundaries. -/
instance divisorSubgroup_normal : (divisorSubgroup X K).Normal := by
  dsimp [divisorSubgroup]
  infer_instance

/-- [source] CLS2011 [locator] Definitions 6.3.14(a) and 6.3.17.
[relation] membership in the actual numerical kernel is exactly the printed all-curve zero condition.
[status] proved [scope] no additional subgroup generation or closure operation changes the relation. -/
theorem mem_divisorSubgroup (D : CartierDivisor X.scheme) :
    D ∈ divisorSubgroup X K ↔ DivisorTrivial X K D := by
  change (divisorEvaluation X K D = 0) ↔ ∀ C, divisorEvaluation X K D C = 0
  exact ⟨fun h C => congrFun h C, fun h => funext h⟩

/-- [source] CLS2011 [locator] Z_1(X), immediately before Definition 6.3.16.
[relation] the genuine finite free abelian group on actual reduced irreducible COMPLETE closed curves of X.
[status] construction [scope] coefficients may be negative. Curve data have only their canonical closed support and property proofs, so arbitrary parametrizations are not extra generators. -/
abbrev Cycle := CompleteCurves.Curve X →₀ ℤ

/-- [source] CLS2011 [locator] extension of D dot C to CDiv(X) times Z_1(X), after Definition 6.3.16.
[relation] extend the fixed original curve values by the actual finite integer linear-combination map.
[status] construction [scope] the target is functions on the original Cartier group; the values are fixed on every original curve generator. -/
def cycleEvaluation : Cycle X →ₗ[ℤ] (CartierDivisor X.scheme → ℤ) :=
  Finsupp.linearCombination ℤ (fun C D => divisorEvaluation X K D C)

/-- [source] CLS2011 [locator] the pairing after Definition 6.3.16.
[relation] actual finite-cycle intersection obtained by summing its original coefficients times the original normalized-curve intersections.
[status] construction [scope] no arbitrary cycle pairing is an input. -/
def intersection (D : CartierDivisor X.scheme) (z : Cycle X) : ℤ := cycleEvaluation X K z D

/-- [source] CLS2011 [locator] the extension to Z_1(X) following Definition 6.3.16.
[relation] the original single-curve generator has exactly its already constructed geometric intersection value.
[status] proved [scope] verifies the finite-cycle extension on every actual original generator. -/
theorem intersection_single (D : CartierDivisor X.scheme) (C : CompleteCurves.Curve X) :
    intersection X K D (Finsupp.single C 1) =
      CurveIntersections.number X C (K.normalization C) D := by
  simp [intersection, cycleEvaluation, divisorEvaluation]

/-- [source] CLS2011 [locator] the extension to Z_1(X) following Definition 6.3.16.
[relation] the finite-cycle pairing adds in the actual cycle variable.
[status] proved [scope] follows from the constructed integer linear-combination map. -/
theorem intersection_add_cycle (D : CartierDivisor X.scheme) (z w : Cycle X) :
    intersection X K D (z + w) = intersection X K D z + intersection X K D w :=
  congrFun ((cycleEvaluation X K).map_add z w) D

/-- [source] CLS2011 [locator] Definition 6.3.16(a).
[relation] a proper finite 1-cycle has zero actual intersection against EVERY original Cartier divisor.
[status] definition [scope] all original divisors are quantified, not merely invariant ones or a supplied finite test family. -/
def CycleTrivial (z : Cycle X) : Prop := ∀ D : CartierDivisor X.scheme, intersection X K D z = 0

/-- [source] CLS2011 [locator] Definition 6.3.16(b).
[relation] the actual cycle difference is numerically zero against all original Cartier divisors.
[status] definition [scope] same constructed pairing and same finite cycle group. -/
def CycleEquivalent (z w : Cycle X) : Prop := CycleTrivial X K (z - w)

/-- [source] CLS2011 [locator] the numerical cycle quotient in Definition 6.3.17.
[relation] the actual kernel of finite-cycle evaluation on all original Cartier divisors.
[status] construction [scope] the subgroup is not replaced by a closure or a span of an assumed numerical relation. -/
abbrev cycleSubgroup : AddSubgroup (Cycle X) := (cycleEvaluation X K).toAddMonoidHom.ker

/-- [source] CLS2011; Mathlib401d [locator] numerical cycle quotient in Definition 6.3.17; additive homomorphism kernels.
[relation] the ACTUAL all-divisor cycle kernel is normal.
[status] proved [scope] gives the actual proper-cycle quotient its native additive group structure. -/
instance cycleSubgroup_normal : (cycleSubgroup X K).Normal := by
  dsimp [cycleSubgroup]
  infer_instance

/-- [source] CLS2011 [locator] Definitions 6.3.16(a) and 6.3.17.
[relation] the actual cycle kernel has exactly the printed all-divisor vanishing condition.
[status] proved [scope] exact pointwise characterization of the same constructed subgroup. -/
theorem mem_cycleSubgroup (z : Cycle X) : z ∈ cycleSubgroup X K ↔ CycleTrivial X K z := by
  change (cycleEvaluation X K z = 0) ↔ ∀ D, cycleEvaluation X K z D = 0
  exact ⟨fun h D => congrFun h D, fun h => funext h⟩

/-- [source] CLS2011 [locator] CDiv(X)/numerical equivalence in Definition 6.3.17.
[relation] the actual additive quotient by the all-original-curve numerical kernel.
[status] construction [scope] this is not the generally finer principal-divisor quotient. -/
abbrev DivisorGroup := CartierDivisor X.scheme ⧸ divisorSubgroup X K


/-- [source] CLS2011 [locator] Z_1(X)/numerical equivalence in Definition 6.3.17.
[relation] the actual additive quotient of finite proper cycles by the all-divisor numerical kernel.
[status] construction [scope] preserves actual complete-curve generators and their integer coefficients. -/
abbrev CurveGroup := Cycle X ⧸ cycleSubgroup X K


end Toric.FullBook.NumericalEquivalence
