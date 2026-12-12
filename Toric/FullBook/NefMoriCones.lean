module

public import Toric.FullBook.NefDivisors
public import Toric.FullBook.NumericalSpaces
public import Mathlib.Analysis.Convex.Cone.Closure
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # The literal nef, effective-curve and Mori cone constructions -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open AlgebraicGeometry
open Toric.CartierDivisorStatements

namespace Toric.FullBook.NefMoriCones

variable (X : CompleteCurves.Ambient) (K : NumericalEquivalence.Context X)
local instance : IsIntegral X.scheme := X.integral

/-- [source] CLS2011; Mathlib401d [locator] the real vector-space closure in Definition 6.3.18(c); moduleTopology.
[relation] the canonical real module topology on the ACTUAL numerical curve tensor space.
[status] construction [scope] no arbitrary topology is supplied; the preceding finite-dimensionality assertion is separately stated in NumericalSpaces. -/
@[instance_reducible] def curveTopology : TopologicalSpace (NumericalSpaces.CurveSpace X K) :=
  moduleTopology ℝ (NumericalSpaces.CurveSpace X K)

local instance : TopologicalSpace (NumericalSpaces.CurveSpace X K) := curveTopology X K
local instance : ContinuousAdd (NumericalSpaces.CurveSpace X K) :=
  ModuleTopology.continuousAdd ℝ (NumericalSpaces.CurveSpace X K)
local instance : ContinuousSMul ℝ (NumericalSpaces.CurveSpace X K) :=
  ModuleTopology.continuousSMul ℝ (NumericalSpaces.CurveSpace X K)

/-- [source] CLS2011 [locator] Definition 6.3.18(a).
[relation] the cone of finite nonnegative real combinations of classes of ORIGINAL nef Cartier divisors.
[status] construction [scope] literal generated cone; no unmentioned closure is inserted. Mathlib PointedCone means contains zero here, not strong convexity. -/
def nefCone : PointedCone ℝ (NumericalSpaces.DivisorSpace X K) :=
  Submodule.span (Nonneg ℝ)
    {d | ∃ D : CartierDivisor X.scheme, NefDivisors.IsNef X K D ∧
      NumericalSpaces.divisorClass X K D = d}

/-- [source] CLS2011 [locator] NE(X) in Definition 6.3.18(b).
[relation] the cone of finite nonnegative real combinations of classes of ALL original irreducible complete curves.
[status] construction [scope] uses the actual numerical quotient and tensor inclusion; the zero cone is retained when no complete curves exist. -/
def effectiveCurveCone : PointedCone ℝ (NumericalSpaces.CurveSpace X K) :=
  Submodule.span (Nonneg ℝ) (Set.range (NumericalSpaces.curveClass X K))

/-- [source] CLS2011 [locator] the closure of NE(X), Definition 6.3.18(c).
[relation] the actual topological closure of the preceding effective-curve cone in the canonical real module topology.
[status] construction [scope] distinct from the unclosed cone in (b); the automatic TeX loses its overline but explicitly says closure. -/
def moriCone : PointedCone ℝ (NumericalSpaces.CurveSpace X K) :=
  (effectiveCurveCone X K).closure

/-- [source] CLS2011 [locator] curve generators of NE(X) in Definition 6.3.18(b).
[relation] every ORIGINAL complete curve class belongs to the actual generated effective cone.
[status] proved [scope] no finite chosen family of invariant curves replaces all generators. -/
theorem curve_mem_effective (C : CompleteCurves.Curve X) :
    NumericalSpaces.curveClass X K C ∈ effectiveCurveCone X K :=
  Submodule.subset_span (Set.mem_range_self C)

/-- [source] CLS2011 [locator] the inclusion NE(X) into its closure, Definition 6.3.18(c).
[relation] every original curve generator lies in the actual Mori closure.
[status] proved [scope] the closure is taken in the specified canonical module topology. -/
theorem curve_mem_mori (C : CompleteCurves.Curve X) :
    NumericalSpaces.curveClass X K C ∈ moriCone X K :=
  subset_closure (curve_mem_effective X K C)

/-- [source] CLS2011 [locator] closedness of the Mori cone, Lemma 6.3.19(a).
[relation] the ACTUAL Mori cone is closed in the specified real module topology.
[status] proved [scope] only the Mori closedness clause; closedness or duality of the literal generated nef cone is not claimed here. -/
theorem mori_closed : IsClosed (moriCone X K : Set (NumericalSpaces.CurveSpace X K)) :=
  isClosed_closure

/-- [source] CLS2011 [locator] convexity of the nef cone, Lemma 6.3.19(a).
[relation] the literal generated nef cone is convex in the actual numerical divisor space.
[status] proved [scope] no closedness or duality conclusion is inferred from convexity. -/
theorem nef_convex : Convex ℝ (nefCone X K : Set (NumericalSpaces.DivisorSpace X K)) :=
  (nefCone X K).convex

/-- [source] CLS2011 [locator] convexity of the Mori cone, Lemma 6.3.19(a).
[relation] the ACTUAL closure cone is convex in the actual numerical curve space.
[status] proved [scope] the other duality, dimension and strong-convexity clauses remain separate. -/
theorem mori_convex : Convex ℝ (moriCone X K : Set (NumericalSpaces.CurveSpace X K)) :=
  (moriCone X K).convex

end Toric.FullBook.NefMoriCones
