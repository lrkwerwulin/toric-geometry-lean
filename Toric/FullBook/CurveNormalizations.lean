module

public import Toric.FullBook.IntegralCurves
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! # The actual normalization of a general irreducible algebraic curve -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry

namespace Toric.FullBook.CurveNormalizations

variable (C : IntegralCurves.Data)

/-- [source] Stacks morphisms [locator] equation-generic-points and definition-normalization.
[relation] the two actual morphism properties required by Mathlib's relative normalization of the ORIGINAL generic-point inclusion.
[status] structure definition [scope] contains no proposed normalization scheme, smoothness, finiteness or properness conclusion. -/
structure Admissible where
  quasiCompact : QuasiCompact (IntegralCurves.genericMap C)
  quasiSeparated : QuasiSeparated (IntegralCurves.genericMap C)

/-- [source] Stacks morphisms [locator] the paragraph before definition-normalization, for a single integral component.
[relation] the ORIGINAL generic-point map of the finite-type integral curve meets the native normalization hypotheses.
[status] statement; unproved [scope] these technical witnesses are conclusions, not extra assumptions in the full normalization assertion. -/
def admissibilityStatement : Prop := Nonempty (Admissible C)

/-- [source] CLS2011; Stacks morphisms; Mathlib401d [locator] the normalization before Proposition 6.3.5; definition-normalization; Scheme.Hom.normalization.
[relation] the ACTUAL native relative normalization of C in Spec(kappa(eta_C)).
[status] construction conditional on the explicit native hypotheses [scope] fixed by the original curve and generic-point map; no arbitrary normal scheme is substituted. -/
def space (H : Admissible C) : Scheme := by
  letI := H.quasiCompact
  letI := H.quasiSeparated
  exact (IntegralCurves.genericMap C).normalization

/-- [source] CLS2011; Stacks morphisms [locator] the normalization map preceding Proposition 6.3.5; definition-normalization.
[relation] the ACTUAL native projection from the specified normalization to the ORIGINAL curve.
[status] construction [scope] its domain is precisely space C H, not a separately supplied smooth curve. -/
def projection (H : Admissible C) : space C H ⟶ C.scheme := by
  letI := H.quasiCompact
  letI := H.quasiSeparated
  exact (IntegralCurves.genericMap C).fromNormalization

/-- [source] CLS2011 [locator] the original complex structure on the normalized curve in 6.3.5.
[relation] the complex structure is the ORIGINAL normalization projection followed by the original structure map.
[status] construction [scope] both smoothness and properness below concern this SAME morphism. -/
def base (H : Admissible C) : space C H ⟶ Spec (CommRingCat.of ℂ) := projection C H ≫ C.base

/-- [source] Stacks morphisms [locator] normalization of C in its original generic-point inclusion.
[relation] the actual canonical map from Spec(kappa(eta_C)) into the specified native normalization.
[status] construction [scope] retained independently of any later smoothness or properness theorem. -/
def genericLift (H : Admissible C) : IntegralCurves.genericSource C ⟶ space C H := by
  letI := H.quasiCompact
  letI := H.quasiSeparated
  exact (IntegralCurves.genericMap C).toNormalization

/-- [source] Stacks morphisms; Mathlib401d [locator] definition-normalization; Scheme.Hom.toNormalization_fromNormalization.
[relation] the specified normalization factors the ORIGINAL generic-point morphism.
[status] proved [scope] exact scheme-morphism equality, with no arbitrary comparison map. -/
theorem generic_factor (H : Admissible C) :
    genericLift C H ≫ projection C H = IntegralCurves.genericMap C := by
  let := H.quasiCompact
  let := H.quasiSeparated
  exact (IntegralCurves.genericMap C).toNormalization_fromNormalization

/-- [source] Stacks morphisms; Mathlib401d [locator] the integral projection in definition-normalization; native fromNormalization instance.
[relation] the ACTUAL specified projection is integral.
[status] proved [scope] stronger finite-type curve finiteness is separately stated below. -/
theorem projection_integral (H : Admissible C) : IsIntegralHom (projection C H) := by
  let := H.quasiCompact
  let := H.quasiSeparated
  change IsIntegralHom (IntegralCurves.genericMap C).fromNormalization
  infer_instance

/-- [source] CLS2011; Stacks varieties [locator] Proposition 6.3.5(a),(b); normalization of algebraic curves.
[relation] the ORIGINAL native normalization is integral, normal, smooth and one-dimensional, its projection is finite, and properness follows WHEN the original curve is proper.
[status] proposition structure [scope] all fields concern the already FIXED native space and projection; nonproper original curves are retained. -/
structure Properties (H : Admissible C) : Prop where
  integral : IsIntegral (space C H)
  normal : CoherentSheaves.IsNormalScheme (space C H)
  smooth : Smooth (base C H)
  dimension : topologicalKrullDim (space C H) = (1 : WithBot ℕ∞)
  finite : IsFinite (projection C H)
  proper : IsProper C.base → IsProper (base C H)

/-- [source] CLS2011 [locator] Proposition 6.3.5, including ALL irreducible algebraic curves in (a).
[relation] the original finite-type integral curve admits the native generic-point normalization, which has all specified properties; completeness remains the premise of the completeness conclusion.
[status] statement; unproved [scope] technical admissibility and geometric properties are conclusions; no properness or arbitrary normalization witness is an input. -/
def fullStatement : Prop := ∃ H : Admissible C, Properties C H

/-- [source] CLS2011 [locator] complete normalized curves used in Definition 6.3.6.
[relation] the ACTUAL normalization of the original proper curve is packaged for the intrinsic curve-degree construction.
[status] construction conditional on the explicitly stated normalization properties [scope] the underlying scheme and base are fixed by the native normalization; no replacement proper curve is chosen. -/
def properCurve (P : ProperCurves.Data) (H : Admissible (IntegralCurves.ofProper P))
    (h : Properties (IntegralCurves.ofProper P) H) : ProperCurves.Data where
  scheme := space (IntegralCurves.ofProper P) H
  base := base (IntegralCurves.ofProper P) H
  integral := h.integral
  proper := h.proper P.proper
  dimension := h.dimension

/-- [source] CLS2011 [locator] smooth complete normalized curve in Definition 6.3.6.
[relation] the packaged ACTUAL normalized proper curve is smooth over its ORIGINAL complex structure.
[status] proved conditional on the original normalization properties [scope] does not prove Proposition 6.3.5's existence assertion. -/
theorem properCurve_smooth (P : ProperCurves.Data) (H : Admissible (IntegralCurves.ofProper P))
    (h : Properties (IntegralCurves.ofProper P) H) : ProperCurves.IsSmooth (properCurve P H h) := h.smooth

end Toric.FullBook.CurveNormalizations
