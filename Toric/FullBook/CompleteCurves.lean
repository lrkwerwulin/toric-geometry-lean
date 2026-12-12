module

public import Toric.FullBook.CurveNormalizations
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # Normal ambient varieties and actual reduced complete curve subvarieties -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Toric.FullBook.CompleteCurves

/-- [source] CLS2011 [locator] Definition 3.0.10 and the ambient normal variety in Definition 6.3.6.
[relation] an actual separated finite-type integral complex scheme with normal local rings.
[status] structure definition [scope] irreducibility is explicit in the book's normal-variety definition; completeness of the ambient variety is not required. -/
structure Ambient where
  scheme : Scheme
  base : scheme ⟶ Spec (CommRingCat.of ℂ)
  integral : IsIntegral scheme
  normal : CoherentSheaves.IsNormalScheme scheme
  locallyFiniteType : LocallyOfFiniteType base
  quasiCompact : QuasiCompact base
  separated : IsSeparated base

variable (X : Ambient)

/-- [source] CLS2011; Mathlib401d [locator] algebraic normal varieties in section 6.3; LocallyOfFiniteType.isLocallyNoetherian.
[relation] the original ambient complex variety is locally noetherian.
[status] proved [scope] follows from its actual finite-type structure map, not an added noetherian certificate. -/
theorem locallyNoetherian : IsLocallyNoetherian X.scheme := by
  let := X.locallyFiniteType
  exact LocallyOfFiniteType.isLocallyNoetherian X.base

/-- [source] CLS2011; Stacks schemes [locator] C subset X in Definition 6.3.6; reduced induced closed subschemes.
[relation] the actual irreducible complete curve with its reduced induced scheme structure on an original closed subset of X.
[status] structure definition [scope] uses the canonical vanishing-ideal subscheme; the ambient variety need not be proper. No arbitrary parametrization or curve label is used. -/
structure Curve where
  support : Closeds X.scheme
  integral : IsIntegral (Scheme.IdealSheafData.vanishingIdeal support).subscheme
  proper : IsProper ((Scheme.IdealSheafData.vanishingIdeal support).subschemeι ≫ X.base)
  dimension : topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal support).subscheme =
    (1 : WithBot ℕ∞)

variable (C : Curve X)

/-- [source] CLS2011; Stacks schemes [locator] the original curve in Definition 6.3.6; reduced induced closed subscheme.
[relation] the canonical original curve scheme, defined by the vanishing ideal of its actual support.
[status] construction [scope] nilpotent thickenings and separately chosen abstract curve models are not substituted. -/
abbrev scheme : Scheme := (Scheme.IdealSheafData.vanishingIdeal C.support).subscheme

/-- [source] CLS2011 [locator] the inclusion C subset X in Definition 6.3.6.
[relation] the canonical closed inclusion of the original reduced curve into the original ambient scheme.
[status] construction [scope] its source is precisely the specified vanishing-ideal subscheme. -/
def inclusion : scheme X C ⟶ X.scheme :=
  (Scheme.IdealSheafData.vanishingIdeal C.support).subschemeι

/-- [source] CLS2011; Mathlib401d [locator] C subset X in Definition 6.3.6; native subscheme closed immersion.
[relation] the actual original curve inclusion is a closed immersion.
[status] proved [scope] no extra embedding witness is assumed. -/
theorem inclusion_closed : IsClosedImmersion (inclusion X C) := by
  dsimp [inclusion]
  infer_instance

/-- [source] CLS2011; Mathlib401d [locator] the original support of C in Definition 6.3.6; range_subschemeι.
[relation] the image of the actual curve inclusion equals its original closed support.
[status] proved [scope] exact equality of scheme-point sets, retaining the canonical reduced structure separately. -/
theorem inclusion_range : Set.range (inclusion X C) = (C.support : Set X.scheme) := by
  simp [inclusion]

/-- [source] CLS2011 [locator] irreducible complete curves used in Definition 6.3.6.
[relation] the SAME canonical closed curve is packaged as a proper integral complex curve.
[status] construction [scope] its complex structure is the original inclusion followed by X.base. -/
def properCurve : ProperCurves.Data :=
  ⟨scheme X C, inclusion X C ≫ X.base, C.integral, C.proper, C.dimension⟩

/-- [source] CLS2011; Stacks morphisms [locator] the normalization used in Definition 6.3.6; definition-normalization.
[relation] technical admissibility and geometric properties of the FIXED native generic-point normalization of the original curve.
[status] structure definition [scope] contains no arbitrary normal curve, map, degree or pairing; its existence is a separate conclusion. -/
structure Normalization where
  admissible : CurveNormalizations.Admissible (IntegralCurves.ofProper (properCurve X C))
  properties : CurveNormalizations.Properties
    (IntegralCurves.ofProper (properCurve X C)) admissible

/-- [source] CLS2011 [locator] Proposition 6.3.5 as needed for Definition 6.3.6.
[relation] the original complete curve has the native normalization data required by the actual degree construction.
[status] proved conditional on the separately stated 6.3.5 target [scope] does not prove that target or assume an unrelated replacement normalization. -/
theorem normalization_exists
    (h : CurveNormalizations.fullStatement (IntegralCurves.ofProper (properCurve X C))) :
    Nonempty (Normalization X C) := by
  obtain ⟨H, hp⟩ := h
  exact ⟨⟨H, hp⟩⟩

/-- [source] CLS2011 [locator] smooth complete normalized curve in Definition 6.3.6.
[relation] the actual native normalization is packaged as the proper curve on which intrinsic degree is evaluated.
[status] construction conditional on the specified normalization properties [scope] its underlying scheme and base remain the original native normalization and composite projection. -/
def normalizedCurve (N : Normalization X C) : ProperCurves.Data :=
  CurveNormalizations.properCurve (properCurve X C) N.admissible N.properties

/-- [source] CLS2011 [locator] the normalized curve in Definition 6.3.6, using 6.3.5(a).
[relation] the SAME normalized proper curve is smooth over its original complex base.
[status] proved conditional on the precise native normalization properties [scope] no additional smooth curve is supplied. -/
theorem normalizedCurve_smooth (N : Normalization X C) :
    ProperCurves.IsSmooth (normalizedCurve X C N) := N.properties.smooth

end Toric.FullBook.CompleteCurves
