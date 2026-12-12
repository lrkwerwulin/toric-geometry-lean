module

public import Toric.FullBook.ProperCurves
public import Mathlib.AlgebraicGeometry.ResidueField

/-! # General irreducible algebraic curves and their actual generic-point morphism -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Toric.FullBook.IntegralCurves

/-- [source] CLS2011 [locator] ANY irreducible curve in Proposition 6.3.5.
[relation] an actual finite-type integral complex scheme of dimension one.
[status] structure definition [scope] properness and smoothness are not assumed; the normalization assertion must retain the noncomplete case. -/
structure Data where
  scheme : Scheme
  base : scheme ⟶ Spec (CommRingCat.of ℂ)
  integral : IsIntegral scheme
  locallyFiniteType : LocallyOfFiniteType base
  quasiCompact : QuasiCompact base
  dimension : topologicalKrullDim scheme = (1 : WithBot ℕ∞)

/-- [source] CLS2011 [locator] complete curves as a special case of Proposition 6.3.5.
[relation] the original proper integral curve is viewed as the SAME general algebraic curve.
[status] construction [scope] the scheme, complex structure and dimension are unchanged. -/
def ofProper (C : ProperCurves.Data) : Data := by
  letI := C.proper
  exact ⟨C.scheme, C.base, C.integral, inferInstance, inferInstance, C.dimension⟩

variable (C : Data)
local instance : IsIntegral C.scheme := C.integral

/-- [source] CLS2011; Mathlib401d [locator] noetherian curves in 6.3.5; LocallyOfFiniteType.isLocallyNoetherian.
[relation] the ORIGINAL finite-type complex curve is locally noetherian.
[status] proved [scope] properness is not needed. -/
theorem locallyNoetherian : IsLocallyNoetherian C.scheme := by
  let := C.locallyFiniteType
  exact LocallyOfFiniteType.isLocallyNoetherian C.base

/-- [source] CLS2011; Stacks morphisms [locator] normalization discussion before 6.3.5; equation-generic-points preceding definition-normalization.
[relation] the actual spectrum of the residue field at the ORIGINAL generic point.
[status] construction [scope] for an integral curve this is the single generic component used in the Stacks normalization definition. -/
abbrev genericSource : Scheme := Spec (C.scheme.residueField (genericPoint C.scheme))

/-- [source] Stacks morphisms [locator] equation-generic-points preceding definition-normalization.
[relation] the ORIGINAL canonical map Spec(kappa(eta)) to C.
[status] construction [scope] this is the actual input morphism of the relative-normalization construction, not an arbitrary dense map. -/
def genericMap : genericSource C ⟶ C.scheme := C.scheme.fromSpecResidueField (genericPoint C.scheme)

/-- [source] Stacks morphisms [locator] equation-generic-points preceding definition-normalization.
[relation] the actual generic-point morphism has image exactly the ORIGINAL generic point.
[status] proved [scope] equality of actual scheme-point sets. -/
theorem genericMap_range : Set.range (genericMap C) = {genericPoint C.scheme} := by
  simpa only [genericMap] using
    (Scheme.range_fromSpecResidueField (X := C.scheme) (x := genericPoint C.scheme))

/-- [source] Stacks morphisms [locator] the generic-point morphism used in definition-normalization.
[relation] the original generic-point morphism has dense image in the ORIGINAL integral curve.
[status] statement; unproved [scope] no replacement dense parametrization is supplied. -/
def genericDenseStatement : Prop := DenseRange (genericMap C)

/-- [source] CLS2011 [locator] the proper case of the normalization discussion before 6.3.5.
[relation] a proved proper structure map packages the SAME general curve as a proper curve.
[status] construction [scope] preserves the original scheme, base, integrality and dimension. -/
def toProper (h : IsProper C.base) : ProperCurves.Data :=
  ⟨C.scheme, C.base, C.integral, h, C.dimension⟩

end Toric.FullBook.IntegralCurves
