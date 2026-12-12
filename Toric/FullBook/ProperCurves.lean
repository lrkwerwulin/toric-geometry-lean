module

public import Toric.FullBook.Cohomology
public import Toric.FullBook.CoherentSheaves
public import Toric.FullBook.LineBundleSections
public import Toric.FullBook.ProjectiveGeometry
public import Mathlib.AlgebraicGeometry.Noetherian

/-! # Actual proper integral complex curves and their intrinsic Euler number -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Toric.PrzyjalkowskiSheafCohomologyStatements

namespace Toric.FullBook.ProperCurves

/-- [source] CLS2011 [locator] irreducible complete curves in section 6.3; Stacks varieties, section-divisors-curves.
[relation] an actual integral one-dimensional scheme proper over the ORIGINAL complex field.
[status] structure definition [scope] smoothness is deliberately separate so the later normalization of a singular curve has the same original input type. -/
structure Data where
  scheme : Scheme
  base : scheme ⟶ Spec (CommRingCat.of ℂ)
  integral : IsIntegral scheme
  proper : IsProper base
  dimension : topologicalKrullDim scheme = (1 : WithBot ℕ∞)

variable (C : Data)

/-- [source] CLS2011; Mathlib401d [locator] noetherian algebraic curves used in section 6.3; LocallyOfFiniteType.isLocallyNoetherian.
[relation] properness over C supplies local noetherianness of the actual original curve.
[status] proved [scope] this is derived from the geometric inputs, not an extra certificate imposed on the curve. -/
theorem locallyNoetherian : IsLocallyNoetherian C.scheme := by
  let := C.proper
  exact LocallyOfFiniteType.isLocallyNoetherian C.base

/-- [source] CLS2011 [locator] smooth curves in Definitions 6.3.2 and Proposition 6.3.4.
[relation] smoothness of the actual structure morphism to Spec C.
[status] definition [scope] uses geometric smoothness, not a supplied regularity predicate. -/
def IsSmooth : Prop := Smooth C.base

/-- [source] CLS2011; Stacks varieties [locator] closed curve points in Definition 6.3.2; section-divisors-curves.
[relation] codimension-one points of the actual integral curve are exactly its closed points, and each has an actual C-valued point over C.
[status] statement; unproved [scope] relates scheme points to the book's complex-point convention without assigning coefficients to the generic point. -/
def closedPointsStatement : Prop :=
  (∀ x : C.scheme, Order.coheight x = 1 ↔ IsClosed ({x} : Set C.scheme)) ∧
  ∀ x : C.scheme, Order.coheight x = 1 →
    ∃ q : Spec (CommRingCat.of ℂ) ⟶ C.scheme,
      q ≫ C.base = 𝟙 _ ∧ Set.range q = {x}

/-- [source] Stacks varieties; CLS2011 [locator] section-divisors-curves, Euler characteristic; coherent cohomology used in section 6.3.
[relation] the actual C-module cohomology of a coherent sheaf on a proper curve is finite in every degree and zero above degree one.
[status] statement; unproved [scope] the cohomology is the downloaded AxiomMath/Stacks adaptation of actual derived global sections, not an arbitrary supplied vector space. -/
def coherentCohomologyStatement : Prop := ∀ F : C.scheme.Modules,
  CoherentSheaves.IsCoherent C.scheme F →
    (∀ i : ℕ, Module.Finite ℂ (sheafCohomology C.base F i)) ∧
    (∀ i : ℕ, 1 < i → Subsingleton (sheafCohomology C.base F i))

/-- [source] CLS2011; Stacks varieties [locator] invertible sheaves used in 6.3.4; definition-degree-invertible-sheaf.
[relation] a line bundle on the actual proper curve is a coherent module sheaf.
[status] statement; unproved [scope] local noetherianness is already derived from properness over C. -/
def lineBundleCoherentStatement : Prop := ∀ L : C.scheme.Modules,
  SheafFoundations.Invertible C.scheme L → CoherentSheaves.IsCoherent C.scheme L

/-- [source] CLS2011; AxiomMath-Stacks [locator] global sections in 6.3.4; GenusCurve/Basic, structureSheafCohomology.
[relation] actual degree-zero derived global sections identify with the original complex global-section module.
[status] statement; unproved [scope] fixes the two actual functor values, rather than a dimension-only model. -/
def zerothCohomologyStatement (F : C.scheme.Modules) : Prop :=
  Nonempty (sheafCohomology C.base F 0 ≅ LineBundleSections.GlobalSections C.scheme C.base F)

/-- [source] Stacks varieties [locator] section-divisors-curves, Euler characteristic formula preceding definition-degree-invertible-sheaf.
[relation] dim H0 minus dim H1 of the ORIGINAL sheaf, using its actual C-module cohomology.
[status] construction [scope] for coherent sheaves on a proper curve this is Euler characteristic; finiteness and high-degree vanishing are separately stated above. -/
def euler01 (F : C.scheme.Modules) : ℤ :=
  (Module.finrank ℂ (sheafCohomology C.base F 0) : ℤ) -
    (Module.finrank ℂ (sheafCohomology C.base F 1) : ℤ)

/-- [source] CLS2011 [locator] the unnumbered projectivity assertion following Proposition 6.3.5.
[relation] the actual proper smooth integral curve is projective over its original complex base.
[status] statement; unproved [scope] no projectivity is assumed in the curve data. -/
def projectivityStatement : Prop := IsSmooth C → ProjectiveGeometry.IsProjectiveOverAffine ℂ C.base

end Toric.FullBook.ProperCurves
