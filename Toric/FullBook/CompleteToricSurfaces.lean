module

public import Toric.FullBook.ToricSurfaceCycles
public import Toric.FullBook.ToricNefProjectivity

/-! # Actual projectivity, Picard dimension and Mori generators of complete toric surfaces -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ToricBoundaryStatements
open scoped Classical

namespace Toric.FullBook.CompleteToricSurfaces

/-- [source] CLS2011 [locator] Proposition 6.3.25.
[relation] EVERY ORIGINAL complete rational surface fan has an ACTUALLY projective ORIGINAL structure map.
[status] statement; unproved [scope] no smoothness, supplied polarization or assumed nef interior is inserted into the original surface theorem. -/
def projectivityStatement (fan : FiniteRationalFan 2) (h : HasColimit (chartDiagram ℂ fan)) : Prop :=
  IsComplete fan → ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ fan h)

/-- [source] CLS2011 [locator] Proposition 6.3.25 from the ORIGINAL surface fan.
[relation] the ORIGINAL fan supplies its actual colimit/normal geometry and completeness implies actual projectivity.
[status] statement; unproved [scope] no original ray enumeration, divisor, Picard basis or geometry certificate is an input. -/
def projectivityOriginalInputStatement (fan : FiniteRationalFan 2) : Prop :=
  ∃ h : HasColimit (chartDiagram ℂ fan), ∃ _G : ToricAmbientVarieties.Geometry fan h,
    projectivityStatement fan h

variable (fan : FiniteRationalFan 2) (R : RayEnumeration fan)
variable (h : HasColimit (chartDiagram ℂ fan))

/-- [source] CLS2011 [locator] ORIGINAL clockwise rays and actual curves D_i=V(rho_i) in Example 6.4.7.
[relation] the ORIGINAL exhaustive fan cycle and geometric properties of the FIXED ORIGINAL canonical reduced wall orbit curves.
[status] structure definition [scope] no smoothness, numerical class, dimension, cone generator or intersection coefficient is a field. Existence from original completeness is concluded below. -/
structure Realization where
  cycle : ToricSurfaceCycles.Cycle fan R
  curves : ∀ i : Fin R.count, ToricWallCurves.Properties fan h (cycle.wall i)

variable (G : ToricAmbientVarieties.Geometry fan h)
variable [IsIntegral (gluedFanScheme ℂ fan h)]
variable [IsIntegral (ToricAmbientVarieties.ambient fan h G).scheme]
variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G))
variable (T : Realization fan R h)

/-- [source] CLS2011 [locator] ORIGINAL C_i=V(rho_i) in Example 6.4.7.
[relation] the ACTUAL canonical reduced complete curve at the EXACT ORIGINAL cyclic ray label.
[status] construction [scope] keeps its original closed support and original inclusion; no parametrized or abstract curve replaces it. -/
def curve (i : Fin R.count) : CompleteCurves.Curve (ToricAmbientVarieties.ambient fan h G) :=
  ToricWallCurves.curve fan h (T.cycle.wall i) G (T.curves i)

/-- [source] CLS2011 [locator] ORIGINAL divisor/curve equality D_i=V(rho_i) in Example 6.4.7.
[relation] actual ORIGINAL generic ray-point closure equals the ACTUAL canonical reduced original complete curve support.
[status] statement; unproved [scope] tests equality of actual closed subsets in the original scheme, not equality of formal ray labels. -/
def supportStatement : Prop := ∀ i : Fin R.count,
  rayClosedSet ℂ fan h R (T.cycle.order i) =
    ((curve fan R h G T i).support : Set (ToricAmbientVarieties.ambient fan h G).scheme)

/-- [source] CLS2011 [locator] the ORIGINAL r curve-class generators of the Mori cone in Example 6.4.7.
[relation] the ACTUAL finite set of ORIGINAL complete curve classes in the ORIGINAL numerical tensor space.
[status] construction [scope] duplicate numerical classes are merged only by actual equality; no independent formal ray set is used as a numerical basis. -/
def curveGenerators : Finset (NumericalSpaces.CurveSpace (ToricAmbientVarieties.ambient fan h G) K) :=
  Finset.univ.image (fun i => NumericalSpaces.curveClass (ToricAmbientVarieties.ambient fan h G) K
    (curve fan R h G T i))

/-- [source] CLS2011 [locator] ACTUAL Pic(X)_R has dimension r-2 in Example 6.4.7.
[relation] the ORIGINAL actual invertible-sheaf Picard tensor space, with an EVERY-divisor numerical comparison, is finite-dimensional of ACTUAL rayCount minus TWO and is isomorphic to the stated real coordinate space.
[status] statement; unproved [scope] original group/comparison/lattice existence and dimension are conclusions; no smoothness or arbitrary Picard vector space is assumed. The explicit cycle lower bound prevents a truncated-small-count interpretation. -/
def picardDimensionStatement : Prop :=
  ∃ S : SheafPicardReal.Realization (ToricAmbientVarieties.ambient fan h G).scheme,
    PicardLattices.IsLattice (ToricAmbientVarieties.ambient fan h G) S ∧
    Nonempty (PicardLattices.NumericalComparison (ToricAmbientVarieties.ambient fan h G) K S) ∧
    Module.Finite ℝ (SheafPicardReal.Space (ToricAmbientVarieties.ambient fan h G).scheme S) ∧
    Module.finrank ℝ (SheafPicardReal.Space (ToricAmbientVarieties.ambient fan h G).scheme S) = R.count - 2 ∧
    Nonempty (SheafPicardReal.Space (ToricAmbientVarieties.ambient fan h G).scheme S ≃ₗ[ℝ]
      (Fin (R.count - 2) → ℝ))

/-- [source] CLS2011 [locator] ACTUAL Mori cone and minimum generator bound in Example 6.4.7.
[relation] the ACTUAL ORIGINAL Mori cone is generated by the ORIGINAL complete curve classes, has no lines and full span in the ACTUAL rayCount-minus-two numerical space, and EVERY finite actual generating set has at least rayCount-minus-two elements.
[status] statement; unproved [scope] the finite generators and actual numerical space are independently constructed. Singular original complete surfaces are retained, and an abstract planar or coordinate cone is not substituted. -/
def moriStatement : Prop :=
  NefMoriCones.moriCone (ToricAmbientVarieties.ambient fan h G) K =
    Submodule.span (Nonneg ℝ) (curveGenerators fan R h G K T :
      Set (NumericalSpaces.CurveSpace (ToricAmbientVarieties.ambient fan h G) K)) ∧
  ToricConeTheorems.StronglyConvex
    (NefMoriCones.moriCone (ToricAmbientVarieties.ambient fan h G) K :
      Set (NumericalSpaces.CurveSpace (ToricAmbientVarieties.ambient fan h G) K)) ∧
  Submodule.span ℝ (NefMoriCones.moriCone (ToricAmbientVarieties.ambient fan h G) K :
    Set (NumericalSpaces.CurveSpace (ToricAmbientVarieties.ambient fan h G) K)) = ⊤ ∧
  Module.Finite ℝ (NumericalSpaces.CurveSpace (ToricAmbientVarieties.ambient fan h G) K) ∧
  Module.finrank ℝ (NumericalSpaces.CurveSpace (ToricAmbientVarieties.ambient fan h G) K) = R.count - 2 ∧
  ∀ S : Finset (NumericalSpaces.CurveSpace (ToricAmbientVarieties.ambient fan h G) K),
    NefMoriCones.moriCone (ToricAmbientVarieties.ambient fan h G) K =
      Submodule.span (Nonneg ℝ) (S : Set (NumericalSpaces.CurveSpace (ToricAmbientVarieties.ambient fan h G) K)) →
      R.count - 2 ≤ S.card

/-- [source] CLS2011 [locator] Proposition 6.3.25 and the FIRST, nonsmooth part of Example 6.4.7.
[relation] original completeness yields actual projectivity, automatic surface simpliciality, exact original Q-Cartier ray geometry, original Picard dimension and NONEMPTY original cycle/curve data; EVERY such original cycle satisfies the actual support and Mori assertions.
[status] statement; unproved [scope] no smoothness is required. Nonempty original geometric data are conclusions, preventing vacuity in the universal cycle assertion. -/
def fullStatement : Prop := IsComplete fan →
  ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ fan h) ∧
  ToricDivisors.IsSimplicial fan ∧ Nonempty (ToricRayClasses.Data fan h G R) ∧
  picardDimensionStatement fan R h G K ∧ Nonempty (Realization fan R h) ∧
  ∀ T : Realization fan R h, supportStatement fan R h G T ∧ moriStatement fan R h G K T

/-- [source] CLS2011 [locator] ORIGINAL complete-surface input form of Proposition 6.3.25 and Example 6.4.7 first part.
[relation] ORIGINAL fan/ray enumeration supplies actual original geometry and geometric normalization context satisfying ALL original complete-surface projectivity/dimension/Mori assertions.
[status] statement; unproved [scope] all actual curve, group/comparison, original cycle and numerical existence is concluded under completeness only. -/
def originalInputStatement : Prop := ∃ h : HasColimit (chartDiagram ℂ fan),
  ∃ G : ToricAmbientVarieties.Geometry fan h,
    letI : IsIntegral (gluedFanScheme ℂ fan h) := G.integralNormal.1
    letI : IsIntegral (ToricAmbientVarieties.ambient fan h G).scheme :=
      (ToricAmbientVarieties.ambient fan h G).integral
    ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G),
      fullStatement fan R h G K

end Toric.FullBook.CompleteToricSurfaces
