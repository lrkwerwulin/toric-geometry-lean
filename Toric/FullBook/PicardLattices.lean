module

public import Toric.FullBook.SheafPicardReal
public import Toric.FullBook.ToricConeTheorems

/-! # The literal integral sheaf-Picard lattice and actual numerical real comparison -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.CartierDivisorStatements Toric.CartierPicardStatements
open Toric.FanoMirrorStatements Toric.FanSchemeStatements
open scoped TensorProduct

namespace Toric.FullBook.PicardLattices

section General

variable (X : CompleteCurves.Ambient) (K : NumericalEquivalence.Context X)
local instance : IsIntegral X.scheme := X.integral

/-- [source] CLS2011 [locator] the Pic(X) inclusion and lattice assertion immediately before (6.3.2).
[relation] the ORIGINAL one-tensor map on the ACTUAL invertible-sheaf class group is injective, the original integral group is finite free, and its ACTUAL image is discrete and spans the actual real tensor space.
[status] definition [scope] uses canonical moduleTopology and the original image submodule; no coordinate lattice, chosen basis or arbitrary norm is an input. -/
def IsLattice (R : SheafPicardReal.Realization X.scheme) : Prop :=
  letI := SheafPicardReal.topology X.scheme R
  Function.Injective (SheafPicardReal.classMap X.scheme R) ∧
    Module.Free ℤ (SheafPicardReal.Carrier X.scheme R) ∧
    Module.Finite ℤ (SheafPicardReal.Carrier X.scheme R) ∧
    DiscreteTopology (SheafPicardReal.integralImage X.scheme R) ∧
    Submodule.span ℝ (SheafPicardReal.integralImage X.scheme R :
      Set (SheafPicardReal.Space X.scheme R)) = ⊤

/-- [source] CLS2011 [locator] equation (6.3.2) with the ACTUAL invertible-sheaf interpretation of Picard.
[relation] the ACTUAL sheaf-Picard real tensor space maps to the ACTUAL numerical divisor tensor space, fixed on EVERY original Cartier divisor by the ORIGINAL sheaf O(D) and numerical class maps.
[status] structure definition [scope] no arbitrary vector-space equivalence without this full representative formula meets the condition. Existence is concluded in the original-input targets below. -/
structure NumericalComparison (R : SheafPicardReal.Realization X.scheme) where
  equiv : SheafPicardReal.Space X.scheme R ≃ₗ[ℝ] NumericalSpaces.DivisorSpace X K
  on_divisors : ∀ D : CartierDivisor X.scheme,
    equiv (SheafPicardReal.value X.scheme R (cartierToPicard X.scheme D)) =
      NumericalSpaces.divisorClass X K D

/-- [source] CLS2011 [locator] the actual sheaf/Cartier interpretation of equation (6.3.2).
[relation] compose the inverse of the CONSTRUCTED native real Cartier-to-sheaf equivalence with the fixed representative-preserving numerical comparison.
[status] construction conditional on the explicit original comparison laws [scope] constructs the actual sheaf numerical isomorphism, rather than selecting an unrelated equivalence. -/
def ofCartierComparison (R : SheafPicardReal.Realization X.scheme)
    (e : SheafPicardReal.CartierSpace X.scheme ≃ₗ[ℝ] NumericalSpaces.DivisorSpace X K)
    (he : ∀ D : CartierDivisor X.scheme,
      e ((1 : ℝ) ⊗ₜ[ℤ] cartierClassMap X.scheme D) = NumericalSpaces.divisorClass X K D) :
    NumericalComparison X K R where
  equiv := (SheafPicardReal.realCartierEquiv X.scheme R).symm.trans e
  on_divisors D := by
    change e ((SheafPicardReal.realCartierEquiv X.scheme R).symm
      (SheafPicardReal.value X.scheme R (cartierToPicard X.scheme D))) =
        NumericalSpaces.divisorClass X K D
    rw [← SheafPicardReal.realCartierEquiv_on_divisor X.scheme R D,
      LinearEquiv.symm_apply_apply]
    exact he D

/-- [source] CLS2011 [locator] Nef(X) in the actual Pic(X)_R of Theorem 6.3.22(b).
[relation] the inverse image of the ALREADY CONSTRUCTED actual numerical nef cone under the fixed original representative-preserving sheaf-Picard comparison.
[status] construction [scope] all original sheaf classes and numerical cone generators are retained; no arbitrary coordinate cone is substituted. -/
def nefSheafSet (R : SheafPicardReal.Realization X.scheme) (P : NumericalComparison X K R) :
    Set (SheafPicardReal.Space X.scheme R) :=
  P.equiv ⁻¹' (NefMoriCones.nefCone X K : Set (NumericalSpaces.DivisorSpace X K))

end General

section Toric

variable {n : ℕ} (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram ℂ fan))
variable (G : ToricAmbientVarieties.Geometry fan h)
variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G))
variable [IsIntegral (gluedFanScheme ℂ fan h)]
variable [IsIntegral (ToricAmbientVarieties.ambient fan h G).scheme]

/-- [source] CLS2011 [locator] equation (6.3.2), continuing the actual Cartier-Picard comparison of 6.0.20.
[relation] the PREVIOUS fixed toric Cartier-real comparison constructs the actual sheaf-Picard numerical comparison through the original native real sheaf equivalence.
[status] construction conditional on named original realization/comparison proofs [scope] the actual spaces and EVERY original divisor representative are fixed. -/
def fromToricComparison
    (R : SheafPicardReal.Realization (ToricAmbientVarieties.ambient fan h G).scheme)
    (P : ToricConeTheorems.PicardComparison fan h G K) :
    NumericalComparison (ToricAmbientVarieties.ambient fan h G) K R :=
  ofCartierComparison (ToricAmbientVarieties.ambient fan h G) K R P.equiv P.on_divisors

/-- [source] CLS2011 [locator] the integer inclusion, lattice paragraph and equation (6.3.2).
[relation] convex full-dimensional support gives the ACTUAL original sheaf-Picard tensor group, its injective discrete full-span integral lattice and its fixed numerical real equivalence.
[status] statement; unproved [scope] all tensor/group/Cartier comparison laws, integral freeness/finiteness, discreteness and numerical equivalence are conclusions. No arbitrary group, lattice, finite basis or real vector space is an input. -/
def latticeStatement : Prop := ToricPositivity.ConvexFullSupport fan →
  ∃ R : SheafPicardReal.Realization (ToricAmbientVarieties.ambient fan h G).scheme,
    IsLattice (ToricAmbientVarieties.ambient fan h G) R ∧
      Nonempty (NumericalComparison (ToricAmbientVarieties.ambient fan h G) K R)

/-- [source] CLS2011 [locator] Theorem 6.3.22(b) in the actual invertible-sheaf Picard real model.
[relation] for the ORIGINAL projective fan variety, every original Cartier divisor is ample exactly when its ORIGINAL O(D) sheaf class tensor one lies in the actual nef interior in the ACTUAL sheaf-Picard space.
[status] statement; unproved [scope] existence of the actual group, lattice and fixed numerical comparison is concluded; interior uses canonical moduleTopology of the original sheaf tensor space. -/
def ampleInteriorStatement : Prop :=
  ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ fan h) →
  ∃ R : SheafPicardReal.Realization (ToricAmbientVarieties.ambient fan h G).scheme,
    IsLattice (ToricAmbientVarieties.ambient fan h G) R ∧
    ∃ P : NumericalComparison (ToricAmbientVarieties.ambient fan h G) K R,
      letI := SheafPicardReal.topology (ToricAmbientVarieties.ambient fan h G).scheme R
      ∀ D : CartierDivisor (gluedFanScheme ℂ fan h),
        VeryAmple.IsAmpleDivisor (gluedFanScheme ℂ fan h) (gluedStructureMap ℂ fan h) D ↔
          SheafPicardReal.value (ToricAmbientVarieties.ambient fan h G).scheme R
            (cartierToPicard (gluedFanScheme ℂ fan h) D) ∈
              interior (nefSheafSet (ToricAmbientVarieties.ambient fan h G) K R P)

/-- [source] CLS2011 [locator] the paragraph before (6.3.2) and Theorem 6.3.22(b).
[relation] both original integral-Picard lattice and literal sheaf-real interior statements hold, retaining convex-full-support versus projectivity as their separate source hypotheses.
[status] statement; unproved [scope] no stronger shared premise is imposed on the more general lattice assertion. -/
def fullStatement : Prop := latticeStatement fan h G K ∧ ampleInteriorStatement fan h G K

/-- [source] CLS2011 [locator] original-fan form of the paragraph before (6.3.2) and Theorem 6.3.22(b).
[relation] the ORIGINAL fan supplies its ACTUAL geometry, actual geometric numerical context and the actual sheaf-Picard lattice/interior statements.
[status] statement; unproved [scope] all needed original group laws and geometric objects are conclusions, not supplied arbitrary replacements. -/
def originalInputStatement : Prop := ∃ h : HasColimit (chartDiagram ℂ fan),
  ∃ G : ToricAmbientVarieties.Geometry fan h,
    letI : IsIntegral (gluedFanScheme ℂ fan h) := G.integralNormal.1
    letI : IsIntegral (ToricAmbientVarieties.ambient fan h G).scheme :=
      (ToricAmbientVarieties.ambient fan h G).integral
    ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G),
      fullStatement fan h G K

end Toric

end Toric.FullBook.PicardLattices
