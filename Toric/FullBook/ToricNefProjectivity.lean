module

public import Toric.FullBook.PicardLattices
public import Toric.FullBook.ToricWallIntersections

/-! # Projectivity from full-dimensional nef cones on the ORIGINAL Picard space -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements

namespace Toric.FullBook.ToricNefProjectivity

variable {n : ℕ} (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram ℂ fan))
variable (G : ToricAmbientVarieties.Geometry fan h)
variable [IsIntegral (gluedFanScheme ℂ fan h)]
variable [IsIntegral (ToricAmbientVarieties.ambient fan h G).scheme]
variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G))

/-- [source] CLS2011 [locator] full dimension in ACTUAL Pic(X)_R in Proposition 6.3.24.
[relation] the ACTUAL original nef set, transported through the fixed EVERY-divisor sheaf/numerical comparison, spans the ENTIRE ORIGINAL invertible-sheaf Picard tensor space.
[status] definition [scope] uses the original actual group and fixed class-preserving map, not a Mori no-lines criterion or an arbitrary finite vector space. -/
def NefFullDimensional
    (R : SheafPicardReal.Realization (ToricAmbientVarieties.ambient fan h G).scheme)
    (P : PicardLattices.NumericalComparison (ToricAmbientVarieties.ambient fan h G) K R) : Prop :=
  Submodule.span ℝ (PicardLattices.nefSheafSet (ToricAmbientVarieties.ambient fan h G) K R P) = ⊤

/-- [source] CLS2011 [locator] the nonzero original invariant-curve claim in the proof of Proposition 6.3.24.
[relation] EVERY ORIGINAL wall has its actual canonical complete reduced orbit curve with NONZERO ACTUAL numerical curve class.
[status] statement; unproved [scope] complete simplicial hypotheses are supplied by the enclosing fullStatement; projectivity is NOT assumed for this pre-projectivity assertion. Wall-curve existence is a conclusion. -/
def wallNonzeroConclusions : Prop := ∀ W : ToricWalls.Wall fan,
  ∃ P : ToricWallCurves.Properties fan h W,
    NumericalSpaces.curveClass (ToricAmbientVarieties.ambient fan h G) K
      (ToricWallCurves.curve fan h W G P) ≠ 0

/-- [source] CLS2011 [locator] the exact geometric biconditional in Proposition 6.3.24.
[relation] the ORIGINAL structure map is ACTUALLY projective if and only if the ACTUAL original nef cone has FULL real span in the ORIGINAL sheaf-Picard tensor space.
[status] statement; unproved [scope] the original fixed sheaf comparison is explicit and constrained on every divisor; geometric projectivity is independently defined. -/
def criterion
    (R : SheafPicardReal.Realization (ToricAmbientVarieties.ambient fan h G).scheme)
    (P : PicardLattices.NumericalComparison (ToricAmbientVarieties.ambient fan h G) K R) : Prop :=
  ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ fan h) ↔
    NefFullDimensional fan h G K R P

/-- [source] CLS2011 [locator] Proposition 6.3.24 and its original wall-nonzero proof statement.
[relation] ORIGINAL completeness AND simpliciality yield actual sheaf-Picard group/lattice/comparison existence, the literal nef-full-dimension/projectivity criterion and nonzero ORIGINAL wall curves.
[status] statement; unproved [scope] all actual group/comparison and wall geometry are conclusions; no projectivity premise is inserted into its own converse or nonzero helper. -/
def fullStatement : Prop := IsComplete fan → ToricDivisors.IsSimplicial fan →
  ∃ R : SheafPicardReal.Realization (ToricAmbientVarieties.ambient fan h G).scheme,
    PicardLattices.IsLattice (ToricAmbientVarieties.ambient fan h G) R ∧
    ∃ P : PicardLattices.NumericalComparison (ToricAmbientVarieties.ambient fan h G) K R,
      criterion fan h G K R P ∧ wallNonzeroConclusions fan h G K

/-- [source] CLS2011 [locator] Proposition 6.3.24 from the ORIGINAL fan input.
[relation] the ORIGINAL fan supplies its actual colimit/normal geometry and native geometric intersection context satisfying the exact complete-simplicial original Picard-nef criterion.
[status] statement; unproved [scope] only the original fan is input; actual Picard space, lattice, original comparison and desired geometric consequences are conclusions. -/
def originalInputStatement : Prop := ∃ h : HasColimit (chartDiagram ℂ fan),
  ∃ G : ToricAmbientVarieties.Geometry fan h,
    letI : IsIntegral (gluedFanScheme ℂ fan h) := G.integralNormal.1
    letI : IsIntegral (ToricAmbientVarieties.ambient fan h G).scheme :=
      (ToricAmbientVarieties.ambient fan h G).integral
    ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G),
      fullStatement fan h G K

end Toric.FullBook.ToricNefProjectivity
