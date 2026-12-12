module

public import Toric.FullBook.RelativeSupportFunctions
public import Toric.FullBook.ToricRelativeAmpleness

/-! # CLS 7.2.11--7.2.12 for general target fans -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.ConeMorphismStatements Toric.FanSchemeStatements
open Toric.PolytopeSupportStatements Toric.ToricBoundaryStatements Toric.ToricCartierStatements

namespace Toric.FullBook.GeneralToricProjectivity

variable {n m : ℕ} (source : FiniteRationalFan n) (target : FiniteRationalFan m)
variable (f : Lattice n →+ Lattice m) (P : FanMorphisms.Choice source target f)
variable (hY : HasColimit (chartDiagram ℂ target))
variable (hP : FanMorphisms.ChartsCompatible source target f P hY)
variable (hX : HasColimit (chartDiagram ℂ source))
variable [IsIntegral (gluedFanScheme ℂ source hX)]
variable [IsOpenImmersion (fanTorusInclusion ℂ source hX)]
variable (ho : chartOpenImmersionStatement ℂ source hX) (hc : chartCoverStatement ℂ source hX)

/-- [source] CLS2011 [locator] the invariant Cartier divisor in Theorem 7.2.12(b).
[relation] actual integral invariant Cartier data whose same support function is relatively strictly convex.
[status] definition [scope] the overlap-unit condition makes the actual Cartier divisor construction available. -/
def HasRelativelyStrictInvariantCartier : Prop :=
  ∃ (R : RayEnumeration source) (a : DivisorCoefficients R) (d : LocalCartierData source R a),
    localEquationsUnitOnOverlapStatement ℂ source hX R a d ho ∧
      RelativeSupportFunctions.IsRelativelyStrict source target f d

/-- [source] CLS2011 [locator] Theorem 7.2.12, both equivalent clauses.
[relation] projectivity of the actual toric morphism equals properness plus existence of a relatively strictly convex invariant Cartier divisor.
[status] statement; unproved [scope] arbitrary finite rational target fan, not only an affine target. -/
def projectivityCriterionStatement : Prop :=
  RelativeProjective.IsProjective (FanMorphisms.morphism source target f P hY hP hX)
      (gluedStructureMap ℂ target hY) ↔
    IsProper (FanMorphisms.morphism source target f P hY hP hX) ∧
      HasRelativelyStrictInvariantCartier source target f hX ho

variable (R : RayEnumeration source) (a : DivisorCoefficients R)
variable (d : LocalCartierData source R a)
variable (hu : localEquationsUnitOnOverlapStatement ℂ source hX R a d ho)

/-- [source] CLS2011 [locator] Theorem 7.2.11(a),(b).
[relation] relative ampleness of the specified actual divisor is equivalent to strict convexity over each target cone, with the corrected n-1 very-ampleness bound.
[status] statement; unproved [scope] n is the source toric lattice rank; the properness premise and actual lattice-induced map are retained. -/
def amplenessCriterionStatement : Prop :=
  IsProper (FanMorphisms.morphism source target f P hY hP hX) →
  let g := FanMorphisms.morphism source target f P hY hP hX
  let b := gluedStructureMap ℂ target hY
  let D := toricCartierDivisor ℂ source hX R a d ho hc hu
  (RelativeAmpleness.IsAmpleDivisor g b D ↔
    RelativeSupportFunctions.IsRelativelyStrict source target f d) ∧
  (2 ≤ n → RelativeAmpleness.IsAmpleDivisor g b D →
    ∀ k : ℕ, n - 1 ≤ k → RelativeAmpleness.IsVeryAmpleDivisor g b (k • D))

/-- [source] CLS2011 [locator] affine-local test in the proof of Theorem 7.2.11.
[relation] ampleness of the same Cartier sheaf is tested on actual inverse-image opens of all target cone charts.
[status] statement; unproved [scope] uses pullbacks of the actual global line bundle, not independently chosen local sheaves. -/
def affineLocalAmplenessStatement (hoY : chartOpenImmersionStatement ℂ target hY) : Prop :=
  IsProper (FanMorphisms.morphism source target f P hY hP hX) →
  let g := FanMorphisms.morphism source target f P hY hP hX
  let b := gluedStructureMap ℂ target hY
  let F := CartierSheafStatements.cartierSheaf (gluedFanScheme ℂ source hX)
    (toricCartierDivisor ℂ source hX R a d ho hc hu)
  (RelativeAmpleness.IsAmple g b F ↔ ∀ τ : ConeIndex target,
    let U := ToricCartierStatements.chartOpen ℂ target hY hoY τ
    RelativeAmpleness.IsAmple (g ∣_ U) (U.ι ≫ b)
      ((Scheme.Modules.pullback (g ⁻¹ᵁ U).ι).obj F))

/-- [source] CLS2011 [locator] Theorem 7.2.12 with the scheme construction included.
[relation] compatible lattice data admit the fan colimits and Cartier geometry needed for the full projectivity criterion.
[status] statement; unproved [scope] geometric inputs are conclusions of this existence form. -/
def fullExistenceStatement (hf : FanMorphisms.Compatible source target f) : Prop :=
  ∃ (hX : HasColimit (chartDiagram ℂ source)) (hY : HasColimit (chartDiagram ℂ target))
    (hp : FanMorphisms.ChartsCompatible source target f (FanMorphisms.ofCompatible source target f hf) hY),
    ∃ hi : IsIntegral (gluedFanScheme ℂ source hX),
      letI := hi
      ∃ ht : IsOpenImmersion (fanTorusInclusion ℂ source hX),
        letI := ht
        ∃ (ho : chartOpenImmersionStatement ℂ source hX)
          (_hc : chartCoverStatement ℂ source hX),
          projectivityCriterionStatement source target f (FanMorphisms.ofCompatible source target f hf) hY hp hX ho

end Toric.FullBook.GeneralToricProjectivity
