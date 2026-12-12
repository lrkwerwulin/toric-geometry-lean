module

public import Toric.FullBook.FanAffineMorphisms
public import Toric.FullBook.RelativeAmpleness
public import Toric.FullBook.ToricRelativeConvexity

/-! # CLS 7.2.4 and 7.2.6 for the actual lattice-induced affine morphism -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.PolytopeSupportStatements Toric.FanSchemeStatements
open Toric.ToricCartierStatements
open Toric.ToricBoundaryStatements

namespace Toric.FullBook.ToricRelativeAmpleness

variable {n m : ℕ} (fan : FiniteRationalFan n) (C : Cone m)
variable (hC : RationalPolyhedral C) (f : Lattice n →+ Lattice m)
variable (hf : FanAffineMorphisms.Compatible fan C f)
variable (hX : HasColimit (chartDiagram ℂ fan))
variable [IsIntegral (gluedFanScheme ℂ fan hX)]
variable [IsOpenImmersion (fanTorusInclusion ℂ fan hX)]
variable (ho : chartOpenImmersionStatement ℂ fan hX) (hc : chartCoverStatement ℂ fan hX)

/-- [source] CLS2011 [locator] Theorem 7.2.4(c).
[relation] integral ray coefficients and actual Cartier gluing data with a strictly convex support function.
[status] definition [scope] the overlap-unit condition makes the canonical invariant Cartier divisor an actual object of the existing construction. -/
def HasStrictInvariantCartier : Prop :=
  ∃ (R : RayEnumeration fan) (a : DivisorCoefficients R) (d : LocalCartierData fan R a),
    localEquationsUnitOnOverlapStatement ℂ fan hX R a d ho ∧
      ToricPositivity.StrictlyConvexSupport d

/-- [source] CLS2011 [locator] Theorem 7.2.4, convex support and all three equivalent conditions.
[relation] quasiprojectivity, relative projectivity and existence of a strictly convex invariant Cartier divisor for the constructed toric map.
[status] statement; unproved [scope] properness and a strongly convex affine target are explicit; full-dimensional support is not imposed. -/
def projectivityCriterionStatement : Prop := StronglyConvex C →
  IsProper (FanAffineMorphisms.morphism fan C hC f hf hX) →
  Convex ℝ (fanSupport fan) ∧
  (RelativeProjective.IsQuasiprojective (gluedStructureMap ℂ fan hX) ↔
    RelativeProjective.IsProjective (FanAffineMorphisms.morphism fan C hC f hf hX)
      (hC.dualAffineSemigroup.structureMap ℂ)) ∧
  (RelativeProjective.IsProjective (FanAffineMorphisms.morphism fan C hC f hf hX)
      (hC.dualAffineSemigroup.structureMap ℂ) ↔ HasStrictInvariantCartier fan hX ho)

/-- [source] CLS2011 [locator] Theorem 7.2.4 with the toric-scheme construction included.
[relation] the fan colimit, integral structure, affine-chart cover and the projectivity criterion exist together.
[status] statement; unproved [scope] these geometric inputs are conclusions of this closed existence form, rather than silently assumed for an arbitrary cone diagram. -/
def fullExistenceStatement : Prop := StronglyConvex C →
  ∃ hX : HasColimit (chartDiagram ℂ fan),
    ∃ hI : IsIntegral (gluedFanScheme ℂ fan hX),
      letI := hI
      ∃ hT : IsOpenImmersion (fanTorusInclusion ℂ fan hX),
        letI := hT
        ∃ ho : chartOpenImmersionStatement ℂ fan hX,
          ∃ _hc : chartCoverStatement ℂ fan hX,
            projectivityCriterionStatement fan C hC f hf hX ho

variable (R : RayEnumeration fan) (a : DivisorCoefficients R)
variable (d : LocalCartierData fan R a)
variable (hu : localEquationsUnitOnOverlapStatement ℂ fan hX R a d ho)

/-- [source] CLS2011; author errata [locator] Theorem 7.2.6(a),(b); first-printing correction, p.331, last line.
[relation] f-ampleness of the actual invariant Cartier divisor is equivalent to strict convexity, and every multiple at least n-1 is f-very ample.
[status] statement; unproved [scope] uses the relative definitions; the author-corrected bound is n-1, replacing the n still present in the downloaded TeX. -/
def amplenessCriterionStatement : Prop := StronglyConvex C →
  IsProper (FanAffineMorphisms.morphism fan C hC f hf hX) →
  let X := gluedFanScheme ℂ fan hX
  let g := FanAffineMorphisms.morphism fan C hC f hf hX
  let b := hC.dualAffineSemigroup.structureMap ℂ
  let D := toricCartierDivisor ℂ fan hX R a d ho hc hu
  (RelativeAmpleness.IsAmpleDivisor g b D ↔ ToricPositivity.StrictlyConvexSupport d) ∧
  (2 ≤ n → RelativeAmpleness.IsAmpleDivisor g b D →
    ∀ k : ℕ, n - 1 ≤ k → RelativeAmpleness.IsVeryAmpleDivisor g b (k • D))

section General

/-- [source] CLS2011 [locator] paragraph immediately after Definition 7.2.5, reverse implication.
[relation] an f-ample line bundle supplies a line bundle with respect to which f is projective.
[status] proved [scope] the supplied bundle is its specified positive tensor power; no ampleness comparison theorem is used. -/
theorem ample_implies_projective {X Y : Scheme} (g : X ⟶ Y)
    (bY : Y ⟶ RelativeProjective.complexPoint) (F : X.Modules)
    (h : RelativeAmpleness.IsAmple g bY F) : RelativeProjective.IsProjective g bY := by
  rcases h with ⟨_, k, _, _, hp⟩
  exact ⟨CartierTensorStatements.tensorPower X F k, hp⟩

/-- [source] CLS2011 [locator] paragraph immediately after Definition 7.2.5.
[relation] a morphism is projective iff its source admits an f-ample line bundle.
[status] statement; unproved [scope] both schemes have finite type complex structure and the full equivalence is not inferred merely from the proved reverse direction. -/
def lineBundleProjectivityStatement {X Y : Scheme} (g : X ⟶ Y)
    (bY : Y ⟶ RelativeProjective.complexPoint) : Prop :=
  RelativeProjective.FiniteTypeOverComplex bY → RelativeProjective.FiniteTypeOverComplex (g ≫ bY) →
    (RelativeProjective.IsProjective g bY ↔ ∃ F : X.Modules, RelativeAmpleness.IsAmple g bY F)

end General

end Toric.FullBook.ToricRelativeAmpleness
