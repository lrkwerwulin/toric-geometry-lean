module

public import Toric.FullBook.CoxSheafFunctor
public import Toric.FullBook.DivisorialSheaves
public import Toric.ToricBoundaryStatements

/-! # Shifted Cox sheaves and their global sections

The global-section comparison is constrained by localization of each
homogeneous polynomial on every actual chart. The Weil comparison uses the
existing geometric boundary divisor, not a formal divisor label.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements

namespace Toric.FullBook.CoxTwists

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)
variable (hc : HasColimit (chartDiagram ℂ fan))
variable {G : CoxGlobalSheaf.Geometry R hc} {hR : CoxFaceCoherence.RingCoherence R}

/-- [source] CLS2011 [locator] the sheaf O_X(alpha) preceding Proposition 5.3.7.
[relation] the actual associated sheaf of the shifted regular Cox module.
[status] construction [scope] uses the same globally chart-compatible associated-sheaf functor. -/
def twistingSheaf (F : CoxSheafFunctor.AssociatedFunctor R hc G hR) (a : CoxRing.DegreeGroup R) :
    (gluedFanScheme ℂ fan hc).Modules :=
  F.functor.obj (CoxGradedModules.shiftedRing R a)

/-- [source] CLS2011 [locator] Proposition 5.3.7(a).
[relation] the actual complex vector space of global sections, with scalars induced by the canonical fan structure map.
[status] construction [scope] no independently chosen complex action on the section group is used. -/
abbrev globalSections (F : CoxSheafFunctor.AssociatedFunctor R hc G hR) (a : CoxRing.DegreeGroup R) :=
  LineBundleSections.GlobalSections (gluedFanScheme ℂ fan hc) (gluedStructureMap ℂ fan hc) (twistingSheaf R hc F a)

/-- [source] CLS2011 [locator] localization of S_alpha in the proof of Proposition 5.3.7(a).
[relation] the homogeneous polynomial is sent to the same numerator over denominator one in the local shifted module.
[status] construction [scope] the shift convention makes its local degree zero. -/
def polynomialLocalization (a : CoxRing.DegreeGroup R) (C : ConeIndex fan) (s : CoxGrading.piece R a) :
    CoxAffineSheaves.ChartModule R C.val (CoxGradedModules.shiftedRing R a) := by
  refine ⟨LocalizedModule.mk (s : CoxRing.Ring R) 1, 0, (s : CoxRing.Ring R), ?_, ?_⟩
  · change (s : CoxRing.Ring R) ∈ CoxGrading.piece R (a + (0 + 0 • CoxGrading.complementDegree R C.val))
    simpa only [zero_smul, zero_add, add_zero] using s.property
  · simp only [CoxLocalization.denominator, pow_zero]
    rfl

/-- [source] CLS2011 [locator] Proposition 5.3.7(a).
[relation] a complex-linear equivalence whose restriction on every affine chart is the prescribed polynomial localization.
[status] definition [scope] global naturality is expressed through the actual pullback unit and chart isomorphisms. -/
structure GlobalSectionComparison (F : CoxSheafFunctor.AssociatedFunctor R hc G hR)
    (a : CoxRing.DegreeGroup R) where
  linearEquiv : CoxGrading.piece R a ≃ₗ[ℂ] globalSections R hc F a
  chart_formula : ∀ (C : ConeIndex fan) (s : CoxGrading.piece R a),
    ((F.localIso C).hom.app (CoxGradedModules.shiftedRing R a)).app ⊤
      (PullbackSectionSheaves.globalPullbackMap (CoxGlobalSheaf.inclusion R hc G.comparison C)
        (twistingSheaf R hc F a)
        (LineBundleSections.globalSectionEquiv (gluedFanScheme ℂ fan hc) (gluedStructureMap ℂ fan hc)
          (twistingSheaf R hc F a) (linearEquiv s))) =
      CoxFaceSheaves.numeratorSection R C.val (CoxGradedModules.shiftedRing R a)
        (polynomialLocalization R a C s)

/-- [source] CLS2011 [locator] Proposition 5.3.7(a).
[relation] the prescribed global-section equivalence exists.
[status] statement; unproved [scope] keeps the actual fan cover and no-torus-factor conditions explicit. -/
def globalSectionsStatement (F : CoxSheafFunctor.AssociatedFunctor R hc G hR) (a : CoxRing.DegreeGroup R) : Prop :=
  CoxRing.NoTorusFactor R → chartOpenImmersionStatement ℂ fan hc → chartCoverStatement ℂ fan hc →
    Nonempty (GlobalSectionComparison R hc F a)

variable [IsIntegral (gluedFanScheme ℂ fan hc)] [IsLocallyNoetherian (gluedFanScheme ℂ fan hc)]

/-- [source] CLS2011 [locator] the invariant Weil divisor in Proposition 5.3.7(b).
[relation] the actual divisorial sheaf of the finite sum of geometric boundary prime divisors.
[status] construction [scope] codimension of the actual ray points and the codimension-one DVRs are independent explicit inputs. -/
def coefficientDivisorSheaf
    (hρ : Toric.ToricBoundaryStatements.rayCodimensionStatement ℂ fan hc R)
    (hDVR : ∀ p : WeilDivisors.PrimeDivisor (gluedFanScheme ℂ fan hc),
      IsDiscreteValuationRing (WeilDivisors.primeLocalRing (gluedFanScheme ℂ fan hc) p))
    (a : Toric.PolytopeSupportStatements.DivisorCoefficients R) : (gluedFanScheme ℂ fan hc).Modules :=
  DivisorialSheaves.sheaf (gluedFanScheme ℂ fan hc) hDVR
    (Toric.ToricBoundaryStatements.coefficientWeilDivisor ℂ fan hc R hρ a)

/-- [source] CLS2011 [locator] Proposition 5.3.7(b), invariant-divisor coefficient formulation.
[relation] the actual boundary-divisor sheaf agrees with the twist indexed by its coefficient class.
[status] statement; unproved [scope] the index uses the actual coefficient cokernel; its identification with the geometric Weil class group remains the earlier independent comparison target. -/
def divisorComparisonStatement (F : CoxSheafFunctor.AssociatedFunctor R hc G hR)
    (hρ : Toric.ToricBoundaryStatements.rayCodimensionStatement ℂ fan hc R)
    (hDVR : ∀ p : WeilDivisors.PrimeDivisor (gluedFanScheme ℂ fan hc),
      IsDiscreteValuationRing (WeilDivisors.primeLocalRing (gluedFanScheme ℂ fan hc) p))
    (a : Toric.PolytopeSupportStatements.DivisorCoefficients R) (α : CoxRing.DegreeGroup R) : Prop :=
  CoxRing.NoTorusFactor R → chartOpenImmersionStatement ℂ fan hc → chartCoverStatement ℂ fan hc →
    Toric.ToricClassStatements.coefficientClassMap R a = α →
      Nonempty (coefficientDivisorSheaf R hc hρ hDVR a ≅ twistingSheaf R hc F α)

end Toric.FullBook.CoxTwists
