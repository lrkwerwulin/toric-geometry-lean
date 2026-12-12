module

public import Toric.FullBook.CoxRestrictionModules
public import Toric.FullBook.CoxFaceDenominators
public import Toric.FullBook.CoxChartComparison

/-! # Actual Cox ring and module restrictions along cone inclusions -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric.FanoMirrorStatements Toric.FanSchemeStatements

namespace Toric.FullBook.CoxFaceRestrictions

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)

def reindexRingMap (f q : CoxRing.Ring R) (d e : CoxRing.DegreeGroup R)
    (hf : f ∈ CoxGrading.piece R d) (hq : q ∈ CoxGrading.piece R e)
    (g : CoxRing.Ring R) (hg : f * q = g) :
    CoxLocalization.ZeroRing R f →+* CoxLocalization.ZeroRing R g := by
  subst g
  exact CoxRestrictionScalars.zeroRingMap R f q d e hf hq

def reindexModuleMap (f q : CoxRing.Ring R) (d e : CoxRing.DegreeGroup R)
    (hf : f ∈ CoxGrading.piece R d) (hq : q ∈ CoxGrading.piece R e)
    (g : CoxRing.Ring R) (b : CoxRing.DegreeGroup R) (hg : f * q = g) (hb : d + e = b)
    (hgb : g ∈ CoxGrading.piece R b) (M : CoxGradedModules.Data R) :
    CoxLocalization.degreeZero R f d hf M →ₛₗ[reindexRingMap R f q d e hf hq g hg]
      CoxLocalization.degreeZero R g b hgb M := by
  subst g b
  exact CoxRestrictionModules.componentMap R f q d e hf hq M 0

/-- [source] CLS2011 [locator] Lemma 5.3.2, degree-zero face restriction.
[relation] the actual localization map for the inclusion tau <= sigma.
[status] construction [scope] uses the proved complement factorization and the fixed homogeneous fraction map. -/
def ringMap {τ σ : Cone n} (h : τ ≤ σ) :
    CoxAffineSheaves.ChartRing R σ →+* CoxAffineSheaves.ChartRing R τ :=
  reindexRingMap R (CoxRing.complementMonomial R σ)
    (CoxFaceDenominators.factor R τ σ) (CoxGrading.complementDegree R σ)
    (CoxFaceDenominators.factorDegree R τ σ) (CoxGrading.complement_homogeneous R σ)
    (CoxFaceDenominators.factor_homogeneous R τ σ)
    (CoxRing.complementMonomial R τ) (CoxFaceDenominators.complement_mul_factor R h)

/-- [source] CLS2011 [locator] degree-zero module restriction in Proposition 5.3.3.
[relation] the actual semilinear localization map between the two affine chart modules.
[status] construction [scope] the exact denominator and class-degree equalities transport the already verified fraction map. -/
def moduleMap {τ σ : Cone n} (h : τ ≤ σ) (M : CoxGradedModules.Data R) :
    CoxAffineSheaves.ChartModule R σ M →ₛₗ[ringMap R h] CoxAffineSheaves.ChartModule R τ M :=
  reindexModuleMap R (CoxRing.complementMonomial R σ) (CoxFaceDenominators.factor R τ σ)
    (CoxGrading.complementDegree R σ) (CoxFaceDenominators.factorDegree R τ σ)
    (CoxGrading.complement_homogeneous R σ) (CoxFaceDenominators.factor_homogeneous R τ σ)
    (CoxRing.complementMonomial R τ) (CoxGrading.complementDegree R τ)
    (CoxFaceDenominators.complement_mul_factor R h) (CoxFaceDenominators.complement_degree_add R h)
    (CoxGrading.complement_homogeneous R τ) M

/-- [source] CLS2011 [locator] Lemma 5.3.2, natural comparison with the semigroup chart map.
[relation] the constructed fraction restriction equals transport of the semigroup algebra inclusion through the specified chart comparisons.
[status] statement; unproved [scope] the chart comparisons have fixed constant and character formulas; the equality is not assumed by either map's definition. -/
def comparisonStatement {C D : ConeIndex fan} (h : C.val ≤ D.val)
    (eC : CoxChartComparison.Comparison R C) (eD : CoxChartComparison.Comparison R D) : Prop :=
  ringMap R h = CoxChartComparison.faceMap R eC eD h

end Toric.FullBook.CoxFaceRestrictions
