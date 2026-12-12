module

public import Toric.FullBook.AffineStrictTransform
public import Toric.FullBook.CuspBlowupPolynomials
public import Toric.FullBook.PlaneBlowupCoxMap
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # The actual strict transform of the cusp in the origin blowup -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.CuspStrictTransform

/-- [source] CLS2011 [locator] Example 5.2.11, the plane cusp.
[relation] the actual principal ideal (z_1^3-z_2^2) in the plane coordinate ring.
[status] construction [scope] nilpotent and multiplicity data are retained by the ideal construction. -/
def cuspIdeal : Ideal PlaneOriginBlowup.CoordinateRing := Ideal.span {CuspBlowupPolynomials.cusp}

/-- [source] CLS2011 [locator] Example 5.2.11, proper transform.
[relation] the actual scheme-theoretic strict-transform ideal in the constructed Rees blowup.
[status] construction [scope] obtained by restriction off the exceptional locus and ideal-theoretic closure. -/
def strictIdeal : PlaneOriginBlowup.space.IdealSheafData :=
  AffineStrictTransform.strictIdeal PlaneOriginBlowup.originIdeal cuspIdeal

/-- [source] CLS2011 [locator] Example 5.2.11, proper transform curve.
[relation] the actual closed curve defined by the strict-transform ideal.
[status] construction [scope] not merely the vanishing set of a guessed local polynomial. -/
def curve : Scheme := strictIdeal.subscheme

/-- [source] CLS2011 [locator] the map of the proper transform to the plane.
[relation] inclusion in the actual blowup followed by its canonical blowdown.
[status] construction [scope] fixes the map that is compared with normalization. -/
def toPlane : curve ⟶ AffineBlowup.Base PlaneOriginBlowup.CoordinateRing :=
  strictIdeal.subschemeι ≫ PlaneOriginBlowup.blowdown

/-- [source] CLS2011 [locator] the complex structure of the proper transform.
[relation] the actual composite structure morphism to Spec C.
[status] construction [scope] smoothness below concerns this map. -/
def structureMap : curve ⟶ Spec (CommRingCat.of ℂ) := toPlane ≫ PlaneOriginBlowup.planeBase

/-- [source] CLS2011 [locator] proper-transform equation on the first blowup chart, Example 5.2.11.
[relation] the actual strict ideal pulls back to (z_1-v^2) under the specified chart comparison.
[status] statement; unproved [scope] the affine ideal is transported through the actual Gamma-Spec identification. -/
def firstChartStatement (C : PlaneOriginBlowup.FirstChartComparison) : Prop :=
  AffineStrictTransform.idealInAffineCoordinates strictIdeal
      ((PlaneOriginBlowup.firstChartIso C).inv ≫ (PlaneOriginBlowup.chart 0).ι) =
    Ideal.span {CuspBlowupPolynomials.firstStrict}

/-- [source] CLS2011 [locator] proper-transform equation on the second blowup chart, Example 5.2.11.
[relation] the actual strict ideal pulls back to (u^3*z_2-1) under the specified second chart comparison.
[status] statement; unproved [scope] uses the order (u,z_2), explicitly distinguished from the source order (t,x). -/
def secondChartStatement (C : PlaneOriginBlowup.SecondChartComparison) : Prop :=
  AffineStrictTransform.idealInAffineCoordinates strictIdeal
      ((PlaneOriginBlowup.secondChartIso C).inv ≫ (PlaneOriginBlowup.chart 1).ι) =
    Ideal.span {CuspBlowupPolynomials.secondStrict}

/-- [source] CLS2011 [locator] homogeneous proper transform in Example 5.2.11.
[relation] the ideal (t*x^3-y^2) on the actual Cox open subscheme.
[status] construction [scope] this ideal omits the exceptional factor t^2 by definition and is compared with the geometric strict ideal below. -/
def homogeneousIdeal : PlaneBlowupCoxMap.source.IdealSheafData :=
  (AffineBlowup.baseIdeal (Ideal.span {CuspBlowupPolynomials.homogeneousStrict})).comap
    PlaneBlowupCoxMap.coxOpen.ι

/-- [source] CLS2011 [locator] homogeneous/local compatibility in Example 5.2.11.
[relation] pulling back the actual strict ideal by the canonical Cox lift gives exactly the specified homogeneous ideal.
[status] statement; unproved [scope] the lift uses the previously stated universal-property and Cartier-pullback proofs. -/
def homogeneousComparisonStatement
    (hU : AffineBlowup.universalPropertyStatement PlaneOriginBlowup.originIdeal)
    (hC : PlaneBlowupCoxMap.centerPullbackCartierStatement) : Prop :=
  strictIdeal.comap (PlaneBlowupCoxMap.lift hU hC) = homogeneousIdeal

/-- [source] CLS2011 [locator] the cusp parametrization underlying its resolution, Example 5.2.11.
[relation] the specified polynomial normalization map z_1 maps to s^2, z_2 maps to s^3.
[status] construction [scope] this ring map fixes the comparison with the plane. -/
def normalizationMap : PlaneOriginBlowup.CoordinateRing →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3]

/-- [source] CLS2011 [locator] smooth proper transform of the cusp, Example 5.2.11.
[relation] the actual strict transform is an affine line with the specified normalization map to the plane.
[status] statement; unproved [scope] the isomorphism must commute with the fixed map to the plane. -/
def normalizationStatement : Prop :=
  ∃ e : curve ≅ Spec (CommRingCat.of (Polynomial ℂ)),
    e.hom ≫ Spec.map (CommRingCat.ofHom normalizationMap.toRingHom) = toPlane

/-- [source] CLS2011 [locator] the proper transform is smooth in Example 5.2.11.
[relation] the actual structure morphism of the strict-transform curve to Spec C is smooth.
[status] statement; unproved [scope] smoothness concerns the scheme constructed from the strict ideal, not an abstract replacement curve. -/
def smoothStatement : Prop := Smooth structureMap

/-- [source] CLS2011 [locator] Example 5.2.11, complete geometric conclusion in the constructed scheme model.
[relation] the actual blowup charts and quotient presentation exist, the specified strict ideals agree, and the actual strict curve is smooth with its fixed normalization map.
[status] statement; unproved [scope] all comparison witnesses are conclusions; no universal-property proof is supplied as an extra premise. -/
def fullStatement : Prop :=
  ∃ (C₁ : PlaneOriginBlowup.FirstChartComparison)
    (C₂ : PlaneOriginBlowup.SecondChartComparison) (Q : PlaneBlowupCoxMap.QuotientPresentation),
    PlaneOriginBlowup.chart 0 ⊔ PlaneOriginBlowup.chart 1 = ⊤ ∧
      firstChartStatement C₁ ∧ secondChartStatement C₂ ∧
      strictIdeal.comap Q.map = homogeneousIdeal ∧ normalizationStatement ∧ smoothStatement

end Toric.FullBook.CuspStrictTransform
