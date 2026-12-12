module

public import Toric.FullBook.AffineStrictTransform
public import Toric.FullBook.PlaneBlowupCoxMap
public import Toric.CLS.Chapter02.ProjectiveCoordinates

/-! # Lines through the blown-up origin and their exceptional directions -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.LineStrictTransform

variable (a b : ℂ)

/-- [source] CLS2011 [locator] line a*x+b*y=0 in Example 5.1.16.
[relation] the actual two-variable linear polynomial defining the source line.
[status] construction [scope] nonzero coefficients are required by the geometric conclusions below. -/
def polynomial : PlaneOriginBlowup.CoordinateRing :=
  MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1

/-- [source] CLS2011 [locator] homogeneous proper transform of the line, Example 5.1.16.
[relation] the literal polynomial a*x+b*y in the three Cox coordinates t,x,y.
[status] construction [scope] it does not contain the exceptional factor t. -/
def homogeneousPolynomial : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.C a * MvPolynomial.X 1 + MvPolynomial.C b * MvPolynomial.X 2

/-- [source] CLS2011 [locator] t(a*x+b*y)=0 in Example 5.1.16.
[relation] the actual polynomial substitution for the total transform includes one exceptional factor.
[status] proved [scope] no division by t is performed inside the polynomial ring. -/
theorem total_factor :
    BlowupHomogenization.polynomialMap (polynomial a b) =
      MvPolynomial.X 0 * homogeneousPolynomial a b := by
  simp [BlowupHomogenization.polynomialMap, polynomial, homogeneousPolynomial,
    mul_add, mul_assoc, mul_comm]

/-- [source] CLS2011 [locator] the line L in Example 5.1.16.
[relation] the actual principal defining ideal in the affine plane.
[status] construction [scope] zero coefficients are permitted as a total definition. -/
def lineIdeal : Ideal PlaneOriginBlowup.CoordinateRing := Ideal.span {polynomial a b}

/-- [source] CLS2011 [locator] proper transform of L in Example 5.1.16.
[relation] the actual strict-transform ideal obtained by scheme-theoretic closure off the exceptional locus.
[status] construction [scope] not merely an independently named linear equation. -/
def strictIdeal : PlaneOriginBlowup.space.IdealSheafData :=
  AffineStrictTransform.strictIdeal PlaneOriginBlowup.originIdeal (lineIdeal a b)

/-- [source] CLS2011 [locator] proper-transform curve in Example 5.1.16.
[relation] the actual closed subscheme defined by the strict line ideal.
[status] construction [scope] retains the complete scheme structure. -/
def curve : Scheme := (strictIdeal a b).subscheme

/-- [source] CLS2011 [locator] proper transform meets the exceptional locus, Example 5.1.16.
[relation] the actual scheme fiber product of the strict line and exceptional closed subschemes inside the blowup.
[status] construction [scope] includes intersection multiplicity rather than only the underlying set. -/
def exceptionalIntersection : Scheme :=
  pullback (strictIdeal a b).subschemeι (AffineBlowup.exceptionalInclusion PlaneOriginBlowup.originIdeal)

/-- [source] CLS2011 [locator] a*x+b*y=0 on the Cox open, Example 5.1.16.
[relation] the actual ideal of the specified homogeneous line on D(x) union D(y).
[status] construction [scope] compares below with the pullback of the geometric strict ideal. -/
def homogeneousIdeal : PlaneBlowupCoxMap.source.IdealSheafData :=
  (AffineBlowup.baseIdeal (Ideal.span {homogeneousPolynomial a b})).comap PlaneBlowupCoxMap.coxOpen.ι

/-- [source] CLS2011 [locator] homogeneous proper-transform equation in Example 5.1.16.
[relation] the actual strict line ideal pulls back to the stated Cox homogeneous ideal.
[status] statement; unproved [scope] the nonzero-line hypothesis and conditional Cox lift inputs remain explicit. -/
def homogeneousComparisonStatement
    (hU : AffineBlowup.universalPropertyStatement PlaneOriginBlowup.originIdeal)
    (hC : PlaneBlowupCoxMap.centerPullbackCartierStatement) : Prop :=
  a ≠ 0 ∨ b ≠ 0 →
    (strictIdeal a b).comap (PlaneBlowupCoxMap.lift hU hC) = homogeneousIdeal a b

/-- [source] CLS2011 [locator] strict line over its original line, Example 5.1.16.
[relation] restriction of the blowdown identifies the strict transform with the original nonzero line.
[status] statement; unproved [scope] this is the constructed map to the original closed subscheme. -/
def lineIsomorphismStatement : Prop :=
  a ≠ 0 ∨ b ≠ 0 →
    IsIso (AffineStrictTransform.toOriginal PlaneOriginBlowup.originIdeal (lineIdeal a b))

/-- [source] CLS2011 [locator] the exceptional intersection point of L, Example 5.1.16.
[relation] the actual intersection is one reduced complex point.
[status] statement; unproved [scope] a scheme isomorphism with Spec C, not only a set cardinality claim. -/
def intersectionPointStatement : Prop :=
  a ≠ 0 ∨ b ≠ 0 → Nonempty (exceptionalIntersection a b ≅ Spec (CommRingCat.of ℂ))

/-- [source] CLS2011 [locator] exceptional direction (-b,a) in Example 5.1.16.
[relation] the specified pair is nonzero for a nonzero line.
[status] proved [scope] supplies the nonzero vector needed by actual projectivization. -/
theorem direction_nonzero (h : a ≠ 0 ∨ b ≠ 0) : (![-b, a] : Fin 2 → ℂ) ≠ 0 := by
  intro hz
  have ha : a = 0 := by simpa using congrFun hz 1
  have hb : b = 0 := by simpa using congrFun hz 0
  exact h.elim (fun h => h ha) (fun h => h hb)

/-- [source] CLS2011 [locator] (-b,a) in P^1, Example 5.1.16.
[relation] the actual projective point of the specified nonzero direction vector.
[status] construction [scope] uses the existing projectivization quotient, not an arbitrary point label. -/
def direction (h : a ≠ 0 ∨ b ≠ 0) : Toric.CLS.Chapter02.ProjectivePoint 2 :=
  Toric.CLS.Chapter02.projectiveMk ![-b, a] (direction_nonzero a b h)

/-- [source] CLS2011 [locator] Cox coordinates (0,-b,a), Example 5.1.16.
[relation] the actual complex-point morphism into Spec C[t,x,y] given by evaluation at the specified tuple.
[status] construction [scope] the factorization through the Cox open and strict intersection is stated separately. -/
def ambientDirection : Spec (CommRingCat.of ℂ) ⟶ PlaneBlowupCoxMap.Ambient :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval ![(0 : ℂ), -b, a]).toRingHom)

/-- [source] CLS2011 [locator] the strict-transform intersection has homogeneous coordinates (0,-b,a).
[relation] the specified ambient point lifts to the Cox open and maps to the complete reduced intersection scheme.
[status] statement; unproved [scope] compatibility is equality of the actual scheme morphisms. -/
def intersectionDirectionStatement
    (hU : AffineBlowup.universalPropertyStatement PlaneOriginBlowup.originIdeal)
    (hC : PlaneBlowupCoxMap.centerPullbackCartierStatement) : Prop :=
  a ≠ 0 ∨ b ≠ 0 →
    ∃ p : Spec (CommRingCat.of ℂ) ⟶ PlaneBlowupCoxMap.source,
      p ≫ PlaneBlowupCoxMap.coxOpen.ι = ambientDirection a b ∧
      ∃ e : exceptionalIntersection a b ≅ Spec (CommRingCat.of ℂ),
        e.inv ≫ pullback.fst (strictIdeal a b).subschemeι
            (AffineBlowup.exceptionalInclusion PlaneOriginBlowup.originIdeal) ≫
            (strictIdeal a b).subschemeι = p ≫ PlaneBlowupCoxMap.lift hU hC

/-- [source] CLS2011 [locator] separation of tangent directions at the end of Example 5.1.16.
[relation] two nonzero line coefficient pairs yield the same exceptional projective direction exactly when they are proportional.
[status] statement; unproved [scope] proportionality is the explicit determinant equation a*d=b*c. -/
def directionEqualityStatement (c d : ℂ) (h : a ≠ 0 ∨ b ≠ 0) (h' : c ≠ 0 ∨ d ≠ 0) : Prop :=
  direction a b h = direction c d h' ↔ a * d = b * c

/-- [source] CLS2011 [locator] the line and tangent-direction conclusions of Example 5.1.16.
[relation] a nonzero line has the stated strict Cox ideal and a single reduced exceptional intersection with the prescribed coordinates, for an actual quotient presentation.
[status] statement; unproved [scope] the quotient and point comparison witnesses are conclusions, without supplied blowup-universal-property hypotheses. -/
def fullStatement : Prop :=
  a ≠ 0 ∨ b ≠ 0 → ∃ Q : PlaneBlowupCoxMap.QuotientPresentation,
    (strictIdeal a b).comap Q.map = homogeneousIdeal a b ∧
    IsIso (AffineStrictTransform.toOriginal PlaneOriginBlowup.originIdeal (lineIdeal a b)) ∧
    ∃ p : Spec (CommRingCat.of ℂ) ⟶ PlaneBlowupCoxMap.source,
      p ≫ PlaneBlowupCoxMap.coxOpen.ι = ambientDirection a b ∧
      ∃ e : exceptionalIntersection a b ≅ Spec (CommRingCat.of ℂ),
        e.inv ≫ pullback.fst (strictIdeal a b).subschemeι
            (AffineBlowup.exceptionalInclusion PlaneOriginBlowup.originIdeal) ≫
            (strictIdeal a b).subschemeι = p ≫ Q.map

end Toric.FullBook.LineStrictTransform
