module

public import Toric.FullBook.PolytopeCoordinateRing
public import Toric.FullBook.AlgebraicNormalization

/-! # CLS 5.4.8: normalization and generation of the polytope section ring -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric Toric.CLS.Chapter02 Toric.CLS.Chapter02.Polytopes

namespace Toric.FullBook.PolytopeSectionNormalization

variable {n : ℕ} {P : Set (RealSpace n)} (A : PolytopeDivisors.Data P)
variable {s : ℕ} (L : Fin s ≃ LatticePoints P)

/-- [source] CLS2011 [locator] Theorem 5.4.8(a).
[relation] the actual external section ring is a normal domain.
[status] statement; unproved [scope] both the domain and integral-closedness assertions are conclusions. -/
def normalityStatement : Prop :=
  VeryAmple P → IsDomain (PolytopeCoordinateRing.SectionRing A) ∧
    IsIntegrallyClosed (PolytopeCoordinateRing.SectionRing A)

/-- [source] CLS2011 [locator] Theorem 5.4.8(b).
[relation] the specified coordinate substitution induces an injective map realizing the actual fraction-field normalization.
[status] statement; unproved [scope] the independent vanishing-ideal comparison is part of the conclusion, not an assumed theorem. -/
def normalizationStatement : Prop :=
  VeryAmple P → ∃ h : PolytopeCoordinateRing.kernelComparisonStatement A L,
    Function.Injective (PolytopeCoordinateRing.inclusion A L h) ∧
    AlgebraicNormalization.IsNormalizationMap (PolytopeCoordinateRing.inclusion A L h).toRingHom

/-- [source] CLS2011 [locator] Theorem 5.4.8(c)(3).
[relation] equality with the homogeneous coordinate ring means surjectivity of the specified natural inclusion.
[status] definition [scope] preserves the identification map between two independently constructed rings. -/
def coordinateImageIsWhole (h : PolytopeCoordinateRing.kernelComparisonStatement A L) : Prop :=
  Function.Surjective (PolytopeCoordinateRing.inclusion A L h)

/-- [source] CLS2011 [locator] the four conditions in Theorem 5.4.8(c).
[relation] successive equivalences connect the actual projective embedding, lattice decomposition, coordinate image and external degree-one generation.
[status] statement; unproved [scope] projective normality depends on this embedding; ring equality uses its specified inclusion. -/
def equivalenceStatement (h : PolytopeCoordinateRing.kernelComparisonStatement A L) : Prop :=
  VeryAmple P →
    (ProjectiveToric.IsProjectivelyNormal (PolytopeCoordinateRing.variety L) ↔ Normal P) ∧
    (Normal P ↔ coordinateImageIsWhole A L h) ∧
    (coordinateImageIsWhole A L h ↔
      CoxSectionRing.GeneratedInDegreeOne A.rays (PolytopeCoordinateRing.degree A))

/-- [source] CLS2011 [locator] Theorem 5.4.8, all clauses.
[relation] normality, the natural normalization inclusion and all four equivalent conditions on the specified rings and projective variety.
[status] statement; unproved [scope] existence of the kernel comparison is concluded; no normalization or projective-normality witness is a premise. -/
def fullStatement : Prop :=
  VeryAmple P →
    IsDomain (PolytopeCoordinateRing.SectionRing A) ∧
    IsIntegrallyClosed (PolytopeCoordinateRing.SectionRing A) ∧
    ∃ h : PolytopeCoordinateRing.kernelComparisonStatement A L,
      Function.Injective (PolytopeCoordinateRing.inclusion A L h) ∧
      AlgebraicNormalization.IsNormalizationMap (PolytopeCoordinateRing.inclusion A L h).toRingHom ∧
      PolytopeCoordinateRing.degreePreservingStatement A L ∧
      (ProjectiveToric.IsProjectivelyNormal (PolytopeCoordinateRing.variety L) ↔ Normal P) ∧
      (Normal P ↔ coordinateImageIsWhole A L h) ∧
      (coordinateImageIsWhole A L h ↔
        CoxSectionRing.GeneratedInDegreeOne A.rays (PolytopeCoordinateRing.degree A))

/-- [source] CLS2011 [locator] Exercise 5.4.6, required implication.
[relation] generation of the actual section ring in degree one implies the lattice-point decomposition property of P.
[status] statement; unproved [scope] retains the very ample full-dimensional polytope context of Theorem 5.4.8. -/
def generationImpliesNormalStatement : Prop :=
  VeryAmple P →
    CoxSectionRing.GeneratedInDegreeOne A.rays (PolytopeCoordinateRing.degree A) → Normal P

end Toric.FullBook.PolytopeSectionNormalization
