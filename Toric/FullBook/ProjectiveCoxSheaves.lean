module

public import Toric.FullBook.ProjectiveCoxPresentation
public import Toric.FullBook.ProjectiveLineBundles

/-! # The projective-space specialization of Cox twisting sheaves -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanSchemeStatements

namespace Toric.FullBook.ProjectiveCoxSheaves

variable (n : ℕ) (D : ProjectiveCoxPresentation.Data n)
variable {G : CoxGlobalSheaf.Geometry D.rays D.colimit} {hR : CoxFaceCoherence.RingCoherence D.rays}
variable (F : CoxSheafFunctor.AssociatedFunctor D.rays D.colimit G hR)

/-- [source] CLS2011 [locator] O_(P^n)(k) in Example 5.3.8.
[relation] the actual Cox twist transported along the specified projective fan/Proj isomorphism.
[status] construction [scope] the integer is interpreted through the specified degree-group isomorphism. -/
def twistingSheaf (k : ℤ) : (ProjectiveGeometry.projectiveSpace ℂ n).Modules :=
  (Scheme.Modules.pullback D.spaceIso.inv).obj
    (CoxTwists.twistingSheaf D.rays D.colimit F (D.classEquiv.symm k))

/-- [source] CLS2011 [locator] Example 5.3.8 and Examples 6.0.19--6.0.21.
[relation] the transported Cox twist agrees with the line bundle having the specified projective transition functions.
[status] statement; unproved [scope] the comparison is with the actual frame-based realization, not a named but unconstrained line bundle. -/
def usualTwistComparisonStatement (k : ℤ) (T : ProjectiveLineBundles.Realization n k) : Prop :=
  Nonempty (twistingSheaf n D F k ≅ T.sections.moduleSheaf)

/-- [source] CLS2011 [locator] the polynomial global sections in Example 5.3.8.
[relation] the actual complex global-section module of the transported Cox twist.
[status] construction [scope] scalars come from the canonical projective structure map. -/
abbrev globalSections (k : ℤ) :=
  LineBundleSections.GlobalSections (ProjectiveGeometry.projectiveSpace ℂ n)
    (ProjectiveGeometry.projectiveProjection ℂ n) (twistingSheaf n D F k)

/-- [source] CLS2011 [locator] the standard homogeneous component in Example 5.3.8.
[relation] the actual coordinate reindexing restricted to its prescribed homogeneous component.
[status] construction [scope] degree compatibility is the explicitly stated projective presentation target. -/
def polynomialMap (d : ℕ) (hd : ProjectiveCoxPresentation.degreePieceStatement n D d) :
    CoxGrading.piece D.rays (D.classEquiv.symm (d : ℤ)) →ₗ[ℂ]
      ProjectiveGeometry.projectiveGrading ℂ n d where
  toFun s := ⟨ProjectiveCoxPresentation.coordinateEquiv n D s, by
    change ProjectiveCoxPresentation.coordinateEquiv n D s ∈
      (ProjectiveGeometry.projectiveGrading ℂ n d : Set (MvPolynomial (Fin (n + 1)) ℂ))
    rw [← hd]
    exact ⟨s, s.property, rfl⟩⟩
  map_add' s t := Subtype.ext ((ProjectiveCoxPresentation.coordinateEquiv n D).map_add s t)
  map_smul' c s := Subtype.ext ((ProjectiveCoxPresentation.coordinateEquiv n D).toLinearMap.map_smul c s)

/-- [source] CLS2011 [locator] global-section transport in Example 5.3.8.
[relation] a global section on the fan model pulls back by the specified projective-space isomorphism.
[status] construction [scope] uses the actual pullback adjunction unit and canonical top-open transports. -/
def sectionPullback (k : ℤ)
    (s : CoxTwists.globalSections D.rays D.colimit F (D.classEquiv.symm k)) : globalSections n D F k :=
  (LineBundleSections.globalSectionEquiv (ProjectiveGeometry.projectiveSpace ℂ n)
      (ProjectiveGeometry.projectiveProjection ℂ n) (twistingSheaf n D F k)).symm
    (PullbackSectionSheaves.globalPullbackMap D.spaceIso.inv
      (CoxTwists.twistingSheaf D.rays D.colimit F (D.classEquiv.symm k))
      (LineBundleSections.globalSectionEquiv (gluedFanScheme ℂ D.fan D.colimit)
        (gluedStructureMap ℂ D.fan D.colimit)
        (CoxTwists.twistingSheaf D.rays D.colimit F (D.classEquiv.symm k)) s))

/-- [source] CLS2011 [locator] Gamma(P^n,O(k))=S_k in Example 5.3.8.
[relation] the global-section equivalence commutes with the specified Cox coordinate map and specified section pullback.
[status] definition [scope] records naturality of the identification, beyond equality of dimensions or unrelated vector-space isomorphisms. -/
structure GlobalSectionComparison (d : ℕ) (hd : ProjectiveCoxPresentation.degreePieceStatement n D d)
    (C : CoxTwists.GlobalSectionComparison D.rays D.colimit F (D.classEquiv.symm (d : ℤ))) where
  linearEquiv : ProjectiveGeometry.projectiveGrading ℂ n d ≃ₗ[ℂ] globalSections n D F (d : ℤ)
  compatibility : ∀ s,
    linearEquiv (polynomialMap n D d hd s) = sectionPullback n D F d (C.linearEquiv s)

/-- [source] CLS2011 [locator] Example 5.3.8, nonnegative global sections.
[relation] degree compatibility and the prescribed global-section equivalences exist.
[status] statement; unproved [scope] the same coordinate and scheme identifications are used throughout. -/
def globalSectionsStatement (d : ℕ) : Prop :=
  ∃ (hd : ProjectiveCoxPresentation.degreePieceStatement n D d)
    (C : CoxTwists.GlobalSectionComparison D.rays D.colimit F (D.classEquiv.symm (d : ℤ))),
    Nonempty (GlobalSectionComparison n D F d hd C)

variable [IsIntegral (ProjectiveGeometry.projectiveSpace ℂ n)]

/-- [source] CLS2011 [locator] O_(P^n)(k) is O_(P^n)(k D_i), Example 5.3.8.
[relation] the actual transported Cox sheaf agrees with the actual Cartier sheaf of any coordinate-hyperplane multiple.
[status] statement; unproved [scope] the hyperplane divisor has the prescribed local coordinate equations. -/
def hyperplaneComparisonStatement (k : ℤ) (i : Fin (n + 1))
    (H : CartierDivisorStatements.CartierDivisor (ProjectiveGeometry.projectiveSpace ℂ n)) : Prop :=
  ProjectiveLineBundles.IsCoordinateHyperplane n i H →
    Nonempty (twistingSheaf n D F k ≅
      CartierSheafStatements.cartierSheaf (ProjectiveGeometry.projectiveSpace ℂ n) (k • H))

end Toric.FullBook.ProjectiveCoxSheaves
