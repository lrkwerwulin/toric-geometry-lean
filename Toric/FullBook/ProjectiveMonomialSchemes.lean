module

public import Toric.FullBook.ProjectiveVanishingSchemes
public import Toric.FullBook.RegularTorusPoints
public import Toric.CLS.Chapter02.PolytopeVarieties

/-! # Actual projective monomial map and independent original closure scheme -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.CLS.Chapter02

namespace Toric.FullBook.ProjectiveMonomialSchemes

variable {n s : ℕ} (A : Fin s → Lattice n) (hs : 0 < s)

/-- [source] CLS2011 [locator] original complete monomial configuration in2.3/3.1.6.
[relation] first original coordinate, using ONLY actual positive coordinate count.
[status] construction [scope] no character-lattice change or successful projective model. -/
def first : Fin s := ⟨0,hs⟩

/-- [source] CLS2011 [locator] homogeneous monomial coordinate ratios used in3.1.6.
[relation] SAME original exponent minus first original exponent, giving original ratios chi^(m_i-m_0).
[status] construction [scope] common homogeneous scaling only; no GL change/reordering of original characters. -/
def ratioExponent (i : Fin s) : Lattice n := A i-A (first hs)

/-- [source] CLS2011 [locator] original monomial first-coordinate normalization.
[relation] actual first ratio exponent isZERO.
[status] proved [scope] independent of every polytope/very-ampleness/fan assertion. -/
theorem ratioExponent_first : ratioExponent A hs (first hs) = 0 := by
  simp [ratioExponent]

/-- [source] CLS2011; Mathlib401d [locator] original Laurent functions on actual torus.
[relation] canonical Gamma-Spec map for SAME original complex group algebra.
[status] construction [scope] every original Laurent character and complex scalar retained. -/
def torusSections (n : ℕ) : AddMonoidAlgebra ℂ (Lattice n) →+*
    Γ(ToricBoundaryStatements.torusScheme ℂ n, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ (Lattice n)))).inv.hom

/-- [source] CLS2011 [locator] original projective monomial map in2.3/3.1.6.
[relation] actual Xi substitution to SAME original Laurent monomial chi^(m_i-m_0).
[status] construction [scope] every original variable/scalar fixed before desired kernel, closure or fan comparisons. -/
def polynomialMap : MvPolynomial (Fin s) ℂ →ₐ[ℂ] AddMonoidAlgebra ℂ (Lattice n) :=
  MvPolynomial.aeval (fun i => AddMonoidAlgebra.single (ratioExponent A hs i) (1 : ℂ))

/-- [source] CLS2011 [locator] original projective monomial map by actual regular sections.
[relation] SAME prescribed Laurent substitution followed by SAME canonical global-sections map.
[status] construction [scope] not an arbitrary morphism into a projective model. -/
def sectionMap : MvPolynomial (Fin s) ℂ →+*
    Γ(ToricBoundaryStatements.torusScheme ℂ n, ⊤) :=
  (torusSections n).comp (polynomialMap A hs).toRingHom

/-- [source] CLS2011; Stacks constructions [locator] projective monomial coordinate cover.
[relation] SAME first normalized Laurent coordinate is actuallyONE on the ENTIRE original torus scheme.
[status] proved [scope] covers all original scheme primes; no assumed projective map or closed-point-only cover. -/
theorem sectionMap_cover : ProjectiveCoordinateMap.Covers (sectionMap A hs) := by
  change (⨆ i, ProjectiveCoordinateMap.coordinateOpen (sectionMap A hs) i) = ⊤
  have h0 : ProjectiveCoordinateMap.coordinateOpen (sectionMap A hs) (first hs) = ⊤ := by
    simp [ProjectiveCoordinateMap.coordinateOpen,sectionMap,polynomialMap,ratioExponent,
      ← AddMonoidAlgebra.one_def]
  apply top_unique
  rw [← h0]
  exact le_iSup (ProjectiveCoordinateMap.coordinateOpen (sectionMap A hs)) (first hs)

/-- [source] CLS2011; Stacks constructions [locator] original projective monomial map in3.1.6.
[relation] ACTUAL native morphism from ORIGINAL Laurent torus to SAME polynomial Proj, constructed by specified original ratio coordinates.
[status] construction [scope] map fixed BEFORE defining original closure scheme or desired fan isomorphism. -/
def ambientMap : ToricBoundaryStatements.torusScheme ℂ n ⟶ ProjectiveCoordinatePoints.space s :=
  ProjectiveCoordinateMap.morphism (sectionMap A hs) (sectionMap_cover A hs)

/-- [source] CLS2011 [locator] original projective monomial closure in2.3/3.1.6.
[relation] SAME independent homogeneous-equation closure of original classical monomial image.
[status] construction reuse [scope] neither fan scheme nor desired Laurent-map kernel defines this set. -/
abbrev classicalVariety := ProjectiveToric.projectiveMonomialClosure A

/-- [source] CLS2011; Stacks constructions [locator] native projective scheme of original monomial closure.
[relation] ACTUAL Proj of SAME original classical closure's independent homogeneous vanishing coordinate ring.
[status] construction [scope] no successful fan/variety isomorphism is a field or premise. -/
abbrev space := ProjectiveVanishingSchemes.space (classicalVariety A)

/-- [source] CLS2011 [locator] original classical monomial point.
[relation] exact original homogeneous vector(chi^m_i(t)) in native quotient.
[status] construction reuse [scope] common normalized-ratio scheme map comparison is an OUTPUT. -/
abbrev classicalPoint (t : Torus ℂ n) := ProjectiveToric.projectiveMonomialPoint A hs t

/-- [source] CLS2011; Mathlib401d [locator] original complex torus point as a scheme morphism.
[relation] Spec of actual Laurent evaluation at SAME original torus parameter.
[status] construction [scope] original all-character evaluation fixes complex scalars. -/
def torusPoint (t : Torus ℂ n) : Spec (CommRingCat.of ℂ) ⟶ ToricBoundaryStatements.torusScheme ℂ n :=
  Spec.map (CommRingCat.ofHom
    (AddMonoidAlgebra.lift ℂ ℂ (Lattice n) (torusEvaluation t)).toRingHom)

/-- [source] CLS2011; Stacks constructions [locator] original projective monomial closure/coordinates needed in3.1.6.
[relation] SAME actual native Laurent map preserves original complex base and agrees on EVERY original torus point with original unnormalized homogeneous monomial point; actual original vanishing Proj realizes exactly the classical closure.
[status] statement; unproved [scope] every original configuration and positive count. Closure/point/base/factorization comparisons are OUTPUTS, no desired kernel or arbitrary successful model hypothesis. -/
def comparisonStatement : Prop :=
  ProjectiveVanishingSchemes.comparisonStatement (classicalVariety A) ∧
  projectiveClosure (classicalVariety A) = classicalVariety A ∧
  ambientMap A hs ≫ ProjectiveCoordinatePoints.base s = RegularTorusPoints.base n ∧
  (∀ t : Torus ℂ n, torusPoint t ≫ ambientMap A hs =
    ProjectiveCoordinatePoints.point (classicalPoint A hs t)) ∧
  ∃ j : ToricBoundaryStatements.torusScheme ℂ n ⟶ space A,
    j ≫ ProjectiveVanishingSchemes.inclusion (classicalVariety A) = ambientMap A hs ∧
    j ≫ ProjectiveVanishingSchemes.base (classicalVariety A) = RegularTorusPoints.base n

end Toric.FullBook.ProjectiveMonomialSchemes
