module

public import Toric.AxiomStacksGradedQuotient
public import Toric.FullBook.ProjectiveCoordinatePoints

/-! # Actual Proj of the original homogeneous vanishing coordinate ring -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory AlgebraicGeometry
open Toric.CLS.Chapter02
attribute [local instance] MvPolynomial.gradedAlgebra

namespace Toric.FullBook.ProjectiveVanishingSchemes

variable {s : ℕ} (V : Set (ProjectivePoint s))

/-- [source] CLS2011 [locator] homogeneous coordinate ring in2.0, used in3.1.6.
[relation] SAME actual polynomial ring modulo the INDEPENDENT original homogeneous vanishing ideal of V.
[status] construction reuse [scope] ideal is not defined to be a desired monomial-map kernel. -/
abbrev CoordinateRing := HomogeneousCoordinateRing V

/-- [source] CLS2011; AxiomStacksF56a316 [locator] homogeneous coordinate quotient grading.
[relation] actual degreewise images of original standard polynomial pieces in SAME original vanishing-ideal quotient.
[status] construction reuse [scope] exact native Stacks graded quotient, not an existential or assumed grading. -/
abbrev grading := Stacks.GradedQuotient.grading (standardGrading s) (projectiveVanishingIdeal V)

/-- [source] CLS2011; AxiomStacksF56a316 [locator] homogeneous coordinate ring and GradedQuotient.gradedRing.
[relation] ACTUAL direct-sum graded ring is constructed from PROVED homogeneity of original generated vanishing ideal.
[status] proved construction [scope] no quotient-grading existence assumption or unproved instance. -/
instance gradedRing : GradedRing (grading V) :=
  Stacks.GradedQuotient.gradedRing (standardGrading s) (projectiveVanishingIdeal V)
    (projectiveHomogeneousIdeal V).isHomogeneous

/-- [source] CLS2011; AxiomStacksF56a316 [locator] actual quotient of homogeneous coordinate polynomials.
[relation] fixed graded ring hom sends EVERY original polynomial to its SAME actual quotient class.
[status] construction [scope] native degree membership follows actual quotient-image construction. -/
def gradedQuotient : standardGrading s →+*ᵍ grading V where
  __ := Ideal.Quotient.mk (projectiveVanishingIdeal V)
  map_mem hx := Stacks.GradedQuotient.mk_mem_grading _ _ hx

/-- [source] CLS2011; Mathlib401d [locator] actual homogeneous quotient Proj morphism.
[relation] positive-degree quotient classes lift to actual original same-degree polynomials, giving native irrelevant-ideal bound.
[status] proved [scope] no desired closed immersion or source scheme model is an input. -/
theorem irrelevant_le : HomogeneousIdeal.irrelevant (grading V) ≤
    (HomogeneousIdeal.irrelevant (standardGrading s)).map (gradedQuotient V) := by
  apply (HomogeneousIdeal.irrelevant_le (grading V)).mpr
  intro i hi x hx
  obtain ⟨a,ha,rfl⟩ := hx
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ hi ha)

/-- [source] CLS2011; Stacks constructions [locator] projective variety V from its original homogeneous coordinate ring.
[relation] ACTUAL polynomial homogeneous vanishing quotient Proj.
[status] construction [scope] defined for every V and coordinate count, including empty; no arbitrary successful projective model. -/
def space : Scheme := Proj (grading V)

/-- [source] CLS2011; Mathlib401d [locator] original inclusion of V in projective space.
[relation] ACTUAL native Proj map induced by SAME fixed graded polynomial quotient.
[status] construction [scope] map exists using PROVED irrelevant bound; desired closed immersion/comparison are outputs. -/
def inclusion : space V ⟶ ProjectiveCoordinatePoints.space s :=
  Proj.map (gradedQuotient V) (irrelevant_le V)

/-- [source] CLS2011; Stacks constructions [locator] complex base of homogeneous projective variety.
[relation] SAME original quotient Proj inclusion followed by SAME original standard polynomial complex structure.
[status] construction [scope] fixed SpecC base, not a free morphism. -/
def base : space V ⟶ Spec (CommRingCat.of ℂ) :=
  inclusion V ≫ ProjectiveCoordinatePoints.base s

/-- [source] CLS2011; Stacks constructions [locator] complex points of actual homogeneous quotient Proj.
[relation] ALL actual SpecC morphisms over SAME original quotient complex structure.
[status] construction [scope] not raw scheme primes or coefficient-field endomorphism points. -/
abbrev CPoints := {q : Spec (CommRingCat.of ℂ) ⟶ space V //
  q ≫ base V = 𝟙 (Spec (CommRingCat.of ℂ))}

/-- [source] CLS2011; Stacks constructions [locator] original homogeneous point represented on its projective subvariety.
[relation] actual overC quotient-Proj points whose SAME inclusion equals specified original homogeneous-coordinate morphism.
[status] construction [scope] source point remains independently fixed; existence/uniqueness are outputs. -/
def PointFiber (p : ProjectivePoint s) := {q : CPoints V //
  q.val ≫ inclusion V = ProjectiveCoordinatePoints.point p}

/-- [source] CLS2011; Stacks constructions [locator] homogeneous equations and projective variety/proj comparison needed in3.1.6.
[relation] original vanishing quotient Proj is reduced and closed in SAME projective space; actual overC points are EXACT original projective closure, via specified coordinate morphisms.
[status] statement; unproved [scope] EVERY V and coordinate-count boundary. Desired closed immersion, reducedness, point factorization/exhaustion/uniqueness are outputs, no free comparison bijection or successful model premise. -/
def comparisonStatement : Prop := ProjectiveCoordinatePoints.comparisonStatement s ∧
  IsClosedImmersion (inclusion V) ∧ IsReduced (space V) ∧
  (∀ p : ProjectivePoint s, Nonempty (PointFiber V p) ↔ p ∈ projectiveClosure V) ∧
  (∀ p : ProjectivePoint s, Subsingleton (PointFiber V p)) ∧
  ∀ q : CPoints V, ∃! p : ProjectivePoint s,
    p ∈ projectiveClosure V ∧ q.val ≫ inclusion V = ProjectiveCoordinatePoints.point p

end Toric.FullBook.ProjectiveVanishingSchemes
