module

public import Toric.FullBook.ProjectiveLineBundles

/-! # Linear spans of actual complex-valued projective scheme points -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry

namespace Toric.FullBook.ProjectiveLinearSpans

attribute [local instance] MvPolynomial.gradedAlgebra

/-- [source] CLS2011 [locator] the complex points in Exercise 7.3.7(c).
[relation] the unique point of Spec(C), represented by its zero prime ideal.
[status] construction [scope] evaluates actual Spec(C)-valued scheme morphisms. -/
def complexPoint : Spec (CommRingCat.of ℂ) := ⟨⊥, Ideal.isPrime_bot⟩

variable (m : ℕ) {ι : Type} (p : ι → (Spec (CommRingCat.of ℂ) ⟶ ProjectiveGeometry.projectiveSpace ℂ m))

/-- [source] CLS2011 [locator] the projective linear span in Exercise 7.3.7(c).
[relation] intersect all homogeneous linear hyperplanes containing every specified actual complex point.
[status] construction [scope] the result is a subset of all scheme points of projective space, including nonclosed points. -/
def span : Set (ProjectiveGeometry.projectiveSpace ℂ m) :=
  {x | ∀ l : ProjectiveGeometry.projectiveGrading ℂ m 1,
    (∀ i, l.val ∈ (p i complexPoint).asHomogeneousIdeal.toIdeal) →
      l.val ∈ x.asHomogeneousIdeal.toIdeal}

/-- [source] CLS2011 [locator] the points connected by a linear plane in Exercise 7.3.7(c).
[relation] every specified point belongs to its actual linear span.
[status] proved [scope] immediate from the intersection-of-hyperplanes construction. -/
theorem point_mem_span (i : ι) : p i complexPoint ∈ span m p := by
  intro l hl
  exact hl i

/-- [source] CLS2011 [locator] a projective r-plane in Exercise 7.3.7(c),(e).
[relation] a closed immersed copy of projective r-space with the exact linear-span image.
[status] structure definition [scope] fixes both the scheme and its ambient projective image; it is not an arbitrary abstract variety of dimension r. -/
structure Plane (r : ℕ) where
  map : ProjectiveGeometry.projectiveSpace ℂ r ⟶ ProjectiveGeometry.projectiveSpace ℂ m
  closed : IsClosedImmersion map
  over : map ≫ ProjectiveGeometry.projectiveProjection ℂ m = ProjectiveGeometry.projectiveProjection ℂ r
  image : Set.range map = span m p

end Toric.FullBook.ProjectiveLinearSpans
