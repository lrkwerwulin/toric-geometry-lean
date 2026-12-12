module

public import Toric.FullBook.PicardRankTwoClassification

/-! # Picard-number-one classification, CLS Exercise 7.3.10 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.PrincipalDivisorStatements

namespace Toric.FullBook.PicardRankOneClassification

variable {n : ℕ} (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram ℂ fan))
variable [IsIntegral (gluedFanScheme ℂ fan h)] [IsLocallyNoetherian (gluedFanScheme ℂ fan h)]

/-- [source] CLS2011 [locator] Exercise 7.3.10.
[relation] every smooth projective toric variety with actual Picard group Z is projective n-space over C.
[status] statement; unproved [scope] positive dimension, the actual Krull dimension and compatibility with the complex structure map are conclusions. -/
def classificationStatement
    (hLF : ∀ f : (gluedFanScheme ℂ fan h).functionFieldˣ, LocallyFiniteSupport (orderFunction f)) : Prop :=
  Smooth (gluedStructureMap ℂ fan h) →
  ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ fan h) →
  Nonempty (WeilDivisors.PicardGroup (gluedFanScheme ℂ fan h) hLF ≃+ ℤ) →
    0 < n ∧ topologicalKrullDim (gluedFanScheme ℂ fan h) = (n : WithBot ℕ∞) ∧
    ∃ e : gluedFanScheme ℂ fan h ≅ ProjectiveGeometry.projectiveSpace ℂ n,
      e.hom ≫ ProjectiveGeometry.projectiveProjection ℂ n = gluedStructureMap ℂ fan h

/-- [source] CLS2011 [locator] the primitive-collection method requested in Exercise 7.3.10.
[relation] there are n+1 rays, the full ray set is the unique primitive collection, and its primitive-ray sum is zero.
[status] statement; unproved [scope] uses the actual fan-ray enumeration and the existing minimal-subcollection predicate. -/
def primitiveCollectionStatement (R : RayEnumeration fan)
    (hLF : ∀ f : (gluedFanScheme ℂ fan h).functionFieldˣ, LocallyFiniteSupport (orderFunction f)) : Prop :=
  Smooth (gluedStructureMap ℂ fan h) →
  ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ fan h) →
  Nonempty (WeilDivisors.PicardGroup (gluedFanScheme ℂ fan h) hLF ≃+ ℤ) →
    R.count = n + 1 ∧
    (∀ P, CoxRing.IsPrimitiveCollection R P ↔ P = Finset.univ) ∧
    PrimitiveRelations.raySum fan R Finset.univ = 0

end Toric.FullBook.PicardRankOneClassification
