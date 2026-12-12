module

public import Toric.FullBook.SplitProjectiveGeometry

/-! # Kleinschmidt's classification as stated in CLS Theorem 7.3.7 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements
open Toric.PrincipalDivisorStatements

namespace Toric.FullBook.PicardRankTwoClassification

variable {n : ℕ} (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram ℂ fan))
variable [IsIntegral (gluedFanScheme ℂ fan h)] [IsLocallyNoetherian (gluedFanScheme ℂ fan h)]

/-- [source] CLS2011 [locator] Theorem 7.3.7.
[relation] every smooth projective toric variety with actual Picard group Z^2 is a projectivization O plus the ordered nonnegative twists over P^s.
[status] statement; unproved [scope] the conclusion includes s,r>=1, s+r=dim X, the original twisting transitions, the actual split sheaf and its dual-convention projectivization. -/
def classificationStatement
    (hLF : ∀ f : (gluedFanScheme ℂ fan h).functionFieldˣ, LocallyFiniteSupport (orderFunction f)) : Prop :=
  Smooth (gluedStructureMap ℂ fan h) →
  ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ fan h) →
  Nonempty (WeilDivisors.PicardGroup (gluedFanScheme ℂ fan h) hLF ≃+ Lattice 2) →
    ∃ (s r : ℕ) (a : Fin r → ℤ), SplitProjectiveRays.Admissible s r a ∧
      s + r = n ∧ topologicalKrullDim (gluedFanScheme ℂ fan h) = (s + r : WithBot ℕ∞) ∧
      ∃ (T : ∀ i : Fin r, ProjectiveLineBundles.Realization s (a i))
        (P : SheafProjectivization.Data (ProjectiveGeometry.projectiveSpace ℂ s)
          (ProjectiveGeometry.projectiveProjection ℂ s)
          (SplitProjectiveGeometry.splitSheaf s r a T) r),
        ∃ e : gluedFanScheme ℂ fan h ≅ P.projectiveBundle.total,
          e.hom ≫ P.projectiveBundle.projection ≫ ProjectiveGeometry.projectiveProjection ℂ s =
            gluedStructureMap ℂ fan h

/-- [source] CLS2011 [locator] the fan description concluding the proof of Theorem 7.3.7.
[relation] the original toric variety is also isomorphic to the actual displayed fan model of Example 7.3.5.
[status] statement; unproved [scope] this extra fan-model consequence is kept separate from the theorem's sheaf-projectivization conclusion. -/
def fanModelStatement
    (hLF : ∀ f : (gluedFanScheme ℂ fan h).functionFieldˣ, LocallyFiniteSupport (orderFunction f)) : Prop :=
  Smooth (gluedStructureMap ℂ fan h) →
  ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ fan h) →
  Nonempty (WeilDivisors.PicardGroup (gluedFanScheme ℂ fan h) hLF ≃+ Lattice 2) →
    ∃ (s r : ℕ) (a : Fin r → ℤ), SplitProjectiveRays.Admissible s r a ∧ s + r = n ∧
      ∃ B : SplitProjectiveGeometry.Realization s r a,
        ∃ e : gluedFanScheme ℂ fan h ≅ SplitProjectiveGeometry.space s r a B,
          e.hom ≫ gluedStructureMap ℂ B.totalFan.fan B.colimit = gluedStructureMap ℂ fan h

end Toric.FullBook.PicardRankTwoClassification
