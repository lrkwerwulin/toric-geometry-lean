module

public import Toric.FullBook.Cohomology
public import Toric.FullBook.CoherentSheaves
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Resolutions and rational singularities

These are the geometric definitions needed for CLS §11.1 and §11.4.
They use the actual smooth locus, the actual restriction of a morphism,
and the actual higher direct images of the structure module. A toric
fan-to-scheme comparison and the toric vanishing theorem remain separate.
-/

@[expose] public noncomputable section
namespace Toric.FullBook.ResolutionSingularities

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable {k : Type u} [Field k]
variable {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [LocallyOfFinitePresentation s]

/-- [source] CLS2011 [locator] Definition 11.1.1, singular locus.
[status] definition [scope] in characteristic zero, the complement of the
actual smooth locus of the structure morphism is the singular locus. -/
def singularLocus [CharZero k] : Set X := (s.smoothLocus : Set X)ᶜ

/-- [source] CLS2011 [locator] Definition 11.1.1(a)--(c).
[status] definition [scope] source and target are integral, the source is
smooth over the coefficient field, the actual morphism is proper, and
its restriction over the actual smooth locus is an isomorphism. -/
def IsResolution [CharZero k] {Y : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  IsIntegral X ∧ IsIntegral Y ∧ IsSeparated s ∧ QuasiCompact s ∧
    Smooth (f ≫ s) ∧ IsProper f ∧
    IsIso (morphismRestrict f s.smoothLocus)

/-- [source] CLS2011 [locator] Definition 11.4.1.
[status] definition [scope] normal integral variety, with vanishing of
every positive higher direct image of the actual structure module for
every resolution. No vanishing vector spaces are supplied as input. -/
def HasRationalSingularities [CharZero k] : Prop :=
  IsIntegral X ∧ CoherentSheaves.IsNormalScheme X ∧ IsSeparated s ∧ QuasiCompact s ∧
    ∀ (Y : Scheme.{u}) (f : Y ⟶ X), IsResolution s f →
      ∀ p : ℕ, 0 < p →
        IsZero (Cohomology.higherDirectImage f (SheafOfModules.unit Y.ringCatSheaf) p)

/-- [source] CLS2011 [locator] paragraph after Definition 11.4.1,
reference [179, Theorem 5.10].
[status] statement [scope] vanishing for one actual resolution implies
the definition requiring all resolutions, in characteristic zero. The
existence of that resolution remains an explicit hypothesis. -/
def oneResolutionCriterionStatement [CharZero k] : Prop :=
  IsIntegral X → CoherentSheaves.IsNormalScheme X →
    (∃ (Y : Scheme.{u}) (f : Y ⟶ X), IsResolution s f ∧
      ∀ p : ℕ, 0 < p →
        IsZero (Cohomology.higherDirectImage f (SheafOfModules.unit Y.ringCatSheaf) p)) →
    HasRationalSingularities s

end Toric.FullBook.ResolutionSingularities
