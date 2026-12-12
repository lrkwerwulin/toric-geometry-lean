module

public import Toric.FullBook.AlgebraicVectorBundles
public import Toric.FullBook.FiniteSheafSums
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-! # Finite sums of geometric line bundles as actual products over the base -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.GeometricBundleSums

variable (X : Scheme)

/-- [source] CLS2011 [locator] line summands in the decomposition assertion after (7.3.1).
[relation] an actual rank-one geometric bundle with its actual invertible section sheaf.
[status] structure definition [scope] keeps all frames and the geometric identification of regular sections, not only an abstract line module. -/
structure LineData where
  index : Type
  transitions : TransitionMatrices.Data X index 1
  bundle : AlgebraicVectorBundles.Bundle X transitions
  sections : AlgebraicVectorBundles.SectionSheaf X transitions bundle
  invertible : SheafFoundations.Invertible X sections.moduleSheaf

variable {r : ℕ} (L : Fin r → LineData X)

/-- [source] CLS2011; Stacks constructions [locator] finite direct sum of line bundles after (7.3.1); definition-vector-bundle.
[relation] the actual finite diagram of original line-bundle projections in the category of schemes over X.
[status] construction [scope] all summands are retained, including their projections. -/
def diagram : Discrete (Fin r) ⥤ Over X :=
  Discrete.functor (fun i => Over.mk (L i).bundle.projection)

/-- [source] CLS2011 [locator] the geometric direct sum in the decomposition assertion after (7.3.1).
[relation] the actual finite product of the original line-bundle total spaces OVER X.
[status] construction [scope] for vector bundles finite product over the base is their geometric direct sum; the empty family gives the zero bundle over X. -/
def sumOver : Over X := limit (diagram X L)

/-- [source] CLS2011 [locator] component projections of the direct sum after (7.3.1).
[relation] the actual canonical morphism from the geometric sum to its ith original line total space.
[status] construction [scope] comes from the scheme limit, not a set-level fiber product. -/
def component (i : Fin r) : (sumOver X L).left ⟶ (L i).bundle.total :=
  (limit.π (diagram X L) ⟨i⟩).left

/-- [source] CLS2011 [locator] component projection over the original base.
[relation] each sum projection preserves the original map to X.
[status] proved [scope] exact scheme triangle inherited from the over-category limit. -/
theorem component_over (i : Fin r) :
    component X L i ≫ (L i).bundle.projection = (sumOver X L).hom :=
  (limit.π (diagram X L) ⟨i⟩).w

/-- [source] CLS2011 [locator] regular sections of a finite direct sum of line bundles.
[relation] an actual section of the geometric sum over an open U.
[status] construction [scope] regularity and the base triangle are both enforced by the over-category. -/
abbrev Sections (U : X.Opens) := Over.mk U.ι ⟶ sumOver X L

/-- [source] CLS2011 [locator] sections of the sum in the toric-bundle decomposition paragraph.
[relation] a regular section yields its actual line-bundle component sections.
[status] construction [scope] the canonical scheme limit projections are used. -/
def toComponents {U : X.Opens} (s : Sections X L U) :
    ∀ i, AlgebraicVectorBundles.Sections X (L i).bundle U :=
  fun i => s ≫ limit.π (diagram X L) ⟨i⟩

/-- [source] CLS2011 [locator] finite direct sums of line-bundle sections.
[relation] the original tuple of regular component sections determines its actual geometric-sum section by the scheme limit universal property.
[status] construction [scope] retains every component and its original base triangle. -/
def fromComponents {U : X.Opens}
    (s : ∀ i, AlgebraicVectorBundles.Sections X (L i).bundle U) : Sections X L U :=
  limit.lift (diagram X L) (Fan.mk (Over.mk U.ι) s)

/-- [source] CLS2011 [locator] componentwise description of a direct-sum section.
[relation] recovering each component of the constructed sum section gives the original component section.
[status] proved [scope] actual regular section equality. -/
theorem fromComponents_component {U : X.Opens}
    (s : ∀ i, AlgebraicVectorBundles.Sections X (L i).bundle U) (i : Fin r) :
    toComponents X L (fromComponents X L s) i = s i := by
  simp [toComponents, fromComponents, diagram]

/-- [source] CLS2011 [locator] uniqueness of a regular section of the finite direct sum.
[relation] reconstructing a sum section from its original components returns that section.
[status] proved [scope] follows from the actual scheme limit, not a pointwise injectivity premise. -/
theorem fromComponents_toComponents {U : X.Opens} (s : Sections X L U) :
    fromComponents X L (toComponents X L s) = s := by
  apply limit.hom_ext
  intro i
  cases i
  simp [fromComponents, toComponents, diagram]

end Toric.FullBook.GeometricBundleSums
