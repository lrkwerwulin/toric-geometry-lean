module

public import Toric.FullBook.SplitProjectiveFans
public import Toric.FullBook.ProjectiveCoxPresentation
public import Toric.FullBook.ProjectiveLineBundles
public import Toric.FullBook.FiniteSheafSums
public import Toric.FullBook.SheafProjectivization
public import Toric.FullBook.FanMorphisms
public import Toric.FullBook.WeilDivisors
public import Mathlib.Topology.KrullDimension

/-! # The split projective bundle, its prescribed fan and Picard group -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements
open Toric.PrincipalDivisorStatements

namespace Toric.FullBook.SplitProjectiveGeometry

variable (s r : ℕ) (a : Fin r → ℤ)

/-- [source] CLS2011 [locator] O plus O(a_1) plus ... plus O(a_r) in Example 7.3.5.
[relation] the zeroth summand is the actual structure-module sheaf and the others are the specified projective twisting sheaves.
[status] construction [scope] each twisting realization retains its exact coordinate transitions. -/
def summand (T : ∀ i : Fin r, ProjectiveLineBundles.Realization s (a i))
    (i : Fin (r + 1)) : (ProjectiveGeometry.projectiveSpace ℂ s).Modules :=
  Fin.cases (SheafOfModules.unit (ProjectiveGeometry.projectiveSpace ℂ s).ringCatSheaf)
    (fun j => (T j).sections.moduleSheaf) i

/-- [source] CLS2011 [locator] the sheaf E of Example 7.3.5.
[relation] the actual finite categorical direct sum of the original summands.
[status] construction [scope] the first summand is literally O, not an unspecified trivial line bundle. -/
def splitSheaf (T : ∀ i : Fin r, ProjectiveLineBundles.Realization s (a i)) :
    (ProjectiveGeometry.projectiveSpace ℂ s).Modules :=
  FiniteSheafSums.directSum _ (summand s r a T)

/-- [source] CLS2011 [locator] Example 7.3.5, X_E=P(E) with its projection.
[relation] the exact fan scheme is identified over P^s with the projectivization of the specified split sheaf.
[status] structure definition [scope] the projection is the toric morphism from the original integral block projection; the projectivization uses the dual-section-sheaf convention. -/
structure Realization where
  totalFan : SplitProjectiveFans.Data s r a
  base : ProjectiveCoxPresentation.Data s
  colimit : HasColimit (chartDiagram ℂ totalFan.fan)
  projectionChoice : FanMorphisms.Choice totalFan.fan base.fan BlockLattice.projection
  projectionCompatible : FanMorphisms.ChartsCompatible totalFan.fan base.fan
    BlockLattice.projection projectionChoice base.colimit
  twists : ∀ i : Fin r, ProjectiveLineBundles.Realization s (a i)
  model : SheafProjectivization.Data (ProjectiveGeometry.projectiveSpace ℂ s)
    (ProjectiveGeometry.projectiveProjection ℂ s) (splitSheaf s r a twists) r
  spaceIso : gluedFanScheme ℂ totalFan.fan colimit ≅ model.projectiveBundle.total
  over : spaceIso.hom ≫ model.projectiveBundle.projection =
    FanMorphisms.morphism totalFan.fan base.fan BlockLattice.projection
      projectionChoice base.colimit projectionCompatible colimit ≫ base.spaceIso.hom

/-- [source] CLS2011 [locator] Example 7.3.5, the split projective bundle and its fan.
[relation] admissible integers produce all the specified geometric and combinatorial data.
[status] statement; unproved [scope] no fan, twisting sheaf or projectivization existence is assumed by the input. -/
def existenceStatement : Prop := SplitProjectiveRays.Admissible s r a →
  Nonempty (Realization s r a)

variable (B : Realization s r a)

/-- [source] CLS2011 [locator] Example 7.3.5, the toric split projective bundle.
[relation] its actual glued scheme, with the specified fan rather than an arbitrary variety.
[status] construction [scope] the spaceIso in B identifies this with P(E). -/
abbrev space := gluedFanScheme ℂ B.totalFan.fan B.colimit

/-- [source] CLS2011 [locator] Example 7.3.5, projection to P^s.
[relation] the actual block-lattice toric map followed by the fixed projective-space identification.
[status] construction [scope] the defining over equation identifies this with the bundle projection. -/
def projection : space s r a B ⟶ ProjectiveGeometry.projectiveSpace ℂ s :=
  FanMorphisms.morphism B.totalFan.fan B.base.fan BlockLattice.projection
    B.projectionChoice B.base.colimit B.projectionCompatible B.colimit ≫ B.base.spaceIso.hom

/-- [source] CLS2011 [locator] Example 7.3.5, smooth projective variety of dimension s+r.
[relation] scheme smoothness, actual projectivity and topological Krull dimension of the fixed fan scheme.
[status] statement; unproved [scope] these are geometric conclusions, not just combinatorial predicates. -/
def geometricPropertiesStatement : Prop := SplitProjectiveRays.Admissible s r a →
  Smooth (gluedStructureMap ℂ B.totalFan.fan B.colimit) ∧
  ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ B.totalFan.fan B.colimit) ∧
  topologicalKrullDim (space s r a B) = (s + r : WithBot ℕ∞)

variable [IsIntegral (space s r a B)] [IsLocallyNoetherian (space s r a B)]

/-- [source] CLS2011 [locator] Pic(P(E))=Z^2 in Example 7.3.5 and Exercise 7.3.5.
[relation] an additive-group equivalence from the actual divisor Picard group to the rank-two free lattice.
[status] statement; unproved [scope] principal divisor local finiteness is explicit; no numerical ray count alone replaces this comparison. -/
def picardStatement
    (hLF : ∀ f : (space s r a B).functionFieldˣ, LocallyFiniteSupport (orderFunction f)) : Prop :=
  SplitProjectiveRays.Admissible s r a →
    Nonempty (WeilDivisors.PicardGroup (space s r a B) hLF ≃+ Lattice 2)

end Toric.FullBook.SplitProjectiveGeometry
