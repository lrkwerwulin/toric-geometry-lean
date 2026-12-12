module

public import Toric.FullBook.SplitBundleCones
public import Toric.FullBook.AlgebraicVectorBundles

/-! # The affine rank-r charts of a split toric bundle -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory AlgebraicGeometry

namespace Toric.FullBook.SplitBundleCharts

open ConeMorphismStatements

variable {n r : ℕ} (C : Cone n) (m : Fin r → Lattice n)
variable (hC : RationalPolyhedral C) (hE : RationalPolyhedral (SplitBundleCones.cone C m))

/-- [source] CLS2011 [locator] local projection in Exercise 7.3.3.
[relation] the actual affine scheme map induced by the integral block projection.
[status] construction [scope] source and target are the original dual-semigroup spectra. -/
def projection : coneScheme ℂ hE ⟶ coneScheme ℂ hC :=
  coneSchemeMorphism ℂ BlockLattice.projection hE hC (SplitBundleCones.projection_preserves C m)

/-- [source] CLS2011 [locator] the fiber coordinates of the bundle with section sheaf (7.3.1).
[relation] the i-th prescribed character as an actual regular function on the total-space chart.
[status] construction [scope] all r characters use the same epigraph coordinate ring. -/
def fiberSection (i : Fin r) : Γ(coneScheme ℂ hE, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ
    (dualSemigroup (SplitBundleCones.cone C m))))).inv.hom
      (chi (SplitBundleCones.fiberCharacter C m i))

/-- [source] CLS2011 [locator] affine rank-r trivializations in Exercise 7.3.3.
[relation] an actual relative affine-space isomorphism preserving the projection and every prescribed fiber character.
[status] structure definition [scope] rank r and all coordinate maps are fixed. -/
structure Trivialization where
  iso : coneScheme ℂ hE ≅ AlgebraicVectorBundles.Trivial (coneScheme ℂ hC) r
  over : iso.hom ≫ AlgebraicVectorBundles.trivialProjection (coneScheme ℂ hC) r =
    projection C m hC hE
  fiber : ∀ i : Fin r,
    iso.hom.appTop (AlgebraicVectorBundles.coordinate (coneScheme ℂ hC) i) = fiberSection C m hE i

/-- [source] CLS2011 [locator] the local geometric claim in Exercise 7.3.3.
[relation] the actual epigraph chart is the trivial affine rank-r bundle with its original coordinates.
[status] statement; unproved [scope] no unrelated local isomorphism is sufficient. -/
def trivializationStatement : Prop := Nonempty (Trivialization C m hC hE)

end Toric.FullBook.SplitBundleCharts
