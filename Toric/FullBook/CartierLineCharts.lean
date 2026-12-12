module

public import Toric.FullBook.CartierLineCones
public import Toric.FullBook.AlgebraicVectorBundles

/-! # The prescribed affine line-bundle charts of CLS 7.3.1 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory AlgebraicGeometry

namespace Toric.FullBook.CartierLineCharts

open ConeMorphismStatements

variable {n : ℕ} (C : Cone n) (m : Lattice n)
variable (hC : RationalPolyhedral C) (hE : RationalPolyhedral (CartierLineCones.cone C m))

/-- [source] CLS2011 [locator] U_(tilde sigma) to U_sigma, proof of Proposition 7.3.1.
[relation] the actual affine scheme morphism induced by the original lattice projection.
[status] construction [scope] source and target are the precise dual-semigroup spectra. -/
def projection : coneScheme ℂ hE ⟶ coneScheme ℂ hC :=
  ConeMorphismStatements.coneSchemeMorphism ℂ ExtendedLattice.projection hE hC
    (CartierLineCones.projection_preserves C m)

/-- [source] CLS2011 [locator] chi^(-m_sigma,1), proof of Proposition 7.3.1.
[relation] the specified monomial as an actual global regular function on the epigraph-cone chart.
[status] construction [scope] uses the inverse of the canonical Gamma-Spec isomorphism. -/
def fiberSection : Γ(coneScheme ℂ hE, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ
    (dualSemigroup (CartierLineCones.cone C m))))).inv.hom
      (chi (CartierLineCones.fiberCharacter C m))

/-- [source] CLS2011 [locator] U_(tilde sigma) is U_sigma times C in Proposition 7.3.1.
[relation] an actual affine-space isomorphism over the original base chart with the prescribed fiber coordinate.
[status] structure definition [scope] both the projection and the chi^(-m_sigma,1) coordinate are fixed. -/
structure Trivialization where
  iso : coneScheme ℂ hE ≅ AlgebraicVectorBundles.Trivial (coneScheme ℂ hC) 1
  over : iso.hom ≫ AlgebraicVectorBundles.trivialProjection (coneScheme ℂ hC) 1 =
    projection C m hC hE
  fiber : iso.hom.appTop (AlgebraicVectorBundles.coordinate (coneScheme ℂ hC) (0 : Fin 1)) =
    fiberSection C m hE

/-- [source] CLS2011 [locator] Proposition 7.3.1 and Exercise 7.3.1, local trivialization.
[relation] the precise epigraph-cone chart is the trivial line over the original affine chart.
[status] statement; unproved [scope] the isomorphism must preserve the specified projection and fiber character. -/
def trivializationStatement : Prop := Nonempty (Trivialization C m hC hE)

end Toric.FullBook.CartierLineCharts
