module

public import Toric.FullBook.ScrollPolytopes
public import Toric.FullBook.HirzebruchBundles

/-! # The split-projective-bundle realization of a higher-dimensional scroll -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry

namespace Toric.FullBook.ScrollBundles

variable (r : ℕ) (d : Fin (r + 1) → ℕ)

/-- [source] CLS2011 [locator] S_(d_0,...,d_r) in Exercise 7.3.7.
[relation] the actual Proj scheme of the original truncated-prism polyhedron.
[status] construction [scope] independent of the desired projective-bundle isomorphism. -/
abbrev space := PolyhedronConeAlgebra.space (ScrollPolytopes.presentation r d)

/-- [source] CLS2011 [locator] the complex structure of the scroll.
[relation] the actual polyhedron Proj map followed by the coefficient-field structure of its recession spectrum.
[status] construction [scope] this map must be preserved by all geometric comparisons. -/
def structureMap : space r d ⟶ Spec (CommRingCat.of ℂ) :=
  PolyhedronConeAlgebra.projection (ScrollPolytopes.presentation r d) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ
      (PolyhedronConeAlgebra.RecessionRing (ScrollPolytopes.presentation r d))))

/-- [source] CLS2011 [locator] S_d=P(direct sum O(d_i)), Exercise 7.3.7(b).
[relation] the original scroll is identified with the actual projectivization of the original positive-degree twisting sheaves on P^1.
[status] structure definition [scope] the book's dual-section-sheaf convention is inherited from SheafProjectivization.Data. -/
structure Realization where
  twists : ∀ i, ProjectiveLineBundles.Realization 1 (d i : ℤ)
  bundle : SheafProjectivization.Data (ProjectiveLineBundleData.Base 1)
    (ProjectiveGeometry.projectiveProjection ℂ 1)
    (ProjectiveTwistSums.sheaf 1 (r + 1) (fun i => (d i : ℤ)) twists) r
  iso : space r d ≅ bundle.projectiveBundle.total
  over_complex : iso.hom ≫ bundle.projectiveBundle.projection ≫
    ProjectiveGeometry.projectiveProjection ℂ 1 = structureMap r d

/-- [source] CLS2011 [locator] Exercise 7.3.7(b).
[relation] the actual scroll admits the specified split projective-bundle realization.
[status] statement; unproved [scope] includes r=0, a rational normal curve, without forcing positive fiber dimension. -/
def realizationStatement : Prop := ScrollPolytopes.Admissible r d → Nonempty (Realization r d)

/-- [source] CLS2011 [locator] the bundle projection in Exercise 7.3.7(e).
[relation] the actual map from the original polytope Proj to P^1 through its specified bundle isomorphism.
[status] construction [scope] its fibers are the actual scheme pullbacks below. -/
def projection (B : Realization r d) : space r d ⟶ ProjectiveLineBundleData.Base 1 :=
  B.iso.hom ≫ B.bundle.projectiveBundle.projection

/-- [source] CLS2011 [locator] smoothness of S_d, Exercise 7.3.7(c).
[relation] geometric smoothness, projectivity and dimension of the original scroll Proj scheme.
[status] statement; unproved [scope] all three refer to the independently constructed original structure map. -/
def geometricPropertiesStatement : Prop := ScrollPolytopes.Admissible r d →
  Smooth (structureMap r d) ∧ ProjectiveGeometry.IsProjectiveOverAffine ℂ (structureMap r d) ∧
    topologicalKrullDim (space r d) = (1 + r : WithBot ℕ∞)

/-- [source] CLS2011 [locator] the two-degree scroll is H_(b-a), introduction to Exercise 7.3.7.
[relation] the original scroll Proj and Hirzebruch fan model are isomorphic over the same P^1 base.
[status] statement; unproved [scope] includes a=b, giving the degree-zero Hirzebruch surface. -/
def hirzebruchStatement (a b : ℕ) : Prop := 0 < a → a ≤ b →
  ∃ (B : Realization 1 ![a, b])
    (H : SplitProjectiveGeometry.Realization 1 1 (HirzebruchBundles.twists ((b : ℤ) - (a : ℤ))))
    (e : space 1 ![a, b] ≅ SplitProjectiveGeometry.space 1 1 (HirzebruchBundles.twists ((b : ℤ) - (a : ℤ))) H),
      e.hom ≫ SplitProjectiveGeometry.projection 1 1 (HirzebruchBundles.twists ((b : ℤ) - (a : ℤ))) H =
        projection 1 ![a, b] B

end Toric.FullBook.ScrollBundles
