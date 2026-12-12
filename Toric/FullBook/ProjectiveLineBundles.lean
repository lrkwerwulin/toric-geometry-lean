module

public import Toric.FullBook.ProjectiveLineBundleData
public import Toric.FullBook.CoherentSheaves
public import Toric.CartierTensorStatements
public import Toric.FullBook.SheafFoundations

/-!
# Projective tautological bundles and hyperplane sheaves

The twisting transition data are constructed in ProjectiveLineBundleData.
Existence of their geometric realizations is stated separately here. In
particular no choice is made from an unproved existence assertion. The
hyperplane condition fixes the actual local equations x_a/x_i, so a merely
arbitrary invertible sheaf cannot serve as O(1).
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace Toric.FullBook.ProjectiveLineBundles

open ProjectiveLineBundleData AlgebraicVectorBundles

variable (n : ℕ)

/-- [source] CLS2011 [locator] Examples 6.0.19 and 6.0.21.
[relation] an actual geometric realization of the specified twisting transitions together with its frame-induced section module sheaf.
[status] structure definition [scope] the integer d fixes g_ij=(x_j/x_i)^d, including the tautological case d=-1. -/
structure Realization (d : ℤ) where
  bundle : Bundle (Base n) (twistingData n d)
  sections : SectionSheaf (Base n) (twistingData n d) bundle

/-- [source] CLS2011 [locator] Proposition 6.0.16 applied to the transition functions in Examples 6.0.19 and 6.0.21.
[relation] the actual twisting data have a geometric bundle and the corresponding section module sheaf.
[status] statement; unproved [scope] none of these realizations is silently installed as a chosen object. -/
def realizationExistsStatement (d : ℤ) : Prop := Nonempty (Realization n d)

/-- [source] CLS2011 [locator] Example 6.0.19, the tautological bundle inside projective space times affine space.
[relation] a genuine closed immersion over P^n with the prescribed tautological coordinates in every standard chart.
[status] statement; unproved [scope] y_j=(x_j/x_i)y_i fixes the incidence equations and the inclusion, not only an abstract bundle isomorphism. -/
def tautologicalEmbeddingStatement (R : Realization n (-1)) : Prop :=
  ∃ e : R.bundle.total ⟶ AffineSpace (Fin (n + 1)) (Base n),
    IsClosedImmersion e ∧ e ≫ (AffineSpace (Fin (n + 1)) (Base n) ↘ Base n) =
      R.bundle.projection ∧
    ∀ (i j : Fin (n + 1)),
      (((R.bundle.projection ⁻¹ᵁ chart n i).ι ≫ e).appTop (AffineSpace.coord (Base n) j)) =
        overlapCoefficient (Base n) R.bundle.projection (chart n i)
          (ratioOn n (chart n i) j i le_rfl) *
            (show Γ(chartDomain (Base n) R.bundle.projection (chart n i), ⊤) from
              (R.bundle.frame i).hom.appTop (coordinate (chart n i).toScheme (0 : Fin 1)))

/-- [source] CLS2011 [locator] Example 6.0.21 and the duality discussion before it.
[relation] actual sheaf duality reverses the twisting exponent.
[status] statement; unproved [scope] uses the constructed internal-Hom sheaf; for d=1 its dual is the sheaf of sections of the tautological bundle. -/
def dualTwistingStatement (d : ℤ) (R : Realization n d) (S : Realization n (-d)) : Prop :=
  Nonempty (CoherentSheaves.dualSheaf (Base n) R.sections.moduleSheaf ≅ S.sections.moduleSheaf)

/-- [source] CLS2011 [locator] tensor products and equation (6.0.3), specialized to projective twisting sheaves.
[relation] actual sheaf tensor product adds the twisting exponents.
[status] statement; unproved [scope] the tensor sheaf is the sheafification construction already used for Cartier sheaves. -/
def tensorTwistingStatement (d e : ℤ) (R : Realization n d) (S : Realization n e)
    (T : Realization n (d + e)) : Prop :=
  Nonempty (CartierTensorStatements.tensorSheaf (Base n)
    R.sections.moduleSheaf S.sections.moduleSheaf ≅ T.sections.moduleSheaf)

section Hyperplane

variable [IsIntegral (Base n)]

/-- [source] CLS2011 [locator] Example 6.0.21, local equations of the coordinate hyperplane divisor D_a.
[relation] the actual Cartier divisor is represented on U_i by the rational image of x_a/x_i.
[status] definition [scope] rational values are compared through the actual stalk-to-function-field map on every point; zero or unrelated local equations cannot be substituted. -/
def IsCoordinateHyperplane (a : Fin (n + 1))
    (D : CartierDivisorStatements.CartierDivisor (Base n)) : Prop :=
  ∀ i : Fin (n + 1), ∃ f : (Base n).functionFieldˣ,
    CartierDivisorStatements.RepresentsOn (Base n) D (chart n i) f ∧
    ∀ (x : Base n) (hx : x ∈ chart n i),
      algebraMap ((Base n).presheaf.stalk x) (Base n).functionField
        ((Base n).presheaf.germ (chart n i) x hx (ratioOn n (chart n i) a i le_rfl)) =
          (f : (Base n).functionField)

/-- [source] CLS2011 [locator] Example 6.0.21, coordinate hyperplane Cartier divisor.
[relation] a Cartier divisor with the exact stated local rational equations exists.
[status] statement; unproved [scope] explicit integral-base instance; no arbitrary divisor is designated as the hyperplane. -/
def hyperplaneExistsStatement (a : Fin (n + 1)) : Prop :=
  ∃ D : CartierDivisorStatements.CartierDivisor (Base n), IsCoordinateHyperplane n a D

/-- [source] CLS2011 [locator] Example 6.0.21.
[relation] the actual coordinate hyperplane sheaf is O(1), with its specified inverse tautological transitions.
[status] statement; unproved [scope] the divisor has the exact local equations x_a/x_i and the bundle has g_ij=x_j/x_i. -/
def hyperplaneSheafStatement (a : Fin (n + 1))
    (D : CartierDivisorStatements.CartierDivisor (Base n)) (R : Realization n 1) : Prop :=
  IsCoordinateHyperplane n a D →
    Nonempty (CartierSheafStatements.cartierSheaf (Base n) D ≅ R.sections.moduleSheaf)

/-- [source] CLS2011 [locator] Example 6.0.27, O_X(1) for a specified projective embedding.
[relation] the actual module-sheaf pullback of the hyperplane Cartier sheaf along the chosen morphism.
[status] construction [scope] the embedding and the hyperplane divisor are parameters, so different embeddings are not silently identified. -/
def projectiveRestriction {X : Scheme} (i : X ⟶ Base n)
    (D : CartierDivisorStatements.CartierDivisor (Base n)) : X.Modules :=
  (Scheme.Modules.pullback i).obj (CartierSheafStatements.cartierSheaf (Base n) D)

/-- [source] CLS2011 [locator] Example 6.0.27.
[relation] the hyperplane pullback along a projective closed immersion is an invertible sheaf on X.
[status] statement; unproved [scope] the coordinate hyperplane condition and the chosen closed immersion are explicit. -/
def projectiveRestrictionInvertibleStatement {X : Scheme} (i : X ⟶ Base n)
    (a : Fin (n + 1)) (D : CartierDivisorStatements.CartierDivisor (Base n)) : Prop :=
  IsClosedImmersion i → IsCoordinateHyperplane n a D →
    SheafFoundations.Invertible X (projectiveRestriction n i D)

end Hyperplane
end Toric.FullBook.ProjectiveLineBundles
