module

public import Toric.FullBook.GITSectionRing
public import Toric.FullBook.ProjectiveGeometry

/-!
# The GIT quotient as a concrete Proj scheme

The source ring is the constructed external direct sum of semi-invariant
polynomials. The natural map lands in the spectrum of its actual invariant
coordinate algebra. Categorical and geometric quotient maps on the
semistable/stable opens remain separate geometric comparisons.
-/

@[expose] public noncomputable section
namespace Toric.FullBook.GITProj

open AlgebraicGeometry CategoryTheory GITSectionRing DiagonalGIT
universe u
variable {A : Type u} [AddCommGroup A] {r : ℕ}

/-- [source] CLS2011 [locator] Definition 14.1.11.
[status] definition [scope] the actual Proj scheme of the constructed R_chi. -/
def quotient (δ : (Fin r → ℤ) →+ A) (χ : A) : Scheme := Proj (grading δ χ)

/-- [source] CLS2011 [locator] Proposition 14.1.12(a).
[status] definition [scope] spectrum of the actual degree-zero invariant algebra. -/
def affineQuotient (δ : (Fin r → ℤ) →+ A) (χ : A) : Scheme :=
  Spec (CommRingCat.of (zeroAlgebra δ χ))

/-- [source] CLS2011 [locator] Proposition 14.1.12(a).
[status] definition [scope] the canonical Proj map composed with the proved
degree-zero algebra identification; no arbitrary morphism is supplied. -/
def structureMap (δ : (Fin r → ℤ) →+ A) (χ : A) : quotient δ χ ⟶ affineQuotient δ χ :=
  Proj.toSpecZero (grading δ χ) ≫
    Spec.map (CommRingCat.ofHom (zeroPieceEquiv δ χ).toRingHom)

/-- [source] CLS2011 [locator] Proposition 14.1.12(a).
[status] statement [scope] projectivity in the closed-immersion-over-affine-base
sense, not just properness. All algebraic-group presentation hypotheses remain explicit. -/
def projectivityStatement [AddGroup.FG A] (δ : (Fin r → ℤ) →+ A) (χ : A) : Prop :=
  Function.Surjective δ →
    ProjectiveGeometry.IsProjectiveOverAffine (zeroAlgebra δ χ) (structureMap δ χ)

/-- [source] CLS2011 [locator] Proposition 14.1.12(b).
[status] statement [scope] nonemptiness of the actual Proj scheme iff
the actual polynomial semistable locus has a complex point. -/
def nonemptyStatement [AddGroup.FG A] (δ : (Fin r → ℤ) →+ A) (χ : A) : Prop :=
  Function.Surjective δ →
    (Nonempty (quotient δ χ) ↔ (semistableLocus δ χ).Nonempty)

/-- [source] CLS2011 [locator] §14.1; Stacks constructions, Proj standard opens.
[status] definition [scope] the actual open D_+(F) for a positive-degree section. -/
def sectionOpen (δ : (Fin r → ℤ) →+ A) (χ : A) (d : ℕ)
    (F : semiInvariantModule δ χ d) : (quotient δ χ).Opens :=
  Proj.basicOpen (grading δ χ) (homogeneousSection δ χ d F)

/-- [source] CLS2011 [locator] §14.1; Stacks constructions, Proj standard opens.
[status] definition [scope] actual degree-zero homogeneous localization at F. -/
abbrev sectionLocalization (δ : (Fin r → ℤ) →+ A) (χ : A) (d : ℕ)
    (F : semiInvariantModule δ χ d) :=
  HomogeneousLocalization.Away (grading δ χ) (homogeneousSection δ χ d F)

/-- [source] CLS2011 [locator] §14.1; Stacks constructions, Proj standard opens.
[status] proved construction [scope] the canonical affine-chart isomorphism,
using Mathlib's actual structure sheaf and homogeneous localization. -/
def sectionOpenIsoSpec (δ : (Fin r → ℤ) →+ A) (χ : A) (d : ℕ)
    (hd : 0 < d) (F : semiInvariantModule δ χ d) :
    (sectionOpen δ χ d F).toScheme ≅ Spec (CommRingCat.of (sectionLocalization δ χ d F)) :=
  Proj.basicOpenIsoSpec (grading δ χ) _ ⟨F, rfl⟩ hd

end Toric.FullBook.GITProj
