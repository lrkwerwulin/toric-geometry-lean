module

public import Toric.FullBook.AlgebraicVectorBundles
public import Toric.FullBook.LineBundlePicard
public import Toric.FullBook.WeilDivisors

/-!
# CLS 6.0.18 and 6.0.20: geometric line-bundle total spaces

The total space is an actual scheme with affine-space frames. Its section
sheaf carries the frame-induced linear structure. These existence and
comparison propositions do not construct the requested bundles by assumption.
Stacks uses V(E) = Spec Sym(E), contravariantly in E; that convention is not
silently identified with the covariant section-sheaf convention used here.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry Opposite

namespace Toric.FullBook.LineBundleTotalSpaces

open AlgebraicVectorBundles

variable (X : Scheme)

/-- [source] CLS2011 [locator] Theorems 6.0.18, 6.0.20(b), the phrase "sheaf of sections".
[relation] a module sheaf is realized by an actual rank-r geometric bundle and its frame-induced section sheaf.
[status] definition [scope] quantifies over actual opens, transition matrices, schemes and local trivializations; the isomorphism is an isomorphism of module sheaves. -/
def HasSectionBundle (F : X.Modules) (r : ℕ) : Prop :=
  ∃ (I : Type) (D : TransitionMatrices.Data X I r) (B : Bundle X D)
    (S : SectionSheaf X D B), Nonempty (F ≅ S.moduleSheaf)

/-- [source] CLS2011; StacksProject [locator] discussion after 6.0.13 and Proposition 6.0.17; constructions.tex, section-vector-bundle.
[relation] finite locally free module sheaves are precisely the sheaves of sections of finite-rank bundles in the fixed section convention.
[status] statement; unproved [scope] this is a geometric existence and converse target, not a claim that the Stacks V(E) convention has the same variance. -/
def locallyFreeRealizationStatement (F : X.Modules) (r : ℕ) : Prop :=
  SheafFoundations.LocallyFreeRank X F r ↔ HasSectionBundle X F r

/-- [source] CLS2011 [locator] uniqueness of the line bundle after Theorem 6.0.20.
[relation] every given isomorphism of section module sheaves is induced by an actual total-space isomorphism over X.
[status] statement; unproved [scope] the formula on every open fixes the induced map on sections, including its linear structure; the two bundles may use different covers. -/
def sectionSheafIsoRealizationStatement {I J : Type} {r : ℕ}
    (D : TransitionMatrices.Data X I r) (E : TransitionMatrices.Data X J r)
    (B : Bundle X D) (C : Bundle X E)
    (S : SectionSheaf X D B) (T : SectionSheaf X E C) : Prop :=
  ∀ e : S.moduleSheaf ≅ T.moduleSheaf,
    ∃ f : Over.mk B.projection ≅ Over.mk C.projection,
      ∀ (U : X.Opens) (s : Γ(S.moduleSheaf, U)),
        S.toSections.hom.app (op U) s ≫ f.hom =
          T.toSections.hom.app (op U) (e.hom.app U s)

variable [IsIntegral X]

/-- [source] CLS2011 [locator] Theorem 6.0.18.
[relation] the actual Cartier divisor sheaf is the module sheaf of sections of a geometric line bundle.
[status] statement; unproved [scope] retains normality of the base from the source and uses the existing actual Cartier sheaf. -/
def cartierTotalSpaceStatement (D : CartierDivisorStatements.CartierDivisor X) : Prop :=
  WeilDivisors.IsNormal X → HasSectionBundle X (CartierSheafStatements.cartierSheaf X D) 1

/-- [source] CLS2011 [locator] Theorem 6.0.20(b).
[relation] an invertible module sheaf on a normal integral base is realized by a geometric line bundle.
[status] statement; unproved [scope] invertible means locally free of rank one; the separate comparison with the downloaded slice-site definition remains explicit. -/
def invertibleTotalSpaceStatement (F : X.Modules) : Prop :=
  WeilDivisors.IsNormal X → SheafFoundations.Invertible X F → HasSectionBundle X F 1

end Toric.FullBook.LineBundleTotalSpaces
