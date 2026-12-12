module

public import Toric.FullBook.ProjectiveBundleFrames
public import Toric.FullBook.CoherentSheaves
public import Toric.CartierTensorStatements

/-! # The dual convention and statements for projectivizing a locally free sheaf -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.SheafProjectivization

variable (X : Scheme) (b : X ⟶ Spec (CommRingCat.of ℂ))

/-- [source] CLS2011 [locator] the trivial vector bundle in Example 7.0.7.
[relation] the actual one-chart identity GL cocycle of rank n+1.
[status] construction [scope] the open is all of X and the matrices have actual regular-function entries. -/
def trivialTransitions (n : ℕ) : TransitionMatrices.Data X Unit (n + 1) where
  opens _ := ⊤
  cover _ := ⟨(), by simp⟩
  transition _ _ := 1
  diagonal _ := rfl
  inverse _ _ := by simp
  cocycle _ _ _ := by simp

/-- [source] CLS2011 [locator] Example 7.0.7, with a fixed basis of W.
[relation] the identity cocycle has the actual product X times P^n as its projective-bundle realization.
[status] statement; unproved [scope] the product and both projection maps are already constructed; a basis-free W comparison remains separate. -/
def trivialBundleStatement (n : ℕ) : Prop :=
  ∃ B : ProjectiveBundleFrames.Bundle X b (trivialTransitions X n),
    ∃ e : B.total ≅ RelativeProjectiveSpace.space X b n,
      e.hom ≫ RelativeProjectiveSpace.projection X b n = B.projection

/-- [source] CLS2011 [locator] P(E)=P(V_E dual), equation (7.0.3).
[relation] a locally free sheaf is projectivized by the actual geometric bundle whose section sheaf is the dual of E.
[status] structure definition [scope] preserves the book's dual convention, actual GL transitions, and actual projective total space. -/
structure Data (F : X.Modules) (n : ℕ) where
  locallyFree : SheafFoundations.LocallyFreeRank X F (n + 1)
  index : Type
  transitions : TransitionMatrices.Data X index (n + 1)
  vectorBundle : AlgebraicVectorBundles.Bundle X transitions
  sections : AlgebraicVectorBundles.SectionSheaf X transitions vectorBundle
  dualIso : sections.moduleSheaf ≅ CoherentSheaves.dualSheaf X F
  projectiveBundle : ProjectiveBundleFrames.Bundle X b transitions

/-- [source] CLS2011 [locator] construction (7.0.3) for locally free sheaves.
[relation] every positive finite-rank locally free sheaf admits the specified dual-bundle projectivization.
[status] statement; unproved [scope] geometric bundles and projective transition data are conclusions. -/
def existenceStatement (F : X.Modules) (n : ℕ) : Prop :=
  SheafFoundations.LocallyFreeRank X F (n + 1) → Nonempty (Data X b F n)

/-- [source] CLS2011 [locator] Lemma 7.0.8(a).
[relation] the actual projection P(L) to X is an isomorphism for a line bundle.
[status] statement; unproved [scope] the locally free rank-one condition belongs to the input realization. -/
def lineProjectionStatement (F : X.Modules) (P : Data X b F 0) : Prop :=
  IsIso P.projectiveBundle.projection

/-- [source] CLS2011 [locator] Lemma 7.0.8(b).
[relation] tensoring E with a line bundle does not change the actual projectivization over X.
[status] statement; unproved [scope] uses the actual tensor sheaf and an isomorphism in the category over X. -/
def twistInvariantStatement (F L : X.Modules) (n : ℕ) : Prop :=
  SheafFoundations.Invertible X L →
    ∀ (P : Data X b F n) (Q : Data X b (CartierTensorStatements.tensorSheaf X F L) n),
      Nonempty (Over.mk P.projectiveBundle.projection ≅ Over.mk Q.projectiveBundle.projection)

/-- [source] CLS2011 [locator] the embedding consequence of Lemma 7.0.8(c).
[relation] a surjection admits a closed embedding of the corresponding projectivizations in the contravariant direction.
[status] statement; unproved [scope] this is only an existence consequence; the natural induced-map construction and its functoriality remain separate tasks. -/
def surjectionEmbeddingExistenceStatement (F G : X.Modules) (α : F ⟶ G) (n m : ℕ)
    (P : Data X b F n) (Q : Data X b G m) : Prop :=
  Epi α → ∃ i : Q.projectiveBundle.total ⟶ P.projectiveBundle.total,
    IsClosedImmersion i ∧ i ≫ P.projectiveBundle.projection = Q.projectiveBundle.projection

/-- [source] CLS2011 [locator] projectivity of projective bundles, section 7.0.
[relation] a sheaf projectivization is projective over the specified complex base scheme.
[status] statement; unproved [scope] positive locally free rank and the dual construction are explicit in Data. -/
def projectivityStatement (F : X.Modules) (n : ℕ) (P : Data X b F n) : Prop :=
  RelativeProjective.FiniteTypeOverComplex b → RelativeProjective.IsProjective P.projectiveBundle.projection b

end Toric.FullBook.SheafProjectivization
