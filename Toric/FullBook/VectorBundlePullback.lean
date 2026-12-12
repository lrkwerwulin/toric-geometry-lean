module

public import Toric.FullBook.AlgebraicVectorBundles

/-!
# CLS 6.0.26: geometric base change and pullback of sections

The total space and both projections are actual scheme pullbacks. A
realization as a bundle is constrained by the pulled-back transition
coefficients and by the original frames, rather than merely being an
unrelated isomorphic scheme over the new base.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

namespace Toric.FullBook.VectorBundlePullback

open AlgebraicVectorBundles

variable {X Z E : Scheme} (p : E ⟶ X) (f : Z ⟶ X)

/-- [source] CLS2011 [locator] fibered product before Definition 6.0.26.
[relation] actual scheme total space E times_X Z.
[status] construction [scope] includes both canonical projections and the scheme universal property. -/
abbrev Total := pullback p f

/-- [source] CLS2011 [locator] projection of the pullback bundle before Definition 6.0.26.
[relation] the second scheme-pullback projection is the new bundle projection.
[status] construction [scope] the target is the specified new base Z. -/
def projection : Total p f ⟶ Z := pullback.snd p f

/-- [source] CLS2011 [locator] the top arrow in the pullback square before Definition 6.0.26.
[relation] the first scheme-pullback projection maps to the original total space.
[status] construction [scope] not a map between only the underlying point sets. -/
def toOriginal : Total p f ⟶ E := pullback.fst p f

/-- [source] CLS2011 [locator] commutative square preceding Definition 6.0.26.
[relation] the two actual scheme composites to X agree.
[status] proved [scope] the defining pullback identity. -/
theorem square : toOriginal p f ≫ p = projection p f ≫ f := pullback.condition

/-- [source] CLS2011 [locator] global sections in the discussion following Definition 6.0.26.
[relation] an actual section of a scheme projection, expressed in the over-category.
[status] construction [scope] its domain is the base itself, rather than a chosen top-open presentation. -/
abbrev GlobalSection := Over.mk (𝟙 X) ⟶ Over.mk p

/-- [source] CLS2011 [locator] the unique dotted arrow following Definition 6.0.26.
[relation] actual pullback of a global section by the scheme universal property.
[status] construction [scope] both projections of the lifted section are fixed. -/
def pullGlobal (s : GlobalSection p) : GlobalSection (projection p f) :=
  Over.homMk (pullback.lift (f ≫ s.left) (𝟙 Z : Z ⟶ Z)
    (by
      have hs : s.left ≫ p = 𝟙 X := Over.w s
      calc
        (f ≫ s.left) ≫ p = f ≫ (s.left ≫ p) := Category.assoc _ _ _
        _ = f ≫ 𝟙 X := congrArg (fun q : X ⟶ X => f ≫ q) hs
        _ = f := Category.comp_id f
        _ = (𝟙 Z : Z ⟶ Z) ≫ f := (Category.id_comp f).symm))
    (by simp [projection])

/-- [source] CLS2011 [locator] commutative triangle for pulled global sections, p.259.
[relation] projecting the pulled section to E equals composing the original section with f.
[status] proved [scope] equality of scheme morphisms. -/
theorem pullGlobal_toOriginal (s : GlobalSection p) :
    (pullGlobal p f s).left ≫ toOriginal p f = f ≫ s.left := by
  simp [pullGlobal, toOriginal]

/-- [source] CLS2011 [locator] projection identity for pulled global sections, p.259.
[relation] the lifted map is a section of the new projection.
[status] proved [scope] the composite to Z is its identity morphism. -/
theorem pullGlobal_projection (s : GlobalSection p) :
    (pullGlobal p f s).left ≫ projection p f = 𝟙 Z := Over.w _

/-- [source] CLS2011 [locator] uniqueness of the dotted arrow following Definition 6.0.26.
[relation] any section with the same first projection is the constructed pullback section.
[status] proved [scope] uses the actual scheme-pullback uniqueness, not just a pointwise equality. -/
theorem pullGlobal_unique (s : GlobalSection p) (t : GlobalSection (projection p f))
    (ht : t.left ≫ toOriginal p f = f ≫ s.left) : t = pullGlobal p f s := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact ht.trans (pullGlobal_toOriginal p f s).symm
  · exact (Over.w t).trans (pullGlobal_projection p f s).symm

/-- [source] CLS2011 [locator] restriction of sections implicit in Definition 6.0.26.
[relation] pull back an actual section on U to an actual section on f inverse U.
[status] construction [scope] the map to U is the canonical restriction of f. -/
def pullOpen (U : X.Opens) (s : Over.mk U.ι ⟶ Over.mk p) :
    Over.mk (f ⁻¹ᵁ U).ι ⟶ Over.mk (projection p f) :=
  Over.homMk (pullback.lift ((f ∣_ U) ≫ s.left) (f ⁻¹ᵁ U).ι
    (by
      have hs : s.left ≫ p = U.ι := Over.w s
      rw [Category.assoc, hs, morphismRestrict_ι])) (by simp [projection])

/-- [source] CLS2011 [locator] local pullback of sections underlying Definition 6.0.26.
[relation] the first projection of a pulled local section is its prescribed composite.
[status] proved [scope] includes arbitrary open sets, not only global sections. -/
theorem pullOpen_toOriginal (U : X.Opens) (s : Over.mk U.ι ⟶ Over.mk p) :
    (pullOpen p f U s).left ≫ toOriginal p f = (f ∣_ U) ≫ s.left := by
  simp [pullOpen, toOriginal]

variable {I : Type} {r : ℕ} {D : TransitionMatrices.Data X I r}

/-- [source] CLS2011 [locator] pullback bundle before Definition 6.0.26.
[relation] actual bundle data realizing the scheme fiber product, with pulled coefficients and compatible frames.
[status] structure definition [scope] total-space isomorphisms must preserve the specified linear trivializations; translations or unrelated bundle structures are excluded. -/
structure Realization (B : Bundle X D) (f : Z ⟶ X) where
  data : TransitionMatrices.Data Z I r
  opens_eq : ∀ i : I, data.opens i = f ⁻¹ᵁ D.opens i
  transition_eq : ∀ (i j : I) (a b : Fin r),
    data.transition i j a b =
      (f.appLE (D.opens i ⊓ D.opens j) (data.opens i ⊓ data.opens j)
        (by rw [opens_eq i, opens_eq j]; intro x hx; exact hx)) (D.transition i j a b)
  bundle : Bundle Z data
  totalIso : bundle.total ≅ Total B.projection f
  over : totalIso.hom ≫ projection B.projection f = bundle.projection
  frame_compatible : ∀ (i : I) (T : Scheme)
    (u : T ⟶ chartDomain Z bundle.projection (data.opens i))
    (v : T ⟶ chartDomain X B.projection (D.opens i)),
    u ≫ (bundle.projection ⁻¹ᵁ data.opens i).ι ≫ totalIso.hom ≫ toOriginal B.projection f =
      v ≫ (B.projection ⁻¹ᵁ D.opens i).ι →
    u ≫ frameToGlobal Z bundle.projection (data.opens i) (bundle.frame i) ≫
        AffineSpace.map (Fin r) f =
      v ≫ frameToGlobal X B.projection (D.opens i) (B.frame i)

/-- [source] CLS2011 [locator] the pullback of a line bundle is a line bundle, Definition 6.0.26.
[relation] geometric base change has the original rank, pulled transition matrices, and compatible local frames.
[status] statement; unproved [scope] stated for every finite rank; the book's line-bundle case is rank one. -/
def realizationStatement (B : Bundle X D) (f : Z ⟶ X) : Prop := Nonempty (Realization B f)

end Toric.FullBook.VectorBundlePullback
