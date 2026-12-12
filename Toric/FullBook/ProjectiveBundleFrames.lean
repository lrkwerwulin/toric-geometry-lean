module

public import Toric.FullBook.ProjectiveRatios
public import Toric.FullBook.AlgebraicVectorBundles

/-! # Projective bundles with the exact original GL transition functions -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace Toric.FullBook.ProjectiveBundleFrames

variable (X : Scheme) (b : X ⟶ Spec (CommRingCat.of ℂ)) {I : Type} {n : ℕ}
variable (D : TransitionMatrices.Data X I (n + 1))

/-- [source] CLS2011 [locator] local projective frames before Example 7.0.7.
[relation] an actual inverse-image open is isomorphic to the trivial projective n-space over its original base open.
[status] definition [scope] the rank is n+1 and the fiber projective space has dimension n. -/
abbrev Frames {T : Scheme} (p : T ⟶ X) := ∀ i : I,
  (p ⁻¹ᵁ D.opens i).toScheme ≅ RelativeProjectiveSpace.space (D.opens i).toScheme ((D.opens i).ι ≫ b) n

/-- [source] CLS2011 [locator] the projective coordinate of a local frame in section 7.0.
[relation] the actual map to P^n obtained by a given frame and the second product projection.
[status] construction [scope] the map is defined on the genuine inverse-image open. -/
def frameMap {T : Scheme} (p : T ⟶ X) (frames : Frames X b D p) (i : I) :
    (p ⁻¹ᵁ D.opens i).toScheme ⟶ ProjectiveGeometry.projectiveSpace ℂ n :=
  (frames i).hom ≫ RelativeProjectiveSpace.toProjective (D.opens i).toScheme ((D.opens i).ι ≫ b) n

/-- [source] CLS2011 [locator] the commuting transition diagram before Example 7.0.7.
[relation] local projective coordinates transform by the exact original matrix on every testing scheme and common coordinate open.
[status] definition [scope] all coefficients are pulled back from the original overlap; cross multiplication avoids choosing unrelated inverses or points. -/
def TransitionCompatible {T : Scheme} (p : T ⟶ X) (frames : Frames X b D p) : Prop :=
  ∀ (i j : I) (S : Scheme) (u : S ⟶ T)
    (ui : S ⟶ (p ⁻¹ᵁ D.opens i).toScheme) (uj : S ⟶ (p ⁻¹ᵁ D.opens j).toScheme),
    ui ≫ (p ⁻¹ᵁ D.opens i).ι = u → uj ≫ (p ⁻¹ᵁ D.opens j).ι = u →
    ∀ (V : S.Opens) (a c k : Fin (n + 1))
      (hi : V ≤ (ui ≫ frameMap X b D p frames i) ⁻¹ᵁ ProjectiveRatios.chart ℂ n a)
      (hj : V ≤ (uj ≫ frameMap X b D p frames j) ⁻¹ᵁ ProjectiveRatios.chart ℂ n c)
      (hb : V ≤ (u ≫ p) ⁻¹ᵁ (D.opens i ⊓ D.opens j)),
      let fi := ui ≫ frameMap X b D p frames i
      let fj := uj ≫ frameMap X b D p frames j
      let coeff := fun q l : Fin (n + 1) => (u ≫ p).appLE (D.opens i ⊓ D.opens j) V hb
        ((D.transition i j : Matrix (Fin (n + 1)) (Fin (n + 1)) Γ(X, D.opens i ⊓ D.opens j)) q l)
      let yi := fi.appLE (ProjectiveRatios.chart ℂ n a) V hi
        (ProjectiveRatios.ratioOn ℂ n (ProjectiveRatios.chart ℂ n a) k a le_rfl)
      let yj := fun l : Fin (n + 1) => fj.appLE (ProjectiveRatios.chart ℂ n c) V hj
        (ProjectiveRatios.ratioOn ℂ n (ProjectiveRatios.chart ℂ n c) l c le_rfl)
      yi * (∑ l, coeff a l * yj l) = ∑ l, coeff k l * yj l

/-- [source] CLS2011 [locator] projective bundle of a rank-(n+1) vector bundle, section 7.0.
[relation] an actual scheme projection with local projective frames and the prescribed original GL cocycle.
[status] structure definition [scope] it is not just an arbitrary locally trivial P^n-fibration; the transition matrices are fixed. -/
structure Bundle where
  total : Scheme
  projection : total ⟶ X
  frames : Frames X b D projection
  over : ∀ i : I, (frames i).hom ≫
      RelativeProjectiveSpace.projection (D.opens i).toScheme ((D.opens i).ι ≫ b) n =
    projection ∣_ D.opens i
  transition : TransitionCompatible X b D projection frames

/-- [source] CLS2011 [locator] gluing the projective transition maps before Example 7.0.7.
[relation] every prescribed vector-bundle GL cocycle gives the corresponding actual projective bundle.
[status] statement; unproved [scope] the scheme, morphism and projective transition frames are conclusions. -/
def existenceStatement : Prop := Nonempty (Bundle X b D)

/-- [source] CLS2011 [locator] projectivity of the resulting projective bundle in section 7.0.
[relation] the actual glued projection is projective in the book's relative definition.
[status] statement; unproved [scope] stated over finite type complex bases; not reduced to properness. -/
def projectivityStatement (B : Bundle X b D) : Prop :=
  RelativeProjective.FiniteTypeOverComplex b → RelativeProjective.IsProjective B.projection b

/-- [source] CLS2011 [locator] uniqueness of the projective bundle glued from fixed transition data.
[relation] an actual isomorphism over the base preserves the original local projective frames.
[status] structure definition [scope] compatibility is tested on every testing scheme with its actual open inclusions. -/
structure FrameIso (B C : Bundle X b D) where
  iso : B.total ≅ C.total
  over : iso.hom ≫ C.projection = B.projection
  frames : ∀ (i : I) (S : Scheme)
    (u : S ⟶ (B.projection ⁻¹ᵁ D.opens i).toScheme)
    (v : S ⟶ (C.projection ⁻¹ᵁ D.opens i).toScheme),
    u ≫ (B.projection ⁻¹ᵁ D.opens i).ι ≫ iso.hom = v ≫ (C.projection ⁻¹ᵁ D.opens i).ι →
    u ≫ frameMap X b D B.projection B.frames i = v ≫ frameMap X b D C.projection C.frames i

/-- [source] CLS2011 [locator] the gluing construction of P(V), section 7.0.
[relation] two realizations of the same prescribed projective transition data are isomorphic over X with the same frames.
[status] statement; unproved [scope] uniqueness is not built into the existence target. -/
def uniquenessStatement : Prop := ∀ B C : Bundle X b D, Nonempty (FrameIso X b D B C)

end Toric.FullBook.ProjectiveBundleFrames
