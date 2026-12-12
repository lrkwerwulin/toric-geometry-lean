module

public import Toric.FullBook.TransitionMatrices
public import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# CLS 6.0.14--6.0.17: algebraic local trivializations and sections

Local models are actual relative affine-space schemes. A frame is an actual
scheme isomorphism over its base open, with the prescribed linear transition
equations on overlaps. Sections are morphisms in the over-category, and their
restriction presheaf is the actual Yoneda presheaf on open subschemes.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open scoped BigOperators

namespace Toric.FullBook.AlgebraicVectorBundles

variable (X : Scheme) {I : Type} {r : ℕ}

/-- [source] CLS2011; Mathlib401d [locator] Definition 6.0.14(a); AffineSpace.
[relation] actual relative affine r-space, the trivial rank-r local model.
[status] construction [scope] an actual scheme over the indicated base, not a product of Zariski point spaces. -/
abbrev Trivial (r : ℕ) := AlgebraicGeometry.AffineSpace (Fin r) X

/-- [source] CLS2011 [locator] Definition 6.0.14(a), projection of the trivial bundle.
[relation] actual structure morphism of relative affine space.
[status] construction [scope] used to check the base compatibility of each local frame. -/
def trivialProjection (r : ℕ) : Trivial X r ⟶ X := Trivial X r ↘ X

/-- [source] CLS2011 [locator] Definition 6.0.14, local fiber coordinates.
[relation] actual global coordinate function on relative affine space.
[status] construction [scope] its pullback along any scheme morphism is a regular function. -/
def coordinate (k : Fin r) : Γ(Trivial X r, ⊤) := AffineSpace.coord X k

/-- [source] CLS2011 [locator] local charts in Definition 6.0.14(a).
[relation] actual inverse-image open subscheme of the total space.
[status] construction [scope] defined for a specified candidate projection. -/
abbrev chartDomain {E : Scheme} (p : E ⟶ X) (U : X.Opens) := (p ⁻¹ᵁ U).toScheme

/-- [source] CLS2011 [locator] Definition 6.0.14(a).
[relation] the affine-space-valued frame, considered over the whole base by its actual open inclusion.
[status] construction [scope] the input is a genuine scheme isomorphism on the inverse-image open. -/
def frameToGlobal {E : Scheme} (p : E ⟶ X) (U : X.Opens)
    (e : chartDomain X p U ≅ Trivial U.toScheme r) :
    chartDomain X p U ⟶ Trivial X r := e.hom ≫ AffineSpace.map (Fin r) U.ι

/-- [source] CLS2011 [locator] transition functions on pairwise overlaps in Definition 6.0.14(b).
[relation] restrict an actual local frame coordinate to the inverse image of an overlap.
[status] construction [scope] the inclusion of inverse-image opens is the canonical scheme inclusion. -/
def frameCoordinateOn {E : Scheme} (p : E ⟶ X) (W U : X.Opens) (h : W ≤ U)
    (e : chartDomain X p U ≅ Trivial U.toScheme r) (k : Fin r) :
    Γ(chartDomain X p W, ⊤) :=
  ((E.homOfLE ((Opens.map p.base).monotone h)) ≫ frameToGlobal X p U e).appTop
    (coordinate X k)

/-- [source] CLS2011 [locator] transition coefficients pulled back to the total space, Definition 6.0.14(b).
[relation] actual pullback of a regular function on U to the inverse-image open.
[status] construction [scope] restriction to the top of the open subscheme uses its genuine inclusion. -/
def overlapCoefficient {E : Scheme} (p : E ⟶ X) (U : X.Opens) (f : Γ(X, U)) :
    Γ(chartDomain X p U, ⊤) :=
  ((p ⁻¹ᵁ U).ι.appLE (p ⁻¹ᵁ U) ⊤ (by simp)) (p.app U f)

/-- [source] CLS2011 [locator] Definition 6.0.14(a),(b).
[relation] an actual scheme projection with local affine-space isomorphisms and the specified matrix-linear changes of frame.
[status] structure definition [scope] existence for arbitrary transition data is a theorem target below, not a field of the data. -/
structure Bundle (D : TransitionMatrices.Data X I r) where
  total : Scheme
  projection : total ⟶ X
  frame : ∀ i : I, chartDomain X projection (D.opens i) ≅ Trivial (D.opens i).toScheme r
  over : ∀ i : I, (frame i).hom ≫ trivialProjection (D.opens i).toScheme r =
    projection ∣_ D.opens i
  linear_transition : ∀ (i j : I) (k : Fin r),
    frameCoordinateOn X projection (D.opens i ⊓ D.opens j) (D.opens i) inf_le_left (frame i) k =
      ∑ l : Fin r,
        overlapCoefficient X projection (D.opens i ⊓ D.opens j) (D.transition i j k l) *
          frameCoordinateOn X projection (D.opens i ⊓ D.opens j) (D.opens j) inf_le_right (frame j) l

/-- [source] CLS2011 [locator] Proposition 6.0.16(a), existence.
[relation] an actual algebraic bundle with the prescribed transition matrices exists.
[status] statement; unproved [scope] the source's affine-open-cover hypothesis is retained. -/
def existenceStatement (D : TransitionMatrices.Data X I r) : Prop :=
  TransitionMatrices.HasAffineCover X D → Nonempty (Bundle X D)

/-- [source] CLS2011 [locator] vector-bundle isomorphisms in Proposition 6.0.16(a).
[relation] actual total-space isomorphism over X preserving the specified local frames.
[status] structure definition [scope] frame compatibility is tested after genuine scheme maps into the two chart domains. -/
structure FrameIso {D : TransitionMatrices.Data X I r} (B C : Bundle X D) where
  iso : B.total ≅ C.total
  over : iso.hom ≫ C.projection = B.projection
  frame_compatible : ∀ (i : I) (T : Scheme)
    (u : T ⟶ chartDomain X B.projection (D.opens i))
    (v : T ⟶ chartDomain X C.projection (D.opens i)),
    u ≫ (B.projection ⁻¹ᵁ D.opens i).ι ≫ iso.hom =
      v ≫ (C.projection ⁻¹ᵁ D.opens i).ι →
      u ≫ frameToGlobal X B.projection (D.opens i) (B.frame i) =
        v ≫ frameToGlobal X C.projection (D.opens i) (C.frame i)

/-- [source] CLS2011 [locator] Proposition 6.0.16(a), uniqueness.
[relation] two bundles realizing the same actual transition data are isomorphic over X, compatibly with the frames.
[status] statement; unproved [scope] asks for an actual frame-preserving scheme isomorphism. -/
def uniquenessStatement (D : TransitionMatrices.Data X I r) : Prop :=
  ∀ B C : Bundle X D, Nonempty (FrameIso X B C)

/-- [source] CLS2011 [locator] Definition 6.0.15.
[relation] an actual section over U is a regular map U to the total space over X.
[status] construction [scope] the over-category enforces projection composed with the section equals the open inclusion. -/
abbrev Sections {D : TransitionMatrices.Data X I r} (B : Bundle X D) (U : X.Opens) :=
  (Over.mk U.ι ⟶ Over.mk B.projection)

/-- [source] CLS2011 [locator] sheaf of sections before Proposition 6.0.17.
[relation] the actual presheaf of regular sections with restriction by open inclusion.
[status] construction [scope] a Yoneda presheaf on the canonical functor of open subschemes; no sheaf property is assumed. -/
def sectionPresheaf {D : TransitionMatrices.Data X I r} (B : Bundle X D) :
    (X.Opens)ᵒᵖ ⥤ Type := X.restrictFunctor.op ⋙ yoneda.obj (Over.mk B.projection)

/-- [source] CLS2011 [locator] Proposition 6.0.16(b).
[relation] global sections correspond to the actual compatible local r-tuples, with their specified frame coordinates.
[status] statement; unproved [scope] the local factorization and every coordinate formula are part of the conclusion. -/
def globalSectionsStatement (D : TransitionMatrices.Data X I r) (B : Bundle X D) : Prop :=
  ∃ e : Sections X B ⊤ ≃ TransitionMatrices.compatibleModule X D,
    ∀ (s : Sections X B ⊤) (i : I),
      ∃ u : (D.opens i).toScheme ⟶ chartDomain X B.projection (D.opens i),
        u ≫ (B.projection ⁻¹ᵁ D.opens i).ι =
          X.homOfLE (show D.opens i ≤ ⊤ from le_top) ≫ s.left ∧
        ∀ k : Fin r,
          (u ≫ frameToGlobal X B.projection (D.opens i) (B.frame i)).appTop (coordinate X k) =
            ((D.opens i).ι.appLE (D.opens i) ⊤ (by simp)) ((e s).val i k)

/-- [source] CLS2011 [locator] sheaf of sections preceding Proposition 6.0.17.
[relation] an actual module sheaf identified with regular sections, with linear coordinates fixed by every bundle frame.
[status] structure definition [scope] on every open inside a chart, the linear equivalence is required to give the geometric coordinate functions; an arbitrary bijection of underlying sets does not suffice. -/
structure SectionSheaf (D : TransitionMatrices.Data X I r) (B : Bundle X D) where
  moduleSheaf : X.Modules
  toSections : moduleSheaf.presheaf ⋙ forget AddCommGrpCat ≅ sectionPresheaf X B
  localCoordinates : ∀ (i : I) (U : X.Opens), U ≤ D.opens i →
    Γ(moduleSheaf, U) ≃ₗ[Γ(X, U)] (Fin r → Γ(X, U))
  coordinate_eq : ∀ (i : I) (U : X.Opens) (h : U ≤ D.opens i)
      (t : Γ(moduleSheaf, U)),
    ∃ u : U.toScheme ⟶ chartDomain X B.projection (D.opens i),
      u ≫ (B.projection ⁻¹ᵁ D.opens i).ι = (toSections.hom.app (op U) t).left ∧
      ∀ k : Fin r,
        (u ≫ frameToGlobal X B.projection (D.opens i) (B.frame i)).appTop (coordinate X k) =
          (U.ι.appLE U ⊤ (by simp)) (localCoordinates i U h t k)

/-- [source] CLS2011 [locator] Proposition 6.0.17.
[relation] regular sections carry their frame-induced module-sheaf structure and form a locally free sheaf of rank r.
[status] statement; unproved [scope] includes the natural identification and all local linear coordinate formulas. -/
def locallyFreeSectionsStatement (D : TransitionMatrices.Data X I r) (B : Bundle X D) : Prop :=
  ∃ S : SectionSheaf X D B, SheafFoundations.LocallyFreeRank X S.moduleSheaf r

end Toric.FullBook.AlgebraicVectorBundles
