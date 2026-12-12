module

public import Toric.FullBook.AlgebraicVectorBundles
public import Toric.FullBook.TorusSchemeActions

/-! # Vector coordinates of generalized points in actual bundle frames -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.BundleFramePoints

variable {X : Scheme} {I : Type} {r : ℕ} {D : TransitionMatrices.Data X I r}
  (B : AlgebraicVectorBundles.Bundle X D)

/-- [source] CLS2011 [locator] fiber linearity of the torus action after (7.3.1); local bundle frames of 6.0.14.
[relation] the original vector of regular functions defines an S-valued point in the actual bundle chart.
[status] construction [scope] the base point x and the entire coordinate vector are retained. -/
def inChart (i : I) {S : Scheme} (x : S ⟶ (D.opens i).toScheme)
    (v : Fin r → Γ(S, ⊤)) : S ⟶ AlgebraicVectorBundles.chartDomain X B.projection (D.opens i) :=
  AffineSpace.homOfVector x v ≫ (B.frame i).inv

/-- [source] CLS2011 [locator] fiber-linear action in the definition of toric vector bundle after (7.3.1).
[relation] the chart point is included into the ORIGINAL total space by its actual open immersion.
[status] construction [scope] no arbitrary identification of fibers with vector spaces is selected. -/
def point (i : I) {S : Scheme} (x : S ⟶ (D.opens i).toScheme)
    (v : Fin r → Γ(S, ⊤)) : S ⟶ B.total :=
  inChart B i x v ≫ (B.projection ⁻¹ᵁ D.opens i).ι

/-- [source] CLS2011 [locator] original bundle projection and local trivializations in 6.0.14.
[relation] the coordinate-defined point lies over its ORIGINAL prescribed base point.
[status] statement; unproved [scope] all test schemes and vectors are retained; no coordinate point is replaced by an arbitrary lift. -/
def pointOverStatement : Prop := ∀ (i : I) (S : Scheme) (x : S ⟶ (D.opens i).toScheme)
    (v : Fin r → Γ(S, ⊤)), point B i x v ≫ B.projection = x ≫ (D.opens i).ι

/-- [source] CLS2011 [locator] actual local trivializations of Definition 6.0.14.
[relation] applying the original frame to the constructed chart point recovers the prescribed affine-space point.
[status] proved [scope] exact scheme-morphism equality. -/
theorem inChart_frame (i : I) {S : Scheme} (x : S ⟶ (D.opens i).toScheme)
    (v : Fin r → Γ(S, ⊤)) : inChart B i x v ≫ (B.frame i).hom = AffineSpace.homOfVector x v := by
  simp [inChart]

/-- [source] CLS2011 [locator] local vector coordinates used to define fiber linearity after (7.3.1).
[relation] every coordinate of the constructed chart point is the original regular function.
[status] proved [scope] all test schemes, including nonreduced ones. -/
theorem inChart_coordinate (i : I) {S : Scheme} (x : S ⟶ (D.opens i).toScheme)
    (v : Fin r → Γ(S, ⊤)) (k : Fin r) :
    (inChart B i x v ≫ (B.frame i).hom).appTop (AffineSpace.coord (D.opens i).toScheme k) = v k := by
  rw [inChart_frame]
  exact AffineSpace.homOfVector_appTop_coord _ _ _

/-- [source] CLS2011 [locator] matrix expression for a fiber-linear map in local frames, after (7.3.1).
[relation] the literal matrix-linear combination of the original vector of regular functions.
[status] construction [scope] coefficients and coordinates are all in Gamma(S,O_S); there is no constant term. -/
def matrixVector {S : Scheme} (A : Matrix (Fin r) (Fin r) Γ(S, ⊤))
    (v : Fin r → Γ(S, ⊤)) : Fin r → Γ(S, ⊤) := fun k => ∑ l, A k l * v l

/-- [source] CLS2011 [locator] fiber linearity in the toric-vector-bundle definition after (7.3.1).
[relation] on every pair of source and target bundle charts, the joint action is given by a matrix over the test scheme's regular functions.
[status] definition [scope] for each base point and regular torus parameter one matrix must work for ALL vectors; all complex test schemes are quantified. -/
def LinearOnFibers {n : ℕ} (b : X ⟶ Spec (CommRingCat.of ℂ))
    (A : TorusSchemeActions.Data (n := n) b)
    (V : TorusSchemeActions.Data (n := n) (B.projection ≫ b)) : Prop :=
  ∀ (S : Scheme) (t : Torus Γ(S, ⊤) n) (i j : I)
    (x : S ⟶ (D.opens i).toScheme) (y : S ⟶ (D.opens j).toScheme),
    TorusSchemeActions.actSelf b A.toMap t (x ≫ (D.opens i).ι) = y ≫ (D.opens j).ι →
    ∃ M : Matrix (Fin r) (Fin r) Γ(S, ⊤), ∀ v : Fin r → Γ(S, ⊤),
      TorusSchemeActions.actSelf (B.projection ≫ b) V.toMap t (point B i x v) =
        point B j y (matrixVector M v)

end Toric.FullBook.BundleFramePoints
