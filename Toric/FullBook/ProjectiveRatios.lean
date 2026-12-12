module

public import Toric.FullBook.ProjectiveMatrixMaps
public import Toric.FullBook.RelativeProjectiveSpace

/-! # Actual coordinate-ratio formulas for projective transition maps -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Toric.FullBook.ProjectiveRatios

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type*) [CommRing R] (n : ℕ)

/-- [source] CLS2011 [locator] projective coordinate charts in section 7.0.
[relation] the actual ith standard open of polynomial Proj over R.
[status] construction [scope] base ring need not be a field. -/
def chart (i : Fin (n + 1)) : (ProjectiveGeometry.projectiveSpace R n).Opens :=
  Proj.basicOpen (ProjectiveGeometry.projectiveGrading R n) (MvPolynomial.X i)

/-- [source] CLS2011 [locator] local homogeneous coordinate ratios used by projective transition maps.
[relation] the actual regular function x_i/x_j on any open contained in the jth chart.
[status] construction [scope] defined by equal-degree homogeneous fractions in the structure sheaf. -/
def ratioOn (U : (ProjectiveGeometry.projectiveSpace R n).Opens) (i j : Fin (n + 1))
    (h : U ≤ chart R n j) : Γ(ProjectiveGeometry.projectiveSpace R n, U) :=
  ⟨fun p => HomogeneousLocalization.mk
    ⟨1, ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X R i⟩,
      ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X R j⟩, h p.property⟩,
    fun p => ⟨U, p.property, 𝟙 U, 1,
      ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X R i⟩,
      ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X R j⟩,
      fun q => h q.property, fun _ => rfl⟩⟩

/-- [source] CLS2011 [locator] restrictions of projective coordinate ratios.
[relation] restricting the ratio gives the same homogeneous fraction on the smaller open.
[status] proved [scope] actual structure-sheaf equality. -/
theorem restrict_ratioOn {U V : (ProjectiveGeometry.projectiveSpace R n).Opens} (hUV : V ≤ U)
    (i j : Fin (n + 1)) (h : U ≤ chart R n j) :
    (ProjectiveGeometry.projectiveSpace R n).presheaf.map (homOfLE hUV).op (ratioOn R n U i j h) =
      ratioOn R n V i j (hUV.trans h) := rfl

/-- [source] CLS2011 [locator] x_i/x_i=1 in standard projective charts.
[relation] the diagonal ratio is the actual unit section.
[status] proved [scope] every open of the ith chart. -/
theorem ratioOn_self (U : (ProjectiveGeometry.projectiveSpace R n).Opens)
    (i : Fin (n + 1)) (h : U ≤ chart R n i) : ratioOn R n U i i h = 1 := by
  apply Subtype.ext
  funext p
  change (ratioOn R n U i i h).val p = 1
  apply HomogeneousLocalization.val_injective
  simp only [ratioOn, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_one]
  exact Localization.mk_self ⟨MvPolynomial.X i, h p.property⟩

/-- [source] CLS2011 [locator] multiplication of coordinate ratios in projective charts.
[relation] (x_i/x_j)(x_j/x_k)=x_i/x_k as regular sections.
[status] proved [scope] all denominators are invertible on the specified common open. -/
theorem ratioOn_mul (U : (ProjectiveGeometry.projectiveSpace R n).Opens) (i j k : Fin (n + 1))
    (hj : U ≤ chart R n j) (hk : U ≤ chart R n k) :
    ratioOn R n U i j hj * ratioOn R n U j k hk = ratioOn R n U i k hk := by
  apply Subtype.ext
  funext p
  change (ratioOn R n U i j hj).val p * (ratioOn R n U j k hk).val p =
    (ratioOn R n U i k hk).val p
  apply HomogeneousLocalization.val_injective
  simp only [ratioOn, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mk]
  rw [Localization.mk_mul, Localization.mk_eq_mk_iff]
  apply Localization.r_of_eq
  simp only [Submonoid.coe_mul]
  ring

/-- [source] CLS2011 [locator] regular coefficient functions in projective transition formulas.
[relation] the actual ring map from R to regular functions on the specified projective open.
[status] construction [scope] uses the original projective structure morphism. -/
def coefficients (U : (ProjectiveGeometry.projectiveSpace R n).Opens) :
    R →+* Γ(ProjectiveGeometry.projectiveSpace R n, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
    (ProjectiveGeometry.projectiveProjection R n).appTop ≫
    (ProjectiveGeometry.projectiveSpace R n).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom

/-- [source] CLS2011 [locator] matrix action on homogeneous coordinates before Example 7.0.7.
[relation] the ith transformed homogeneous coordinate divided by the original jth coordinate.
[status] construction [scope] an actual finite sum of regular functions on the jth chart. -/
def rowOn (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (U : (ProjectiveGeometry.projectiveSpace R n).Opens) (j : Fin (n + 1))
    (h : U ≤ chart R n j) (i : Fin (n + 1)) : Γ(ProjectiveGeometry.projectiveSpace R n, U) :=
  ∑ l, coefficients R n U (A i l) * ratioOn R n U l j h

/-- [source] CLS2011 [locator] the exact projective transition formula induced by g_ij.
[relation] the actual Proj map has the prescribed linear-fractional coordinate formula.
[status] statement; unproved [scope] cross multiplication is in the genuine structure-sheaf ring on every common open. -/
def matrixFormulaStatement (A : Matrix.GeneralLinearGroup (Fin (n + 1)) R) : Prop :=
  let f : ProjectiveGeometry.projectiveSpace R n ⟶ ProjectiveGeometry.projectiveSpace R n :=
    ProjectiveMatrixMaps.map R A
  ∀ (U : (ProjectiveGeometry.projectiveSpace R n).Opens) (i j k : Fin (n + 1))
    (hj : U ≤ chart R n j) (hk : U ≤ f ⁻¹ᵁ chart R n k),
    f.appLE (chart R n k) U hk
      (ratioOn R n (chart R n k) i k le_rfl) * rowOn R n (A : Matrix _ _ R) U j hj k =
        rowOn R n (A : Matrix _ _ R) U j hj i

/-- [source] CLS2011 [locator] the natural coordinate identification in Example 7.0.10.
[relation] the actual product with projective space is identified with polynomial Proj over the affine base, preserving base, coordinate opens and all coordinate ratios.
[status] structure definition [scope] an unrelated projective automorphism does not supply this specified comparison. -/
structure AffineComparison (X : Scheme) (b : X ⟶ Spec (CommRingCat.of ℂ)) (n : ℕ) where
  iso : RelativeProjectiveSpace.space X b n ≅ ProjectiveGeometry.projectiveSpace Γ(X, ⊤) n
  over : iso.hom ≫ ProjectiveGeometry.projectiveProjection Γ(X, ⊤) n =
    RelativeProjectiveSpace.projection X b n ≫ X.toSpecΓ
  coordinate_open : ∀ j : Fin (n + 1),
    iso.hom ⁻¹ᵁ chart Γ(X, ⊤) n j =
      RelativeProjectiveSpace.toProjective X b n ⁻¹ᵁ chart ℂ n j
  coordinate_ratio : ∀ (U : (RelativeProjectiveSpace.space X b n).Opens) (i j : Fin (n + 1))
      (hc : U ≤ RelativeProjectiveSpace.toProjective X b n ⁻¹ᵁ chart ℂ n j)
      (hr : U ≤ iso.hom ⁻¹ᵁ chart Γ(X, ⊤) n j),
    (RelativeProjectiveSpace.toProjective X b n).appLE (chart ℂ n j) U hc
      (ratioOn ℂ n (chart ℂ n j) i j le_rfl) =
        iso.hom.appLE (chart Γ(X, ⊤) n j) U hr
          (ratioOn Γ(X, ⊤) n (chart Γ(X, ⊤) n j) i j le_rfl)

/-- [source] CLS2011 [locator] Example 7.0.10.
[relation] the affine product/Proj isomorphism with the prescribed coordinate formulas exists.
[status] statement; unproved [scope] affineness is retained; no geometric comparison is supplied as an assumption. -/
def affineComparisonStatement (X : Scheme) (b : X ⟶ Spec (CommRingCat.of ℂ)) (n : ℕ) : Prop :=
  IsAffine X → Nonempty (AffineComparison X b n)

end Toric.FullBook.ProjectiveRatios
