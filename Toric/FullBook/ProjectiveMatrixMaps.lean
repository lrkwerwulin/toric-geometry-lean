module

public import Toric.FullBook.LinearPolynomialMaps
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! # Actual projective scheme maps induced by invertible matrices -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry

namespace Toric.FullBook.ProjectiveMatrixMaps

open LinearPolynomialMaps
attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type*) [CommRing R] {s : ℕ}

/-- [source] CLS2011 [locator] homogeneous coordinates of the projective transition maps before 7.0.7.
[relation] the standard total-degree grading on the actual polynomial ring.
[status] construction [scope] s is the exact coordinate count. -/
abbrev grading (s : ℕ) := MvPolynomial.homogeneousSubmodule (Fin s) R

/-- [source] CLS2011 [locator] the local projective fiber in section 7.0.
[relation] the actual Proj scheme on s homogeneous coordinates.
[status] construction [scope] its dimension is s-1 for positive rank; no truncated dimension is used in the definition. -/
abbrev space (s : ℕ) : Scheme := Proj (grading R s)

/-- [source] CLS2011 [locator] identity homogeneous transition map.
[relation] the graded substitution of the identity matrix is the identity graded ring homomorphism.
[status] proved [scope] equality of the whole graded map. -/
theorem graded_one : gradedSubstitution R (1 : Matrix (Fin s) (Fin s) R) =
    GradedRingHom.id (grading R s) := by
  apply GradedRingHom.ext
  intro p
  change substitution R 1 p = p
  rw [substitution_one]
  rfl

/-- [source] CLS2011 [locator] matrix composition for projective transition maps.
[relation] graded pullback substitutions reverse matrix multiplication.
[status] proved [scope] inherited from the actual polynomial maps. -/
theorem graded_mul (A B : Matrix (Fin s) (Fin s) R) :
    gradedSubstitution R (A * B) = (gradedSubstitution R B).comp (gradedSubstitution R A) := by
  apply GradedRingHom.ext
  intro p
  exact congrArg (fun f : Ring R s →ₐ[R] Ring R s => f p) (substitution_mul R A B)

/-- [source] Mathlib401d; CLS2011 [locator] functoriality used in projective transition maps.
[relation] equal graded ring maps induce the same actual Proj morphism, independently of proof witnesses.
[status] proved [scope] supports the identity and composition formulas without a dependent rewrite. -/
theorem projMap_congr {f g : (grading R s) →+*ᵍ (grading R s)} (h : f = g)
    (hf : HomogeneousIdeal.irrelevant (grading R s) ≤ (HomogeneousIdeal.irrelevant (grading R s)).map f)
    (hg : HomogeneousIdeal.irrelevant (grading R s) ≤ (HomogeneousIdeal.irrelevant (grading R s)).map g) :
    Proj.map f hf = Proj.map g hg := by
  subst g
  rfl

/-- [source] CLS2011 [locator] invertible matrices act on projective space before Example 7.0.7.
[relation] the inverse substitution ensures that the image of the irrelevant ideal contains the irrelevant ideal.
[status] proved [scope] this is the actual hypothesis required by Mathlib Proj.map. -/
theorem irrelevant_le_map (A : Matrix.GeneralLinearGroup (Fin s) R) :
    HomogeneousIdeal.irrelevant (grading R s) ≤
      (HomogeneousIdeal.irrelevant (grading R s)).map (gradedSubstitution R (A : Matrix (Fin s) (Fin s) R)) := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro k hk p hp
  have hpre : substitution R (↑(A⁻¹) : Matrix (Fin s) (Fin s) R) p ∈
      HomogeneousIdeal.irrelevant (grading R s) :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ hk (substitution_homogeneous R _ hp)
  have hmem := Ideal.mem_map_of_mem
    (gradedSubstitution R (A : Matrix (Fin s) (Fin s) R)).toRingHom hpre
  have he : substitution R (A : Matrix (Fin s) (Fin s) R)
      (substitution R (↑(A⁻¹) : Matrix (Fin s) (Fin s) R) p) = p := by
    change ((substitution R (A : Matrix (Fin s) (Fin s) R)).comp
      (substitution R (↑(A⁻¹) : Matrix (Fin s) (Fin s) R))) p = p
    rw [← substitution_mul]
    simp
  change substitution R (A : Matrix (Fin s) (Fin s) R)
    (substitution R (↑(A⁻¹) : Matrix (Fin s) (Fin s) R) p) ∈ _ at hmem
  rw [he] at hmem
  exact hmem

/-- [source] CLS2011 [locator] 1 times g_ij on projective fibers before Example 7.0.7.
[relation] the actual Proj morphism induced by the original matrix substitution.
[status] construction [scope] the irrelevant-ideal condition is proved from invertibility. -/
def map (A : Matrix.GeneralLinearGroup (Fin s) R) : space R s ⟶ space R s :=
  Proj.map (gradedSubstitution R (A : Matrix (Fin s) (Fin s) R)) (irrelevant_le_map R A)

/-- [source] CLS2011 [locator] coordinate pullback for projective transition functions.
[relation] the preimage of a standard coordinate open is the nonvanishing open of its original row linear form.
[status] proved [scope] an equality of actual scheme opens. -/
theorem preimage_coordinate (A : Matrix.GeneralLinearGroup (Fin s) R) (i : Fin s) :
    map R A ⁻¹ᵁ Proj.basicOpen (grading R s) (MvPolynomial.X i) =
      Proj.basicOpen (grading R s) (linearForm R (A : Matrix (Fin s) (Fin s) R) i) := by
  have hX : gradedSubstitution R (A : Matrix (Fin s) (Fin s) R) (MvPolynomial.X i) =
      linearForm R (A : Matrix (Fin s) (Fin s) R) i := substitution_X R _ i
  simpa only [map, hX, grading] using
    (Proj.map_preimage_basicOpen (gradedSubstitution R (A : Matrix (Fin s) (Fin s) R))
      (irrelevant_le_map R A) (MvPolynomial.X i))

/-- [source] CLS2011 [locator] identity projective transition.
[relation] the identity matrix gives the identity scheme morphism.
[status] proved [scope] no arbitrary projective representative is selected. -/
@[simp] theorem map_one : map R (1 : Matrix.GeneralLinearGroup (Fin s) R) = 𝟙 (space R s) := by
  calc
    map R (1 : Matrix.GeneralLinearGroup (Fin s) R) =
      Proj.map (GradedRingHom.id (grading R s)) (by simp) :=
        projMap_congr R (graded_one R) _ _
    _ = 𝟙 _ := Proj.map_id

/-- [source] CLS2011 [locator] cocycle composition of the projective transition maps.
[relation] the actual scheme maps compose with the correct contravariant pullback order.
[status] proved [scope] map(A*B)=map(B) followed by map(A). -/
theorem map_mul (A B : Matrix.GeneralLinearGroup (Fin s) R) : map R (A * B) = map R B ≫ map R A := by
  calc
    map R (A * B) = Proj.map
      ((gradedSubstitution R (B : Matrix (Fin s) (Fin s) R)).comp
        (gradedSubstitution R (A : Matrix (Fin s) (Fin s) R)))
      (HomogeneousIdeal.irrelevant_le_map_comp (irrelevant_le_map R A) (irrelevant_le_map R B)) :=
        projMap_congr R (graded_mul R (A : Matrix (Fin s) (Fin s) R) B) _ _
    _ = map R B ≫ map R A := Proj.map_comp _ _ _ _

/-- [source] CLS2011 [locator] projective-space isomorphisms induced by transition matrices.
[relation] the actual projective automorphism with the inverse-matrix map as its inverse.
[status] construction [scope] both inverse laws follow from the proved matrix composition law. -/
def iso (A : Matrix.GeneralLinearGroup (Fin s) R) : space R s ≅ space R s where
  hom := map R A
  inv := map R (A⁻¹)
  hom_inv_id := by rw [← map_mul]; simp
  inv_hom_id := by rw [← map_mul]; simp

/-- [source] CLS2011 [locator] transition maps over the fixed affine base in section 7.0.
[relation] the projective matrix map commutes with the original structure morphism.
[status] statement; unproved [scope] the scalar substitution fixes R, but its scheme-base comparison is recorded separately. -/
def overBaseStatement (n : ℕ) (A : Matrix.GeneralLinearGroup (Fin (n + 1)) R) : Prop :=
  map R A ≫ ProjectiveGeometry.projectiveProjection R n = ProjectiveGeometry.projectiveProjection R n

end Toric.FullBook.ProjectiveMatrixMaps
