module

public import Toric.FullBook.ProjectiveGeometry
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.GradedAlgebra.RingHom

/-! # Polynomial substitutions underlying the projective transition matrices in CLS 7.0 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MvPolynomial

namespace Toric.FullBook.LinearPolynomialMaps

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type*) [CommRing R] {s : ℕ}

/-- [source] CLS2011 [locator] GL_n transition matrices before Example 7.0.7.
[relation] the actual polynomial ring on the specified homogeneous coordinates.
[status] construction [scope] s counts coordinates; positive rank is imposed when interpreting projective fibers. -/
abbrev Ring (s : ℕ) := MvPolynomial (Fin s) R

/-- [source] CLS2011 [locator] projectivizing a linear transition matrix in section 7.0.
[relation] the ith coordinate linear form is the ith row of the original matrix.
[status] construction [scope] the pullback sign and matrix ordering are fixed by this formula. -/
def linearForm (A : Matrix (Fin s) (Fin s) R) (i : Fin s) : Ring R s :=
  ∑ j, C (A i j) * X j

/-- [source] CLS2011 [locator] homogeneous linear coordinates of projective transition functions.
[relation] every prescribed coordinate linear form has degree one.
[status] proved [scope] includes zero rows, since the zero polynomial is homogeneous. -/
theorem linearForm_homogeneous (A : Matrix (Fin s) (Fin s) R) (i : Fin s) :
    (linearForm R A i).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  exact MvPolynomial.isHomogeneous_C_mul_X _ _

/-- [source] CLS2011 [locator] the coordinate-ring map of the linear transition in section 7.0.
[relation] the actual polynomial algebra homomorphism given by the same matrix rows.
[status] construction [scope] defined before any invertibility assumption. -/
def substitution (A : Matrix (Fin s) (Fin s) R) : Ring R s →ₐ[R] Ring R s :=
  MvPolynomial.aeval (linearForm R A)

/-- [source] CLS2011 [locator] coordinate formula for the GL_n transition maps.
[relation] the polynomial substitution has exactly the prescribed images of variables.
[status] proved [scope] establishes the row convention. -/
@[simp] theorem substitution_X (A : Matrix (Fin s) (Fin s) R) (i : Fin s) :
    substitution R A (X i) = linearForm R A i := by simp [substitution]

/-- [source] CLS2011 [locator] linear transitions over the same affine base in section 7.0.
[relation] the matrix substitution fixes each scalar coefficient.
[status] proved [scope] the polynomial map is over R. -/
@[simp] theorem substitution_C (A : Matrix (Fin s) (Fin s) R) (c : R) :
    substitution R A (C c) = C c := by simp [substitution]

/-- [source] CLS2011 [locator] the identity transition matrix in section 7.0.
[relation] identity matrix gives the identity polynomial algebra homomorphism.
[status] proved [scope] equality of algebra maps, not only equality on points. -/
@[simp] theorem substitution_one : substitution R (1 : Matrix (Fin s) (Fin s) R) = AlgHom.id R _ := by
  ext i
  simp [linearForm, Matrix.one_apply]

/-- [source] CLS2011 [locator] composing linear transition matrices before Example 7.0.7.
[relation] polynomial pullbacks reverse matrix multiplication in the specified row convention.
[status] proved [scope] this fixes the composition direction for the later scheme maps. -/
theorem substitution_mul (A B : Matrix (Fin s) (Fin s) R) :
    substitution R (A * B) = (substitution R B).comp (substitution R A) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [substitution_X, AlgHom.comp_apply, substitution_X]
  simp only [linearForm, map_sum, map_mul, substitution_C, substitution_X]
  simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- [source] CLS2011 [locator] homogeneous transition maps on projective coordinates.
[relation] the actual substitution preserves every homogeneous degree.
[status] proved [scope] no grading compatibility is assumed as separate input. -/
theorem substitution_homogeneous (A : Matrix (Fin s) (Fin s) R) {k : ℕ} {p : Ring R s}
    (hp : p.IsHomogeneous k) : (substitution R A p).IsHomogeneous k := by
  simpa only [substitution, one_mul] using hp.aeval (linearForm R A) (linearForm_homogeneous R A)

/-- [source] CLS2011 [locator] graded maps inducing projective transition functions.
[relation] the actual matrix substitution bundled as a graded ring homomorphism.
[status] construction [scope] uses the standard total-degree grading. -/
def gradedSubstitution (A : Matrix (Fin s) (Fin s) R) :
    (MvPolynomial.homogeneousSubmodule (Fin s) R) →+*ᵍ
      (MvPolynomial.homogeneousSubmodule (Fin s) R) where
  __ := (substitution R A).toRingHom
  map_mem hp := substitution_homogeneous R A hp

/-- [source] CLS2011 [locator] invertible linear transition matrices in section 7.0.
[relation] the inverse matrix gives the actual inverse polynomial substitution.
[status] construction [scope] proves both algebra-map inverse laws. -/
def algebraEquiv (A : Matrix.GeneralLinearGroup (Fin s) R) : Ring R s ≃ₐ[R] Ring R s :=
  AlgEquiv.ofAlgHom (substitution R (A : Matrix (Fin s) (Fin s) R))
    (substitution R (↑(A⁻¹) : Matrix (Fin s) (Fin s) R))
    (by rw [← substitution_mul]; simp)
    (by rw [← substitution_mul]; simp)

end Toric.FullBook.LinearPolynomialMaps
