module

public import Toric.FullBook.LinearPolynomialMaps

/-! # Linear substitutions between polynomial rings with different coordinate counts -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MvPolynomial

namespace Toric.FullBook.RectangularPolynomialMaps

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type*) [CommRing R] {s t u : ℕ}

/-- [source] CLS2011 [locator] the local linear maps underlying Lemma 7.0.8(c) and Exercise 7.0.5.
[relation] the ith row of the original rectangular matrix is the ith homogeneous coordinate linear form.
[status] construction [scope] source and target coordinate counts may differ. -/
def linearForm (A : Matrix (Fin s) (Fin t) R) (i : Fin s) : LinearPolynomialMaps.Ring R t :=
  ∑ j, C (A i j) * X j

/-- [source] CLS2011 [locator] the local projective map of Lemma 7.0.8(c).
[relation] each row form of a rectangular matrix is homogeneous of degree one.
[status] proved [scope] zero rows are allowed. -/
theorem linearForm_homogeneous (A : Matrix (Fin s) (Fin t) R) (i : Fin s) :
    (linearForm R A i).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  exact MvPolynomial.isHomogeneous_C_mul_X _ _

/-- [source] CLS2011 [locator] polynomial pullback underlying the local map in Exercise 7.0.5.
[relation] the actual polynomial algebra homomorphism sends each variable to its specified row form.
[status] construction [scope] no rank or splitting condition is needed to define the polynomial map. -/
def substitution (A : Matrix (Fin s) (Fin t) R) :
    LinearPolynomialMaps.Ring R s →ₐ[R] LinearPolynomialMaps.Ring R t :=
  MvPolynomial.aeval (linearForm R A)

/-- [source] CLS2011 [locator] the coordinate formula for the local map of Lemma 7.0.8(c).
[relation] variable pullbacks are exactly the original row forms.
[status] proved [scope] fixes the rectangular-matrix convention. -/
@[simp] theorem substitution_X (A : Matrix (Fin s) (Fin t) R) (i : Fin s) :
    substitution R A (X i) = linearForm R A i := by simp [substitution]

/-- [source] CLS2011 [locator] linear projective maps over their original affine base.
[relation] rectangular substitution preserves scalar coefficients.
[status] proved [scope] actual R-algebra map. -/
@[simp] theorem substitution_C (A : Matrix (Fin s) (Fin t) R) (c : R) :
    substitution R A (C c) = C c := by simp [substitution]

/-- [source] CLS2011 [locator] identity map in the local calculation for Exercise 7.0.5.
[relation] identity matrix gives the identity algebra map.
[status] proved [scope] includes arbitrary finite coordinate count. -/
@[simp] theorem substitution_one :
    substitution R (1 : Matrix (Fin s) (Fin s) R) = AlgHom.id R _ := by
  ext i
  simp [linearForm, Matrix.one_apply]

/-- [source] CLS2011 [locator] contravariant coordinate pullback in Lemma 7.0.8(c).
[relation] rectangular matrix multiplication corresponds to reverse composition of polynomial maps.
[status] proved [scope] all three coordinate counts are independent. -/
theorem substitution_mul (A : Matrix (Fin s) (Fin t) R) (B : Matrix (Fin t) (Fin u) R) :
    substitution R (A * B) = (substitution R B).comp (substitution R A) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [substitution_X, AlgHom.comp_apply, substitution_X]
  simp only [linearForm, map_sum, map_mul, substitution_C, substitution_X]
  simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- [source] CLS2011 [locator] homogeneous coordinates in the local proof of Exercise 7.0.5.
[relation] rectangular substitution preserves every homogeneous degree.
[status] proved [scope] degree compatibility follows from the actual linear forms. -/
theorem substitution_homogeneous (A : Matrix (Fin s) (Fin t) R) {k : ℕ}
    {p : LinearPolynomialMaps.Ring R s} (hp : p.IsHomogeneous k) :
    (substitution R A p).IsHomogeneous k := by
  simpa only [substitution, one_mul] using hp.aeval (linearForm R A) (linearForm_homogeneous R A)

/-- [source] CLS2011 [locator] graded coordinate map for Lemma 7.0.8(c).
[relation] the original rectangular substitution is bundled as a degree-preserving graded ring map.
[status] construction [scope] standard total-degree polynomial gradings. -/
def gradedSubstitution (A : Matrix (Fin s) (Fin t) R) :
    (MvPolynomial.homogeneousSubmodule (Fin s) R) →+*ᵍ
      (MvPolynomial.homogeneousSubmodule (Fin t) R) where
  __ := (substitution R A).toRingHom
  map_mem hp := substitution_homogeneous R A hp

/-- [source] CLS2011 [locator] split local surjection in Exercise 7.0.5.
[relation] a left inverse for the coordinate injection gives an explicit right inverse to polynomial pullback.
[status] proved [scope] the equality B*A=1 is over the original coefficient ring. -/
theorem substitution_rightInverse (A : Matrix (Fin s) (Fin t) R)
    (B : Matrix (Fin t) (Fin s) R) (h : B * A = 1) :
    Function.RightInverse (substitution R B) (substitution R A) := by
  intro p
  change ((substitution R A).comp (substitution R B)) p = p
  rw [← substitution_mul, h, substitution_one]
  rfl

/-- [source] CLS2011 [locator] affine coordinate-ring surjection underlying Lemma 7.0.8(c).
[relation] the original polynomial pullback of a split coordinate injection is surjective.
[status] proved [scope] an explicit preimage is substitution by B. -/
theorem substitution_surjective (A : Matrix (Fin s) (Fin t) R)
    (B : Matrix (Fin t) (Fin s) R) (h : B * A = 1) :
    Function.Surjective (substitution R A) :=
  (substitution_rightInverse R A B h).surjective

end Toric.FullBook.RectangularPolynomialMaps
