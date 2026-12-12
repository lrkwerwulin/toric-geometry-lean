module

public import Toric.FullBook.RectangularPolynomialMaps
public import Toric.FullBook.ProjectiveMatrixMaps

/-! # Actual Proj maps from split rectangular coordinate injections -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry

namespace Toric.FullBook.ProjectiveLinearEmbeddings

open RectangularPolynomialMaps
attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type*) [CommRing R] {s t : ℕ}

/-- [source] CLS2011 [locator] the local trivial-bundle calculation in Exercise 7.0.5.
[relation] the original rectangular coordinate injection with a specified left inverse.
[status] structure definition [scope] the splitting condition is the literal equation B*A=1 over R. -/
structure SplitInjection (s t : ℕ) where
  matrix : Matrix (Fin s) (Fin t) R
  retraction : Matrix (Fin t) (Fin s) R
  leftInverse : retraction * matrix = 1

/-- [source] CLS2011 [locator] the local projective map in Lemma 7.0.8(c); Mathlib Proj.map condition.
[relation] the image of the source irrelevant ideal contains the target irrelevant ideal.
[status] proved [scope] the preimage is explicitly obtained from the original retraction matrix. -/
theorem irrelevant_le_map (A : SplitInjection R s t) :
    HomogeneousIdeal.irrelevant (ProjectiveMatrixMaps.grading R t) ≤
      (HomogeneousIdeal.irrelevant (ProjectiveMatrixMaps.grading R s)).map
        (gradedSubstitution R A.matrix) := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro k hk p hp
  have hpre : substitution R A.retraction p ∈
      HomogeneousIdeal.irrelevant (ProjectiveMatrixMaps.grading R s) :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ hk (substitution_homogeneous R _ hp)
  have hmem := Ideal.mem_map_of_mem (gradedSubstitution R A.matrix).toRingHom hpre
  change substitution R A.matrix (substitution R A.retraction p) ∈ _ at hmem
  rw [substitution_rightInverse R A.matrix A.retraction A.leftInverse p] at hmem
  exact hmem

/-- [source] CLS2011 [locator] the local linear projective embedding in Lemma 7.0.8(c) and Exercise 7.0.5.
[relation] the actual morphism of standard polynomial Proj schemes is induced by the original rectangular matrix.
[status] construction [scope] irrelevant-ideal compatibility is proved; closed immersion remains a separate target. -/
def map (A : SplitInjection R s t) : ProjectiveMatrixMaps.space R t ⟶ ProjectiveMatrixMaps.space R s :=
  Proj.map (gradedSubstitution R A.matrix) (irrelevant_le_map R A)

/-- [source] CLS2011 [locator] coordinate pullback for the local map in Exercise 7.0.5.
[relation] the inverse image of a coordinate chart is the basic open of the corresponding original row form.
[status] proved [scope] equality of actual scheme opens, for every row. -/
theorem preimage_coordinate (A : SplitInjection R s t) (i : Fin s) :
    map R A ⁻¹ᵁ Proj.basicOpen (ProjectiveMatrixMaps.grading R s) (MvPolynomial.X i) =
      Proj.basicOpen (ProjectiveMatrixMaps.grading R t) (linearForm R A.matrix i) := by
  have hX : gradedSubstitution R A.matrix (MvPolynomial.X i) =
      linearForm R A.matrix i := substitution_X R _ i
  simpa only [map, hX, ProjectiveMatrixMaps.grading] using
    (Proj.map_preimage_basicOpen (gradedSubstitution R A.matrix)
      (irrelevant_le_map R A) (MvPolynomial.X i))

/-- [source] CLS2011 [locator] local geometric assertion underlying Lemma 7.0.8(c).
[relation] the constructed rectangular Proj map is a closed immersion.
[status] statement; unproved [scope] the actual matrix and map are fixed; the algebraic substitution surjectivity is separately proved. -/
def closedImmersionStatement (A : SplitInjection R s t) : Prop := IsClosedImmersion (map R A)

end Toric.FullBook.ProjectiveLinearEmbeddings
