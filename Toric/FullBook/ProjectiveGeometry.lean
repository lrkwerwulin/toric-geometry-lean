module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Projective space and projectivity over an affine base

Projective space is the actual Proj of the standard polynomial grading.
Projectivity over an affine base is expressed by a closed immersion over
that base into a finite-dimensional projective space, the H-projective
form of Stacks' definition. No merely proper morphism is substituted.
-/

@[expose] public noncomputable section
namespace Toric.FullBook.ProjectiveGeometry

open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

universe u v
variable (R : Type u) [CommRing R]

/-- [source] Stacks constructions, projective space; CLS2011 [locator] §7.0.
[status] definition [scope] the usual total-degree grading of R[X_0,...,X_n]. -/
abbrev projectiveGrading (n : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

/-- [source] Stacks constructions, projective space; CLS2011 [locator] §7.0.
[status] definition [scope] actual projective n-space over Spec(R). -/
def projectiveSpace (n : ℕ) : Scheme := Proj (projectiveGrading R n)

/-- [source] Stacks constructions, projective space; CLS2011 [locator] §7.0.
[status] definition [scope] the actual inclusion of constants in degree zero. -/
def constantsInDegreeZero (n : ℕ) : R →+* projectiveGrading R n 0 where
  toFun a := ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C (Fin (n + 1)) a⟩
  map_zero' := by apply Subtype.ext; exact MvPolynomial.C_0
  map_one' := by apply Subtype.ext; exact MvPolynomial.C_1
  map_add' a b := by apply Subtype.ext; exact map_add MvPolynomial.C a b
  map_mul' a b := by apply Subtype.ext; exact map_mul MvPolynomial.C a b

/-- [source] Stacks constructions, projective space; CLS2011 [locator] §7.0.
[status] definition [scope] canonical structure morphism to the affine base. -/
def projectiveProjection (n : ℕ) : projectiveSpace R n ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (projectiveGrading R n) ≫
    Spec.map (CommRingCat.ofHom (constantsInDegreeZero R n))

/-- [source] Stacks morphisms, definition-projective (H-projective);
CLS2011 [locator] §7.0, projective morphisms over affine bases.
[status] definition [scope] finite projective-space embedding by an actual
closed immersion, commuting with the specified structure morphism. -/
def IsProjectiveOverAffine {X : Scheme} (f : X ⟶ Spec (CommRingCat.of R)) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projectiveSpace R n),
    IsClosedImmersion i ∧ i ≫ projectiveProjection R n = f

section GeneralProj
variable {S : Type v} [CommRing S] [Algebra R S]
variable (M : ℕ → Submodule R S) [GradedAlgebra M]

/-- [source] CLS2011 [locator] Theorem 7.0.9.
[status] statement [scope] the canonical Proj morphism for an actually
graded algebra finitely generated over its degree-zero algebra is projective. -/
def projProjectivityStatement : Prop :=
  Algebra.FiniteType (M 0) S → IsProjectiveOverAffine (M 0) (Proj.toSpecZero M)

end GeneralProj

/-- [source] CLS2011 [locator] Example 14.2.9, n=0.
[status] statement [scope] the actual canonical morphism P^0_R to Spec(R)
is an isomorphism, not just an unspecified isomorphism of the two schemes. -/
def projectiveZeroIsoStatement : Prop := IsIso (projectiveProjection R 0)

end Toric.FullBook.ProjectiveGeometry
