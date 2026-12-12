module

public import Toric.FullBook.PolyhedronConeLattice
public import Toric.FullBook.ProjectiveGeometry
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Basic.Complex.Basic

/-! # The actual height-graded algebra S_P and its affine base -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory AlgebraicGeometry

namespace Toric.FullBook.PolyhedronConeAlgebra

open PolyhedronConeLattice

variable {n : ℕ} (H : Polyhedra.HalfspacePresentation n)

/-- [source] CLS2011 [locator] (7.1.3).
[relation] the complex semigroup algebra of actual integral cone points.
[status] construction [scope] height-zero recession characters are part of this ring. -/
abbrev Ring := AddMonoidAlgebra ℂ (coneMonoid H)

/-- [source] CLS2011 [locator] height grading following (7.1.3).
[relation] coefficients are supported on the monoid points of exactly the specified height.
[status] construction [scope] this is an internal grading of the actual semigroup algebra. -/
abbrev grading : ℕ → Submodule ℂ (Ring H) := AddMonoidAlgebra.gradeBy ℂ (height H)

/-- [source] CLS2011; Mathlib401d [locator] (7.1.3); AddMonoidAlgebra.gradeBy.gradedAlgebra.
[relation] actual direct-sum decomposition and multiplicative grading by natural height.
[status] proved construction [scope] relies on the already proved additive and nonnegative height map. -/
instance gradedAlgebra : GradedAlgebra (grading H) := AddMonoidAlgebra.gradeBy.gradedAlgebra (height H)

/-- [source] CLS2011 [locator] chi^m t^k in (7.1.3).
[relation] the canonical semigroup-algebra monomial at the specified integral point.
[status] construction [scope] its coefficient is exactly one. -/
def monomial (z : coneMonoid H) : Ring H := chi z

/-- [source] CLS2011 [locator] deg(chi^m t^k)=k after (7.1.3).
[relation] each canonical character lies in its exact height component.
[status] proved [scope] no grading compatibility remains an assumed target here. -/
theorem monomial_mem (z : coneMonoid H) : monomial H z ∈ grading H (height H z) :=
  AddMonoidAlgebra.single_mem_gradeBy _ _ _

/-- [source] CLS2011 [locator] (S_P)_0 after Theorem 7.1.13.
[relation] the actual semigroup algebra of recession lattice points.
[status] construction [scope] not replaced by the constant field when P is unbounded. -/
abbrev RecessionRing := AddMonoidAlgebra ℂ (recessionMonoid H)

/-- [source] CLS2011 [locator] degree-zero characters after Theorem 7.1.13.
[relation] the canonical monoid map into the multiplicative degree-zero algebra.
[status] construction [scope] every recession character is included with height zero. -/
def zeroCharacters : Multiplicative (recessionMonoid H) →* grading H 0 where
  toFun m := ⟨monomial H (zeroLift H m.toAdd), by
    simpa using monomial_mem H (zeroLift H m.toAdd)⟩
  map_one' := by
    apply Subtype.ext
    change chi (zeroLift H 0) = (1 : Ring H)
    rw [map_zero, chi_zero]
  map_mul' a b := by
    apply Subtype.ext
    change chi (zeroLift H (a.toAdd + b.toAdd)) =
      (chi (zeroLift H a.toAdd) : Ring H) * chi (zeroLift H b.toAdd)
    rw [map_add, chi_add]

/-- [source] CLS2011 [locator] (S_P)_0=C[C intersect M] after Theorem 7.1.13.
[relation] the actual algebra map prescribed on every recession character.
[status] construction [scope] its bijectivity is stated separately. -/
def zeroPieceMap : RecessionRing H →ₐ[ℂ] grading H 0 :=
  AddMonoidAlgebra.lift ℂ (grading H 0) (recessionMonoid H) (zeroCharacters H)

/-- [source] CLS2011 [locator] canonical zero-degree inclusion following Theorem 7.1.13.
[relation] the degree-zero map sends chi^m to chi^(m,0).
[status] proved [scope] fixes the chosen map, not only an abstract algebra isomorphism. -/
theorem zeroPieceMap_chi (m : recessionMonoid H) :
    ((zeroPieceMap H (chi m) : grading H 0) : Ring H) = monomial H (zeroLift H m) := by
  simp [zeroPieceMap, chi, AddMonoidAlgebra.lift_single, zeroCharacters]

/-- [source] CLS2011 [locator] (S_P)_0=C[C intersect M] after Theorem 7.1.13.
[relation] bijectivity of the specified degree-zero map.
[status] statement; unproved [scope] no arbitrary degree-zero isomorphism is supplied as data. -/
def zeroPieceStatement : Prop := Function.Bijective (zeroPieceMap H)

/-- [source] CLS2011 [locator] finite generation implicit in (7.1.3) and Theorem 7.0.9.
[relation] the actual cone algebra is finite type over its actual degree-zero algebra.
[status] statement; unproved [scope] the lattice-polyhedron assumptions ensure rationality of the homogenized cone. -/
def finiteGenerationStatement : Prop :=
  Polyhedra.LatticePolyhedron H.carrier →
    Toric.CLS.Chapter02.Polytopes.FullDimensional H.carrier →
      Algebra.FiniteType (grading H 0) (Ring H)

/-- [source] CLS2011 [locator] Theorem 7.1.13.
[relation] actual Proj of the height-graded ring.
[status] construction [scope] comparison with the normal-fan scheme is a separate statement. -/
def space : Scheme := Proj (grading H)

/-- [source] CLS2011 [locator] U_P=Spec((S_P)_0) after Theorem 7.1.13.
[relation] spectrum of the actual recession semigroup algebra.
[status] construction [scope] identification with the quotient-lattice toric U_P is a separate geometric comparison. -/
def affineBase : Scheme := Spec (CommRingCat.of (RecessionRing H))

/-- [source] CLS2011 [locator] the morphism after Theorem 7.1.13.
[relation] canonical Proj projection composed with the specified degree-zero inclusion.
[status] construction [scope] no choice of an unrelated morphism to an affine variety. -/
def projection : space H ⟶ affineBase H :=
  Proj.toSpecZero (grading H) ≫ Spec.map (CommRingCat.ofHom (zeroPieceMap H).toRingHom)

/-- [source] CLS2011 [locator] Theorem 7.1.10(b), second proof after 7.1.13.
[relation] the exact constructed Proj morphism is projective over the recession algebra.
[status] statement; unproved [scope] the base is fixed and the embedding must commute with this morphism. -/
def projectivityStatement : Prop := Polyhedra.LatticePolyhedron H.carrier →
  Toric.CLS.Chapter02.Polytopes.FullDimensional H.carrier →
    ProjectiveGeometry.IsProjectiveOverAffine (RecessionRing H) (projection H)

end Toric.FullBook.PolyhedronConeAlgebra
