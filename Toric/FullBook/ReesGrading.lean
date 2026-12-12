module

public import Toric.FullBook.ExternalGrading
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # The actual ideal-power Rees algebra and its grading

The degree d component is literally I^d. The direct sum keeps degrees
distinct even for nilpotent ideals or rings with zero divisors. This is the
Rees algebra used by the affine blowup definition in Stacks.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open DirectSum

namespace Toric.FullBook.ReesGrading

universe u
variable {R : Type u} [CommRing R] (I : Ideal R)

/-- [source] Stacks, algebra.tex [locator] definition-blow-up, first clause.
[relation] the degree d coefficient module is the actual ideal power I^d inside R.
[status] construction [scope] all commutative rings, including rings with zero divisors. -/
def coefficientPiece (d : ℕ) : Submodule R R := I ^ d

instance coefficientGradedMonoid : SetLike.GradedMonoid (coefficientPiece I) where
  one_mem := by simp [coefficientPiece]
  mul_mem := by
    intro i j a b ha hb
    change a * b ∈ I ^ (i + j)
    rw [pow_add]
    exact Ideal.mul_mem_mul ha hb

/-- [source] Stacks, algebra.tex [locator] definition-blow-up.
[relation] the actual external direct sum of ideal powers, with multiplication induced from R.
[status] construction [scope] distinct degrees are not collapsed into the ambient ring. -/
abbrev Ring := ExternalGrading.Ring R (coefficientPiece I)

/-- [source] Stacks, algebra.tex [locator] definition-blow-up, I^d placed in degree d.
[relation] the internal degree-d submodule of the constructed Rees ring.
[status] construction [scope] the grading is the actual range of the component inclusion. -/
def grading : ℕ → Submodule R (Ring I) := ExternalGrading.piece R (coefficientPiece I)

instance gradingIsGradedAlgebra : GradedAlgebra (grading I) :=
  ExternalGrading.pieceGradedAlgebra R (coefficientPiece I)

/-- [source] Stacks, algebra.tex [locator] homogeneous elements a^(d) in the Rees algebra.
[relation] the actual linear inclusion of I^d into the Rees direct sum.
[status] construction [scope] the underlying coefficient is retained in its specified degree. -/
def component (d : ℕ) : coefficientPiece I d →ₗ[R] Ring I :=
  DirectSum.lof R ℕ (fun j => coefficientPiece I j) d

/-- [source] Stacks, algebra.tex [locator] the homogeneous Rees component.
[relation] the constructed component inclusion has its image in the specified internal degree.
[status] proved [scope] a supporting membership law for the actual grading. -/
theorem component_mem (d : ℕ) (a : coefficientPiece I d) : component I d a ∈ grading I d :=
  ⟨a, rfl⟩

/-- [source] Stacks, algebra.tex [locator] I^0=R in definition-blow-up.
[relation] the canonical base-ring homomorphism into the actual degree-zero Rees subring.
[status] construction [scope] the map uses the canonical algebra structure and actual zero-piece inclusion. -/
def baseToZero : R →+* grading I 0 :=
  (ExternalGrading.zeroPieceMap R (coefficientPiece I)).toRingHom.comp
    (algebraMap R (ExternalGrading.zeroAlgebra R (coefficientPiece I)))

/-- [source] Stacks, algebra.tex [locator] degree zero of the Rees algebra.
[relation] the specified map identifies R with the degree-zero component.
[status] statement; unproved [scope] bijectivity concerns this canonical map, not a chosen ring isomorphism. -/
def degreeZeroStatement : Prop := Function.Bijective (baseToZero I)

/-- [source] Stacks, algebra.tex; Mathlib polynomial algebra [locator] Rees algebra embedded as sum a_d T^d.
[relation] the degree-d coefficient is sent to its actual polynomial monomial.
[status] construction [scope] no domain or reducedness hypothesis is imposed. -/
def componentPolynomial (d : ℕ) : coefficientPiece I d →ₗ[R] Polynomial R :=
  (Polynomial.monomial d).comp (coefficientPiece I d).subtype

/-- [source] Stacks, algebra.tex [locator] the usual polynomial realization of the Rees algebra.
[relation] the actual algebra map sending every degree-d element a to a T^d.
[status] construction [scope] multiplicativity follows from actual ideal-power multiplication and polynomial monomial multiplication. -/
def polynomialMap : Ring I →ₐ[R] Polynomial R :=
  DirectSum.toAlgebra R (fun d => coefficientPiece I d) (componentPolynomial I)
    (by change Polynomial.monomial 0 (1 : R) = 1; simp)
    (by
      intro i j a b
      change Polynomial.monomial (i + j) (a.val * b.val) =
        Polynomial.monomial i a.val * Polynomial.monomial j b.val
      rw [Polynomial.monomial_mul_monomial])

/-- [source] Stacks, algebra.tex [locator] the coefficient formula for the Rees polynomial embedding.
[relation] the polynomial map has the prescribed value on every homogeneous component.
[status] proved [scope] fixes the actual canonical map on all generators. -/
theorem polynomialMap_component (d : ℕ) (a : coefficientPiece I d) :
    polynomialMap I (component I d a) = Polynomial.monomial d a.val := by
  simp [polynomialMap, component, DirectSum.toAlgebra, DirectSum.lof_eq_of,
    DirectSum.toAddMonoid_of, componentPolynomial]

/-- [source] Stacks, algebra.tex; Mathlib Rees algebra [locator] polynomial coefficient characterization.
[relation] the image consists exactly of polynomials whose dth coefficient belongs to I^d, and the map is injective.
[status] statement; unproved [scope] this identifies the specified direct-sum and polynomial realizations, including nilpotent ideals. -/
def polynomialRealizationStatement : Prop :=
  Function.Injective (polynomialMap I) ∧
    Set.range (polynomialMap I) = {p : Polynomial R | ∀ d, p.coeff d ∈ I ^ d}

/-- [source] Stacks, algebra.tex [locator] definition-blow-up, notation a^(1).
[relation] an actual element of I included in degree one of the Rees algebra.
[status] construction [scope] the ideal-membership proof is explicit. -/
def degreeOne (a : I) : Ring I := component I 1 ⟨a.val, by simpa [coefficientPiece] using a.property⟩

/-- [source] Stacks, algebra.tex [locator] Rees algebra generated by its degree-one part.
[relation] the canonical degree-one elements generate the actual Rees algebra over R.
[status] statement; unproved [scope] the ideal may be infinitely generated. -/
def generatedInDegreeOneStatement : Prop :=
  Algebra.adjoin R (Set.range (degreeOne I)) = (⊤ : Subalgebra R (Ring I))

end Toric.FullBook.ReesGrading
