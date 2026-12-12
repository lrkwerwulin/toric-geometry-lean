module

public import Toric.FullBook.DiagonalGIT
public import Toric.FullBook.ExternalGrading
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Tactic.Ring

/-!
# The semi-invariant section ring

Each graded component consists of the actual semi-invariant polynomials.
The ring is their external direct sum: a torsion or zero character must not
identify different degrees. Its multiplication, internal grading and degree
zero algebra are constructed, not requested as input hypotheses.
-/

@[expose] public noncomputable section
namespace Toric.FullBook.GITSectionRing

open DirectSum DiagonalGIT
open scoped Classical
universe u
variable {A : Type u} [AddCommGroup A] {r : ℕ}

theorem characterValue_add (χ ψ : A) (g : DiagonalGroup A) :
    characterValue (χ + ψ) g = characterValue χ g * characterValue ψ g := by
  change g (Multiplicative.ofAdd χ * Multiplicative.ofAdd ψ) = _
  exact g.map_mul _ _

/-- [source] CLS2011 [locator] equation (14.1.2), Lemma 14.1.1(b).
[status] definition [scope] the actual complex vector space of polynomials
transforming by the d-th power of the given character. -/
def semiInvariantModule (δ : (Fin r → ℤ) →+ A) (χ : A) (d : ℕ) :
    Submodule ℂ (CoordinateRing r) where
  carrier := {F | IsSemiInvariant δ (d • χ) F}
  zero_mem' := by intro g p; simp
  add_mem' := by
    intro F H hF hH g p
    rw [MvPolynomial.eval_add, hF g p, hH g p, MvPolynomial.eval_add, mul_add]
  smul_mem' := by
    intro c F hF g p
    rw [MvPolynomial.smul_eval, hF g p, MvPolynomial.smul_eval]
    ring

instance semiInvariantGradedMonoid (δ : (Fin r → ℤ) →+ A) (χ : A) :
    SetLike.GradedMonoid (semiInvariantModule δ χ) where
  one_mem := by
    intro g p
    simp [characterValue]
  mul_mem := by
    intro d e F H hF hH g p
    rw [MvPolynomial.eval_mul, hF g p, hH g p, MvPolynomial.eval_mul,
      add_nsmul, characterValue_add]
    simp only [Units.val_mul]
    ring

/-- [source] CLS2011 [locator] equation (14.1.2).
[status] definition [scope] actual external direct-sum ring of semi-invariants,
with its inherited complex algebra structure. -/
abbrev SectionRing (δ : (Fin r → ℤ) →+ A) (χ : A) :=
  ExternalGrading.Ring ℂ (semiInvariantModule δ χ)

/-- [source] CLS2011 [locator] equation (14.1.2).
[status] definition [scope] the degree-d submodule inside the constructed ring. -/
def grading (δ : (Fin r → ℤ) →+ A) (χ : A) : ℕ → Submodule ℂ (SectionRing δ χ) :=
  ExternalGrading.piece ℂ (semiInvariantModule δ χ)

instance gradingIsGradedAlgebra (δ : (Fin r → ℤ) →+ A) (χ : A) :
    GradedAlgebra (grading δ χ) :=
  ExternalGrading.pieceGradedAlgebra ℂ (semiInvariantModule δ χ)

/-- [source] CLS2011 [locator] §14.1, the homogeneous section inclusion.
[status] definition [scope] sends a semi-invariant polynomial to its own
degree component of R_chi, preserving degree even when chi has finite order. -/
def homogeneousSection (δ : (Fin r → ℤ) →+ A) (χ : A) (d : ℕ) :
    semiInvariantModule δ χ d →ₗ[ℂ] SectionRing δ χ :=
  DirectSum.lof ℂ ℕ (fun i => semiInvariantModule δ χ i) d

/-- [source] CLS2011 [locator] §14.1, the invariant coordinate algebra (R_chi)_0.
[status] definition [scope] the actual subalgebra of weight-zero polynomial
sections; the character is killed by the explicit zero degree. -/
def zeroAlgebra (δ : (Fin r → ℤ) →+ A) (χ : A) : Subalgebra ℂ (CoordinateRing r) :=
  ExternalGrading.zeroAlgebra ℂ (semiInvariantModule δ χ)

@[simp] theorem mem_zeroAlgebra (δ : (Fin r → ℤ) →+ A) (χ : A) (F : CoordinateRing r) :
    F ∈ zeroAlgebra δ χ ↔ IsSemiInvariant δ 0 F := by
  change IsSemiInvariant δ (0 • χ) F ↔ _
  simp

/-- [source] CLS2011 [locator] §14.1, identification of the degree-zero algebra.
[status] definition [scope] the canonical inclusion into the degree-zero
piece of the external ring, as an actual algebra homomorphism. -/
def zeroPieceMap (δ : (Fin r → ℤ) →+ A) (χ : A) :
    zeroAlgebra δ χ →ₐ[ℂ] grading δ χ 0 :=
  ExternalGrading.zeroPieceMap ℂ (semiInvariantModule δ χ)

/-- [source] CLS2011 [locator] §14.1, (R_chi)_0 = C[x]^G.
[status] proved [scope] canonical algebra equivalence between the actual
invariant polynomial algebra and the actual internal degree-zero component. -/
def zeroPieceEquiv (δ : (Fin r → ℤ) →+ A) (χ : A) :
    zeroAlgebra δ χ ≃ₐ[ℂ] grading δ χ 0 :=
  ExternalGrading.zeroPieceEquiv ℂ (semiInvariantModule δ χ)

/-- [source] CLS2011 [locator] Lemma 14.1.10.
[status] statement [scope] finite generation of the actual section ring.
The character group is finitely generated and its coordinate presentation
is surjective, as required for the algebraic diagonal group in the source. -/
def finiteGenerationStatement [AddGroup.FG A] (δ : (Fin r → ℤ) →+ A) (χ : A) : Prop :=
  Function.Surjective δ → Algebra.FiniteType ℂ (SectionRing δ χ)

end Toric.FullBook.GITSectionRing
