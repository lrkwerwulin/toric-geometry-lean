module

public import Toric.FullBook.ExternalGrading
public import Toric.FullBook.ProjectiveGeometry

/-!
# Veronese rings and their Proj comparison

The q-th Veronese ring is the actual external sum of the original pieces
of degrees q*d. The natural inclusion into the original ring, the new
grading, and the map to the original degree-zero spectrum are constructed.
The Proj isomorphism target specifies both its base map and the contraction
of prime ideals, rather than requesting an arbitrary scheme isomorphism.
-/

@[expose] public noncomputable section
namespace Toric.FullBook.Veronese

open AlgebraicGeometry CategoryTheory DirectSum
universe u v
variable (R : Type u) [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
variable (M : ℕ → Submodule R S) [GradedAlgebra M]

/-- [source] CLS2011 [locator] §14.2, R^[q].
[status] definition [scope] the original homogeneous pieces of degrees q*d. -/
def family (q d : ℕ) : Submodule R S := M (q * d)

instance familyGradedMonoid (q : ℕ) : SetLike.GradedMonoid (family R M q) where
  one_mem := by simpa [family] using (SetLike.GradedOne.one_mem (A := M))
  mul_mem := by
    intro d e a b ha hb
    change a ∈ M (q * d) at ha
    change b ∈ M (q * e) at hb
    change a * b ∈ M (q * (d + e))
    rw [Nat.mul_add]
    exact SetLike.GradedMul.mul_mem ha hb

/-- [source] CLS2011 [locator] §14.2, R^[q].
[status] definition [scope] actual direct-sum ring; q>0 is required in
the inclusion/isomorphism statements, not hidden in an arbitrary choice. -/
abbrev Ring (q : ℕ) := ExternalGrading.Ring R (family R M q)

/-- [source] CLS2011 [locator] §14.2, the Veronese grading.
[status] definition [scope] internal degree d means original degree q*d. -/
def grading (q : ℕ) := ExternalGrading.piece R (family R M q)

instance gradingIsGradedAlgebra (q : ℕ) : GradedAlgebra (grading R M q) :=
  ExternalGrading.pieceGradedAlgebra R (family R M q)

/-- [source] CLS2011 [locator] §14.2, R^[q] included in R.
[status] definition [scope] the actual algebra map summing the original coefficients. -/
def inclusion (q : ℕ) : Ring R M q →ₐ[R] S :=
  DirectSum.coeAlgHom (family R M q)

/-- [source] CLS2011 [locator] §14.2, Veronese subring.
[status] statement [scope] injectivity for strictly positive q, including
non-Noetherian graded rings. At q=0 the external grading repeats one piece. -/
def inclusionInjectiveStatement (q : ℕ) : Prop :=
  0 < q → Function.Injective (inclusion R M q)

/-- [source] CLS2011 [locator] Lemma 14.2.8, common degree-zero base.
[status] proved construction [scope] the actual canonical algebra isomorphism. -/
def zeroPieceEquiv (q : ℕ) : M 0 ≃ₐ[R] grading R M q 0 :=
  ExternalGrading.zeroPieceEquiv R (family R M q)

/-- [source] CLS2011 [locator] Lemma 14.2.8.
[status] definition [scope] the actual Proj of the Veronese ring. -/
def proj (q : ℕ) : Scheme := Proj (grading R M q)

/-- [source] CLS2011 [locator] Lemma 14.2.8, canonical base morphism.
[status] definition [scope] structure map to the original degree-zero spectrum. -/
def toSpecZero (q : ℕ) : proj R M q ⟶ Spec (CommRingCat.of (M 0)) :=
  Proj.toSpecZero (grading R M q) ≫
    Spec.map (CommRingCat.ofHom (zeroPieceEquiv R M q).toRingHom)

/-- [source] CLS2011 [locator] Lemma 14.2.8.
[status] statement [scope] the isomorphism is over the actual common base
and acts on prime ideals by the canonical inclusion's contraction. -/
def projIsoStatement (q : ℕ) : Prop :=
  0 < q → ∃ e : Proj M ≅ proj R M q,
    e.hom ≫ toSpecZero R M q = Proj.toSpecZero M ∧
    ∀ p : Proj M,
      (e.hom.base p).asHomogeneousIdeal.toIdeal =
        Ideal.comap (inclusion R M q).toRingHom p.asHomogeneousIdeal.toIdeal

end Toric.FullBook.Veronese
