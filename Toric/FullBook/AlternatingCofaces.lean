module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# Alternating differentials from coface identities

The cancellation proof is the finite-index argument used by Mathlib's
alternating face complex, applied directly to cofaces. Degeneracy maps
are not required, so it also applies to the book's strictly increasing
Cech indices. The coface identity is data to be proved by each concrete
construction; it is not postulated for the Cech complex.
-/

@[expose] public noncomputable section
namespace Toric.FullBook.AlternatingCofaces

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped BigOperators
universe u v
variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- [source] Mathlib alternating face complexes; CLS2011 [locator] Definitions 9.0.2 and 9.5.1.
[status] definition [scope] actual coface maps with the double-omission identity;
no degeneracies, and no already constructed complex, are required as input. -/
structure System where
  obj : ℕ → C
  coface : ∀ n, Fin (n + 2) → (obj n ⟶ obj (n + 1))
  relation : ∀ n (i : Fin (n + 2)) (j : Fin (n + 3)) (h : j.val ≤ i.val),
    coface n i ≫ coface (n + 1) j =
      coface n (j.castLT (lt_of_le_of_lt h i.is_lt)) ≫ coface (n + 1) i.succ

variable {C} (S : System C)

/-- [source] CLS2011 [locator] Definitions 9.0.2 and 9.5.1.
[status] definition [scope] literal alternating sum of the actual coface maps. -/
def differential (n : ℕ) : S.obj n ⟶ S.obj (n + 1) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • S.coface n i

/-- [source] Mathlib alternating-face cancellation proof; CLS2011 [locator] Exercise 9.0.2.
[status] proved [scope] pair the two orders of deleting two indices;
the only hypothesis is the explicit coface identity of the given system. -/
theorem differential_squared (n : ℕ) :
    differential S n ≫ differential S (n + 1) = 0 := by
  classical
  dsimp [differential]
  rw [sum_comp]
  simp only [comp_sum, ← Finset.sum_product']
  let P := Fin (n + 2) × Fin (n + 3)
  let T : Finset P := {ij : P | (ij.2 : ℕ) ≤ (ij.1 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl T, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ T → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right ij.1.is_lt), ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [T, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hij ⊢
    omega
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using! congr($(h).snd),
      by simpa [φ, Fin.castSucc_castLT] using! congr(Fin.castSucc $(h).fst)⟩
  · rintro ⟨i', j'⟩ hij'
    simp_rw [T, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(j'.pred ?_, Fin.castSucc i'), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hij'
    · simpa [T] using! Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i, j⟩ hij
    dsimp
    simp only [zsmul_comp, comp_zsmul, smul_smul, ← neg_smul]
    congr 1
    · simp only [φ, Fin.val_succ, Fin.val_castLT, pow_add, pow_one,
        mul_neg, neg_mul, neg_neg, mul_one]
      apply mul_comm
    · exact S.relation n i j (Finset.mem_filter.mp hij).2

/-- [source] CLS2011 [locator] Definitions 9.0.2 and 9.5.1.
[status] proved construction [scope] actual cochain complex obtained from
the differential and its proved square-zero law. -/
def complex : CochainComplex C ℕ :=
  CochainComplex.of S.obj (differential S) (differential_squared S)

end Toric.FullBook.AlternatingCofaces
