module
public import Toric.Semigroup

/-!
# Saturation (§1.3)

Saturation is relative to the stated ambient additive monoid. In the
normality criterion the correct ambient lattice is the group generated
by the semigroup, not an arbitrary larger lattice.
-/

@[expose] public noncomputable section

namespace Toric

variable {M : Type*} [AddCommMonoid M]

def IsSaturated (S : AddSubmonoid M) : Prop :=
  ∀ (m : M) (d : ℕ), 0 < d → d • m ∈ S → m ∈ S

def saturation (S : AddSubmonoid M) : AddSubmonoid M where
  carrier := {m | ∃ d : ℕ, 0 < d ∧ d • m ∈ S}
  zero_mem' := ⟨1, Nat.one_pos, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, Nat.mul_pos ha hb, ?_⟩
    rw [smul_add]
    apply S.add_mem
    · simpa only [mul_smul, mul_comm a b] using S.nsmul_mem hx b
    · simpa only [mul_smul] using S.nsmul_mem hy a

theorem le_saturation (S : AddSubmonoid M) : S ≤ saturation S :=
  fun _ h => ⟨1, Nat.one_pos, by simpa using h⟩

theorem saturation_isSaturated (S : AddSubmonoid M) : IsSaturated (saturation S) := by
  rintro m d hd ⟨e, he, h⟩
  exact ⟨e * d, Nat.mul_pos he hd, by simpa only [mul_smul] using h⟩

theorem saturation_le {S T : AddSubmonoid M} (hST : S ≤ T) (hT : IsSaturated T) :
    saturation S ≤ T := by
  rintro m ⟨d, hd, h⟩
  exact hT m d hd (hST h)

theorem saturated_iff_saturation_eq (S : AddSubmonoid M) :
    IsSaturated S ↔ saturation S = S := by
  constructor
  · intro h; exact le_antisymm (saturation_le le_rfl h) (le_saturation S)
  · intro h; rw [← h]; exact saturation_isSaturated S

@[simp] theorem saturation_idempotent (S : AddSubmonoid M) :
    saturation (saturation S) = saturation S :=
  (saturated_iff_saturation_eq _).mp (saturation_isSaturated S)

end Toric
