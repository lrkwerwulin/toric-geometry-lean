module
public import Toric.Gordan
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Gordan's lemma for dual cones

An independent proof for finite integral inequalities uses Dickson's
lemma. Positive and negative parts of a lattice vector, together with
nonnegative slack variables, turn the inequalities into a subtractive
submonoid of a finite power of `ℕ`.
-/

@[expose] public noncomputable section

namespace Toric

variable {n : ℕ} {ι : Type*} [Finite ι]

private abbrev LiftSpace (n : ℕ) (ι : Type*) :=
  (Fin n → ℕ) × (Fin n → ℕ) × (ι → ℕ)

private def differenceMap : LiftSpace n ι →+ Lattice n where
  toFun x i := (x.1 i : ℤ) - (x.2.1 i : ℤ)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp; ring

private def constraintMap (F : Lattice n →+ (ι → ℤ)) : LiftSpace n ι →+ (ι → ℤ) where
  toFun x j := F (differenceMap x) j - (x.2.2 j : ℤ)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp; ring

def nonnegativeSolutions (F : Lattice n →+ (ι → ℤ)) : AddSubmonoid (Lattice n) where
  carrier := {m | ∀ j, 0 ≤ F m j}
  zero_mem' := by simp
  add_mem' hx hy j := by simpa using add_nonneg (hx j) (hy j)

theorem nonnegativeSolutions_fg (F : Lattice n →+ (ι → ℤ)) :
    (nonnegativeSolutions F).FG := by
  let H := constraintMap F
  let K : AddSubmonoid (LiftSpace n ι) := AddMonoidHom.mker H
  have hK : K.FG := by
    apply AddSubmonoid.fg_of_subtractive
    intro x hx y hxy
    change H x = 0 at hx
    change H (x + y) = 0 at hxy
    change H y = 0
    simpa [map_add, hx] using hxy
  have heq : K.map differenceMap = nonnegativeSolutions F := by
    ext m
    constructor
    · rintro ⟨x, hx, rfl⟩ j
      have he : F (differenceMap x) j - (x.2.2 j : ℤ) = 0 := congrFun hx j
      omega
    · intro hm
      let x : LiftSpace n ι :=
        (fun i => (m i).toNat, (fun i => (-m i).toNat), fun j => (F m j).toNat)
      have hx : differenceMap x = m := by
        ext i
        change ((m i).toNat : ℤ) - ((-m i).toNat : ℤ) = m i
        omega
      refine ⟨x, ?_, hx⟩
      change constraintMap F x = 0
      ext j
      change F (differenceMap x) j - ((F m j).toNat : ℤ) = 0
      rw [hx, Int.toNat_of_nonneg (hm j), sub_self]
  rw [← heq]
  exact hK.map differenceMap

def inequalities {κ : Type*} (A : κ → Lattice n) : Lattice n →+ (κ → ℤ) where
  toFun m j := ∑ i, A j i * m i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add, Finset.sum_add_distrib]

omit [Finite ι] in
theorem dual_latticePoints_eq (A : ι → Lattice n) :
    latticePoints (dualCone (coneOf A)) = nonnegativeSolutions (inequalities A) := by
  ext m
  rw [mem_latticePoints, dualCone_coneOf]
  change (∀ j, 0 ≤ ∑ i, (A j i : ℝ) * (m i : ℝ)) ↔
    ∀ j, 0 ≤ ∑ i, A j i * m i
  constructor <;> intro h j <;> exact_mod_cast h j

/-- The form used to construct `U_σ`: `σ∨ ∩ M` is affine. -/
theorem dual_gordan (A : ι → Lattice n) :
    (latticePoints (dualCone (coneOf A))).FG := by
  rw [dual_latticePoints_eq]
  exact nonnegativeSolutions_fg _

theorem RationalPolyhedral.dual_latticePoints_fg {C : Cone n}
    (hC : RationalPolyhedral C) : (latticePoints (dualCone C)).FG := by
  obtain ⟨r, A, rfl⟩ := hC
  exact dual_gordan A

def RationalPolyhedral.dualAffineSemigroup {C : Cone n} (hC : RationalPolyhedral C) :
    AffineSemigroup n := ⟨latticePoints (dualCone C), hC.dual_latticePoints_fg⟩

end Toric
