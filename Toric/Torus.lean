module
public import Toric.Semigroup
public import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# Torus points and characters (§1.1)

The use of units ensures that negative exponents are everywhere defined.
This file constructs monomial characters; it does not claim that every
abstract group homomorphism of complex points is an algebraic character.
-/

@[expose] public noncomputable section

namespace Toric

variable {k : Type*} [CommRing k] {n : ℕ}

abbrev Torus (k : Type*) [CommRing k] (n : ℕ) := Fin n → kˣ

def character (m : Lattice n) : Torus k n →* kˣ where
  toFun t := ∏ i, t i ^ m i
  map_one' := by simp
  map_mul' s t := by simp [mul_zpow, Finset.prod_mul_distrib]

@[simp] theorem character_apply (m : Lattice n) (t : Torus k n) :
    character m t = ∏ i, t i ^ m i := rfl

@[simp] theorem character_zero (t : Torus k n) : character 0 t = 1 := by
  simp [character]

theorem character_add (m m' : Lattice n) (t : Torus k n) :
    character (m + m') t = character m t * character m' t := by
  simp [character, zpow_add, Finset.prod_mul_distrib]

theorem character_neg (m : Lattice n) (t : Torus k n) :
    character (-m) t = (character m t)⁻¹ := by
  simp [character, Finset.prod_inv_distrib]

def oneParameter (v : Lattice n) : kˣ →* Torus k n where
  toFun z i := z ^ v i
  map_one' := by ext; simp
  map_mul' z w := by ext; simp [mul_zpow]

def pairing (m v : Lattice n) : ℤ := ∑ i, m i * v i

theorem character_oneParameter (m v : Lattice n) (z : kˣ) :
    character m (oneParameter v z) = z ^ pairing m v := by
  simp only [character_apply, oneParameter, pairing, MonoidHom.coe_mk,
    OneHom.coe_mk, ← zpow_mul]
  simp_rw [mul_comm (v _) (m _)]
  have hsum (s : Finset (Fin n)) :
      ∏ i ∈ s, z ^ (m i * v i) = z ^ ∑ i ∈ s, m i * v i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [hi, ih, zpow_add]
  exact hsum Finset.univ

/-- Evaluation of all characters at one torus point. -/
def torusEvaluation (t : Torus k n) : Multiplicative (Lattice n) →* k where
  toFun m := (character m.toAdd t : k)
  map_one' := by simp
  map_mul' m m' := by
    change (character (m.toAdd + m'.toAdd) t : k) = _
    rw [character_add, Units.val_mul]

def evaluateLaurent (t : Torus k n) : AddMonoidAlgebra k (Lattice n) →ₐ[k] k :=
  AddMonoidAlgebra.lift k k (Lattice n) (torusEvaluation t)

@[simp] theorem evaluateLaurent_chi (t : Torus k n) (m : Lattice n) :
    evaluateLaurent t (chi m) = (character m t : k) := by
  simp [evaluateLaurent, chi, torusEvaluation]

end Toric
