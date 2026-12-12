module
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.GroupTheory.Finiteness

/-!
# Lattices and affine semigroups (§1.1)

We choose coordinates for lattices: `Lattice n = Fin n → ℤ`. An affine
semigroup is a finitely generated additive submonoid of a lattice. In
particular, cancellation and torsion-freeness are inherited, not axiomatized.
-/

@[expose] public noncomputable section

namespace Toric

abbrev Lattice (n : ℕ) := Fin n → ℤ

structure AffineSemigroup (n : ℕ) where
  toAddSubmonoid : AddSubmonoid (Lattice n)
  fg : toAddSubmonoid.FG

namespace AffineSemigroup

variable {n : ℕ} (S : AffineSemigroup n)

instance : CoeSort (AffineSemigroup n) (Type) := ⟨fun S => S.toAddSubmonoid⟩

instance : AddCommMonoid S := inferInstanceAs (AddCommMonoid S.toAddSubmonoid)

instance : IsCancelAdd S :=
  inferInstanceAs (IsCancelAdd S.toAddSubmonoid)

instance : AddMonoid.FG S := (AddMonoid.fg_iff_addSubmonoid_fg _).mpr S.fg

instance : UniqueSums S :=
  UniqueSums.of_injective_addHom S.toAddSubmonoid.subtype.toAddHom
    Subtype.val_injective inferInstance

abbrev Algebra (k : Type*) [CommSemiring k] := AddMonoidAlgebra k S

instance {k : Type*} [CommRing k] : Algebra.FiniteType k (S.Algebra k) :=
  inferInstanceAs (Algebra.FiniteType k (AddMonoidAlgebra k S))

instance {k : Type*} [CommRing k] [IsDomain k] : IsDomain (S.Algebra k) :=
  inferInstanceAs (IsDomain (AddMonoidAlgebra k S))

end AffineSemigroup

section MonoidAlgebra

variable {k M N P : Type*} [CommSemiring k]
variable [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]

/-- The character monomial with exponent `m`. -/
def chi (m : M) : AddMonoidAlgebra k M := AddMonoidAlgebra.single m 1

@[simp] theorem chi_zero : chi (k := k) (0 : M) = 1 := by
  simp [chi, AddMonoidAlgebra.one_def]

@[simp] theorem chi_add (m m' : M) :
    chi (k := k) (m + m') = chi m * chi m' := by
  simp [chi, AddMonoidAlgebra.single_mul_single]

@[simp] theorem chi_nsmul (d : ℕ) (m : M) :
    chi (k := k) (d • m) = chi m ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [succ_nsmul, chi_add, ih, pow_succ]

/-- Covariance of semigroup algebras; on affine spectra this is contravariant. -/
def algebraMapOf (f : M →+ N) : AddMonoidAlgebra k M →ₐ[k] AddMonoidAlgebra k N :=
  AddMonoidAlgebra.mapDomainAlgHom k k f

@[simp] theorem algebraMapOf_chi (f : M →+ N) (m : M) :
    algebraMapOf (k := k) f (chi m) = chi (f m) := by
  simp [algebraMapOf, chi]

@[simp] theorem algebraMapOf_id :
    algebraMapOf (k := k) (AddMonoidHom.id M) = AlgHom.id k _ := by
  ext; simp [algebraMapOf]

theorem algebraMapOf_comp (f : M →+ N) (g : N →+ P) :
    algebraMapOf (k := k) (g.comp f) = (algebraMapOf g).comp (algebraMapOf f) := by
  ext; simp [algebraMapOf]

theorem algebraMapOf_injective (f : M →+ N) (hf : Function.Injective f) :
    Function.Injective (algebraMapOf (k := k) f) :=
  AddMonoidAlgebra.mapDomain_injective hf

theorem algebraMapOf_surjective (f : M →+ N) (hf : Function.Surjective f) :
    Function.Surjective (algebraMapOf (k := k) f) := by
  intro p
  induction p using AddMonoidAlgebra.induction_on with
  | of n =>
    obtain ⟨m, rfl⟩ := hf n
    exact ⟨chi m, algebraMapOf_chi f m⟩
  | add p q hp hq =>
    obtain ⟨p, rfl⟩ := hp
    obtain ⟨q, rfl⟩ := hq
    exact ⟨p + q, map_add _ _ _⟩
  | smul c p hp =>
    obtain ⟨p, rfl⟩ := hp
    exact ⟨c • p, map_smul _ _ _⟩

end MonoidAlgebra

end Toric
