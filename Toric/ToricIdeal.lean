module
public import Toric.Semigroup
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Monomial parametrizations and toric ideals (§1.1)

`monomialMap A` sends `X i` to `χ^(A i)`. Its kernel is prime, and its
binomials are exactly the additive relations between the exponents.
-/

@[expose] public noncomputable section

namespace Toric

variable {k : Type*} [CommRing k] {ι : Type*} {n : ℕ}

def exponentMap (A : ι → Lattice n) : (ι →₀ ℕ) →+ Lattice n :=
  (Finsupp.linearCombination ℕ A).toAddMonoidHom

@[simp] theorem exponentMap_single (A : ι → Lattice n) (i : ι) (d : ℕ) :
    exponentMap A (Finsupp.single i d) = d • A i :=
  Finsupp.linearCombination_single _ _ _

def monomialMap (A : ι → Lattice n) :
    MvPolynomial ι k →ₐ[k] AddMonoidAlgebra k (Lattice n) :=
  algebraMapOf (exponentMap A)

@[simp] theorem monomialMap_monomial (A : ι → Lattice n) (u : ι →₀ ℕ) (c : k) :
    monomialMap A (MvPolynomial.monomial u c) =
      AddMonoidAlgebra.single (exponentMap A u) c := by
  simp [monomialMap, algebraMapOf, MvPolynomial.monomial]

@[simp] theorem monomialMap_X (A : ι → Lattice n) (i : ι) :
    monomialMap (k := k) A (MvPolynomial.X i) = chi (A i) := by
  simp [MvPolynomial.X, chi]

theorem monomialMap_eq_aeval (A : ι → Lattice n) :
    monomialMap (k := k) A = MvPolynomial.aeval (fun i => chi (A i)) := by
  ext; simp

def toricIdeal (A : ι → Lattice n) : Ideal (MvPolynomial ι k) :=
  RingHom.ker (monomialMap (k := k) A)

instance toricIdeal_isPrime [IsDomain k] (A : ι → Lattice n) :
    (toricIdeal (k := k) A).IsPrime := RingHom.ker_isPrime _

theorem binomial_mem_toricIdeal [Nontrivial k] (A : ι → Lattice n)
    (u v : ι →₀ ℕ) :
    MvPolynomial.monomial u (1 : k) - MvPolynomial.monomial v 1 ∈ toricIdeal A ↔
      exponentMap A u = exponentMap A v := by
  simp only [toricIdeal, RingHom.mem_ker, map_sub, monomialMap_monomial, sub_eq_zero]
  constructor
  · intro h
    by_contra huv
    have := congrArg (fun p : AddMonoidAlgebra k (Lattice n) => p.coeff (exponentMap A u)) h
    simp [AddMonoidAlgebra.coeff_single, huv] at this
  · intro h; rw [h]

theorem monomial_not_mem_toricIdeal [Nontrivial k] (A : ι → Lattice n)
    (u : ι →₀ ℕ) {c : k} (hc : c ≠ 0) :
    MvPolynomial.monomial u c ∉ toricIdeal A := by
  simpa [toricIdeal, RingHom.mem_ker] using hc

/-- First isomorphism theorem: the coordinate algebra is the monomial subalgebra. -/
def quotientEquivMonomialAlgebra (A : ι → Lattice n) :
    (MvPolynomial ι k ⧸ toricIdeal A) ≃ₐ[k] (monomialMap (k := k) A).range :=
  Ideal.quotientKerEquivRange (monomialMap (k := k) A)

end Toric
