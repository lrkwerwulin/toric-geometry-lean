module
public import Toric.Binomial

/-!
# The coordinate algebra `k[ℕA]` (§1.1)

The affine semigroup is the image of the exponent map. The polynomial
presentation is related to that actual subtype, rather than merely to an
isomorphic abstract range algebra.
-/

@[expose] public noncomputable section

namespace Toric

variable {k : Type*} [CommRing k] {ι : Type*} {n : ℕ}

abbrev generatedSemigroup (A : ι → Lattice n) : AddSubmonoid (Lattice n) :=
  AddMonoidHom.mrange (exponentMap A)

theorem generator_mem (A : ι → Lattice n) (i : ι) : A i ∈ generatedSemigroup A :=
  ⟨Finsupp.single i 1, by simp⟩

theorem generatedSemigroup_eq_closure (A : ι → Lattice n) :
    generatedSemigroup A = AddSubmonoid.closure (Set.range A) := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    change (u.sum fun i d => d • A i) ∈ _
    exact AddSubmonoid.sum_mem _ fun i _ =>
      AddSubmonoid.nsmul_mem _
        (show A i ∈ AddSubmonoid.closure (Set.range A) from
          AddSubmonoid.subset_closure ⟨i, rfl⟩) _
  · apply AddSubmonoid.closure_le.mpr
    rintro _ ⟨i, rfl⟩
    exact generator_mem A i

def affineSemigroupOf [Finite ι] (A : ι → Lattice n) : AffineSemigroup n where
  toAddSubmonoid := generatedSemigroup A
  fg := (AddSubmonoid.fg_iff _).mpr
    ⟨Set.range A, (generatedSemigroup_eq_closure A).symm, Set.finite_range A⟩

def presentation (A : ι → Lattice n) :
    MvPolynomial ι k →ₐ[k] AddMonoidAlgebra k (generatedSemigroup A) :=
  algebraMapOf (exponentMap A).mrangeRestrict

theorem presentation_surjective (A : ι → Lattice n) :
    Function.Surjective (presentation (k := k) A) :=
  algebraMapOf_surjective _ (exponentMap A).mrangeRestrict_surjective

def semigroupEmbedding (A : ι → Lattice n) :
    AddMonoidAlgebra k (generatedSemigroup A) →ₐ[k] AddMonoidAlgebra k (Lattice n) :=
  algebraMapOf (generatedSemigroup A).subtype

theorem semigroupEmbedding_injective (A : ι → Lattice n) :
    Function.Injective (semigroupEmbedding (k := k) A) :=
  algebraMapOf_injective _ Subtype.val_injective

theorem embedding_comp_presentation (A : ι → Lattice n) :
    (semigroupEmbedding (k := k) A).comp (presentation A) = monomialMap A := by
  change (algebraMapOf (generatedSemigroup A).subtype).comp
    (algebraMapOf (exponentMap A).mrangeRestrict) = algebraMapOf (exponentMap A)
  rw [← algebraMapOf_comp]
  rfl

theorem presentation_ker (A : ι → Lattice n) :
    RingHom.ker (presentation (k := k) A) = toricIdeal A := by
  ext p
  simp only [toricIdeal, RingHom.mem_ker]
  rw [← embedding_comp_presentation A, AlgHom.comp_apply,
    map_eq_zero_iff _ (semigroupEmbedding_injective A)]

def quotientEquivSemigroupAlgebra (A : ι → Lattice n) :
    (MvPolynomial ι k ⧸ toricIdeal A) ≃ₐ[k] AddMonoidAlgebra k (generatedSemigroup A) :=
  (Ideal.quotientEquivAlgOfEq k (presentation_ker A).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (presentation_surjective A))

theorem toricIdeal_eq_span_binomials (A : ι → Lattice n) :
    toricIdeal (k := k) A = relationIdeal (exponentMap A) := by
  rw [← presentation_ker A]
  change RingHom.ker (algebraMapOf (k := k) (exponentMap A).mrangeRestrict) = _
  rw [ker_eq_relationIdeal_of_surjective _ (exponentMap A).mrangeRestrict_surjective]
  simp only [relationIdeal, Subtype.ext_iff]
  rfl

end Toric
