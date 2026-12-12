module
public import Toric.Points
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The algebraic torus action

The action is encoded by an algebra homomorphism into the tensor product
of coordinate rings. Its counit and coassociativity identities certify
regularity and the action laws, beyond the formulas on rational points.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace Toric

variable {k M S : Type*} [CommRing k] [AddCommMonoid M] [AddCommMonoid S]

def weightHom (w : S →+ M) :
    Multiplicative S →* (AddMonoidAlgebra k M ⊗[k] AddMonoidAlgebra k S) where
  toFun s := chi (w s.toAdd) ⊗ₜ[k] chi s.toAdd
  map_one' := by simp [Algebra.TensorProduct.one_def]
  map_mul' x y := by
    change chi (w (x.toAdd + y.toAdd)) ⊗ₜ[k] chi (x.toAdd + y.toAdd) = _
    simp [Algebra.TensorProduct.tmul_mul_tmul]

def weightCoaction (w : S →+ M) :
    AddMonoidAlgebra k S →ₐ[k] (AddMonoidAlgebra k M ⊗[k] AddMonoidAlgebra k S) :=
  AddMonoidAlgebra.lift k _ S (weightHom w)

@[simp] theorem weightCoaction_chi (w : S →+ M) (s : S) :
    weightCoaction (k := k) w (chi s) = chi (w s) ⊗ₜ[k] chi s := by
  simp [weightCoaction, chi, weightHom]

def augmentation : AddMonoidAlgebra k M →ₐ[k] k := AddMonoidAlgebra.lift k k M 1

@[simp] theorem augmentation_chi (m : M) : augmentation (k := k) (chi m) = 1 := by
  simp [augmentation, chi]

theorem coaction_counit (w : S →+ M) :
    (Algebra.TensorProduct.lid k (AddMonoidAlgebra k S)).toAlgHom.comp
      ((Algebra.TensorProduct.map augmentation (AlgHom.id k _)).comp (weightCoaction (k := k) w)) =
        AlgHom.id k (AddMonoidAlgebra k S) := by
  apply AddMonoidAlgebra.algHom_ext
  · intro s
    simp [chi, weightCoaction, weightHom, augmentation]
  · ext

theorem coaction_coassociative (w : S →+ M) :
    (Algebra.TensorProduct.assoc k k k (AddMonoidAlgebra k M)
      (AddMonoidAlgebra k M) (AddMonoidAlgebra k S)).toAlgHom.comp
      ((Algebra.TensorProduct.map (weightCoaction (k := k) (AddMonoidHom.id M))
        (AlgHom.id k _)).comp (weightCoaction (k := k) w)) =
    (Algebra.TensorProduct.map (AlgHom.id k _) (weightCoaction (k := k) w)).comp
      (weightCoaction (k := k) w) := by
  apply AddMonoidAlgebra.algHom_ext
  · intro s
    simp [chi, weightCoaction, weightHom]
  · ext

variable {n : ℕ}

theorem coaction_realizes_torusAction (S : AddSubmonoid (Lattice n)) (t : Torus k n)
    (p : SemigroupPoint k S) :
    (Algebra.TensorProduct.lift (evaluateLaurent t) (pointEquiv p)
      (fun _ _ => Commute.all _ _)).comp (weightCoaction S.subtype) =
        pointEquiv (torusAction S t p) := by
  apply AddMonoidAlgebra.algHom_ext
  · intro s
    simp [chi, weightCoaction, weightHom, pointEquiv, torusAction, restrictTorus, evaluateLaurent]
  · ext

end Toric
