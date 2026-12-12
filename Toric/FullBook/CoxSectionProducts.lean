module

public import Toric.FullBook.CoxSectionRing
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # Multiplication between the actual Cox section-ring components -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric.FanoMirrorStatements
open scoped TensorProduct

namespace Toric.FullBook.CoxSectionProducts

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)
variable (α : CoxRing.DegreeGroup R) (i j : ℕ)

/-- [source] CLS2011 [locator] multiplication in the section ring, Exercise 5.4.6.
[relation] the literal Cox polynomial product in components i and j lies in component i+j.
[status] proved construction [scope] external integer indices are retained even when Cox classes coincide. -/
def product (s : CoxSectionRing.family R α i) (t : CoxSectionRing.family R α j) :
    CoxSectionRing.family R α (i + j) :=
  ⟨s.val * t.val, SetLike.GradedMul.mul_mem (A := CoxSectionRing.family R α) s.property t.property⟩

/-- [source] CLS2011 [locator] Exercise 5.4.6, multiplication of homogeneous components.
[relation] the actual component product is complex bilinear.
[status] proved construction [scope] uses the inherited submodule structures of the actual Cox ring. -/
def bilinear : CoxSectionRing.family R α i →ₗ[ℂ]
    CoxSectionRing.family R α j →ₗ[ℂ] CoxSectionRing.family R α (i + j) where
  toFun s := {
    toFun := product R α i j s
    map_add' t u := Subtype.ext (mul_add s.val t.val u.val)
    map_smul' c t := Subtype.ext (mul_smul_comm c s.val t.val) }
  map_add' s t := by
    apply LinearMap.ext
    intro u
    exact Subtype.ext (add_mul s.val t.val u.val)
  map_smul' c s := by
    apply LinearMap.ext
    intro t
    exact Subtype.ext (smul_mul_assoc c s.val t.val)

/-- [source] CLS2011 [locator] S_alpha tensor S_(k alpha) to S_((k+1)alpha), Exercise 5.4.6.
[relation] the actual linear map induced by polynomial multiplication of the specified components.
[status] construction [scope] tensor product is over C; this map is not assumed surjective. -/
def tensor : (CoxSectionRing.family R α i ⊗[ℂ] CoxSectionRing.family R α j) →ₗ[ℂ]
    CoxSectionRing.family R α (i + j) := TensorProduct.lift (bilinear R α i j)

/-- [source] CLS2011 [locator] multiplication map in Exercise 5.4.6.
[relation] the specified tensor map sends each pure tensor to the actual polynomial product.
[status] proved [scope] an equality in the specified homogeneous component. -/
theorem tensor_tmul (s : CoxSectionRing.family R α i) (t : CoxSectionRing.family R α j) :
    tensor R α i j (s ⊗ₜ[ℂ] t) = product R α i j s t := by
  rfl

/-- [source] CLS2011 [locator] Exercise 5.4.6, hint.
[relation] degree-one generation implies surjectivity of every successive component multiplication map.
[status] statement; unproved [scope] no converse without a degree-zero scalar condition is asserted. -/
def generationSurjectivityStatement : Prop :=
  CoxSectionRing.GeneratedInDegreeOne R α →
    ∀ k : ℕ, Function.Surjective (tensor R α 1 k)

end Toric.FullBook.CoxSectionProducts
