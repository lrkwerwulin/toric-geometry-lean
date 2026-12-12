module

public import Toric.FullBook.SheafFoundations
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# CLS 6.0.14--6.0.16: transition matrices and compatible local sections

Matrices live over the actual regular-function rings on overlaps. All maps
to a triple overlap are the actual restriction homomorphisms. Compatible
tuples form a constructed module over global regular functions. No geometric
total space or equivalence with its section sheaf is assumed in this module.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open scoped BigOperators

namespace Toric.FullBook.TransitionMatrices

variable (X : Scheme)

/-- [source] CLS2011 [locator] restrictions used in equation (6.0.2).
[relation] the actual ring homomorphism from sections on U to sections on V.
[status] construction [scope] the inclusion V subset U is explicit. -/
def restrictRing {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

/-- [source] CLS2011 [locator] scalar action on local regular sections in section 6.0.
[relation] restrict a global regular function to the indicated open.
[status] construction [scope] this fixes the scalar action on every local tuple. -/
def globalScalars (U : X.Opens) : Γ(X, ⊤) →+* Γ(X, U) := restrictRing X le_top

/-- [source] CLS2011 [locator] restriction of scalar multiples in section 6.0.
[relation] canonical module structure over global regular functions.
[status] constructed instance [scope] given by the specified restriction homomorphism. -/
instance sectionModule (U : X.Opens) : Module Γ(X, ⊤) Γ(X, U) :=
  Module.compHom Γ(X, U) (globalScalars X U)

/-- [source] CLS2011 [locator] restriction compatibility underlying equation (6.0.2).
[relation] restricting a restricted global scalar gives its direct restriction.
[status] proved [scope] follows from functoriality of the actual structure presheaf. -/
theorem restrict_globalScalars {U V : X.Opens} (h : V ≤ U) (f : Γ(X, ⊤)) :
    restrictRing X h (globalScalars X U f) = globalScalars X V f := by
  exact (congrArg (fun g : Γ(X, ⊤) ⟶ Γ(X, V) => g f)
    (X.presheaf.map_comp (homOfLE (show U ≤ ⊤ from le_top)).op (homOfLE h).op)).symm

/-- [source] CLS2011 [locator] local r-tuples in Proposition 6.0.16(b).
[relation] coordinatewise restriction as an actual linear map over global regular functions.
[status] construction [scope] no coordinate identification is supplied externally. -/
def restrictVector {U V : X.Opens} (h : V ≤ U) (r : ℕ) :
    (Fin r → Γ(X, U)) →ₗ[Γ(X, ⊤)] (Fin r → Γ(X, V)) where
  toFun s i := restrictRing X h (s i)
  map_add' s t := by funext i; exact map_add _ _ _
  map_smul' c s := by
    funext i
    change restrictRing X h (globalScalars X U c * s i) =
      globalScalars X V c * restrictRing X h (s i)
    rw [map_mul, restrict_globalScalars]

/-- [source] CLS2011 [locator] matrix action on local r-tuples, Proposition 6.0.16(b).
[relation] literal finite-sum matrix-vector multiplication as a global-section-linear map.
[status] construction [scope] coefficients and vector entries are sections over the same open. -/
def matrixAction (U : X.Opens) (r : ℕ) (A : Matrix (Fin r) (Fin r) Γ(X, U)) :
    (Fin r → Γ(X, U)) →ₗ[Γ(X, ⊤)] (Fin r → Γ(X, U)) where
  toFun s i := ∑ j, A i j * s j
  map_add' s t := by
    funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c s := by
    funext i
    change (∑ j, A i j * (globalScalars X U c * s j)) =
      globalScalars X U c * ∑ j, A i j * s j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- [source] CLS2011 [locator] triple overlaps in equation (6.0.2).
[relation] the triple intersection lies in the first overlap.
[status] proved [scope] actual lattice of opens. -/
theorem triple_le_first (U V W : X.Opens) : (U ⊓ V) ⊓ W ≤ U ⊓ V := inf_le_left

/-- [source] CLS2011 [locator] triple overlaps in equation (6.0.2).
[relation] the triple intersection lies in the second overlap.
[status] proved [scope] actual lattice of opens. -/
theorem triple_le_second (U V W : X.Opens) : (U ⊓ V) ⊓ W ≤ V ⊓ W :=
  le_inf (le_trans inf_le_left inf_le_right) inf_le_right

/-- [source] CLS2011 [locator] triple overlaps in equation (6.0.2).
[relation] the triple intersection lies in the outer overlap.
[status] proved [scope] actual lattice of opens. -/
theorem triple_le_outer (U V W : X.Opens) : (U ⊓ V) ⊓ W ≤ U ⊓ W :=
  le_inf (le_trans inf_le_left inf_le_left) inf_le_right

/-- [source] CLS2011 [locator] Definition 6.0.14(b), equation (6.0.2), Proposition 6.0.16.
[relation] actual invertible matrices of regular functions with diagonal, inverse and cocycle identities on the correct overlaps.
[status] structure definition [scope] the open cover may be infinite; affineness is a separate property and no total bundle is assumed. -/
structure Data (I : Type) (r : ℕ) where
  opens : I → X.Opens
  cover : ∀ x : X, ∃ i : I, x ∈ opens i
  transition : ∀ i j : I, Matrix.GeneralLinearGroup (Fin r) Γ(X, opens i ⊓ opens j)
  diagonal : ∀ i : I, transition i i = 1
  inverse : ∀ i j : I,
    Matrix.GeneralLinearGroup.map
      (restrictRing X (show opens i ⊓ opens j ≤ opens j ⊓ opens i from
        le_inf inf_le_right inf_le_left)) (transition j i) = (transition i j)⁻¹
  cocycle : ∀ i j k : I,
    Matrix.GeneralLinearGroup.map
      (restrictRing X (triple_le_outer X (opens i) (opens j) (opens k))) (transition i k) =
    Matrix.GeneralLinearGroup.map
      (restrictRing X (triple_le_first X (opens i) (opens j) (opens k))) (transition i j) *
    Matrix.GeneralLinearGroup.map
      (restrictRing X (triple_le_second X (opens i) (opens j) (opens k))) (transition j k)

variable {I : Type} {r : ℕ}

/-- [source] CLS2011 [locator] affine open cover in Proposition 6.0.16.
[relation] affineness of all actual opens in the transition data.
[status] definition [scope] not required merely to define compatible local sections. -/
def HasAffineCover (D : Data X I r) : Prop := ∀ i : I, IsAffineOpen (D.opens i)

/-- [source] CLS2011 [locator] Proposition 6.0.16(b), corrected by the author errata on p.252.
[relation] the actual product of local r-tuples of regular functions.
[status] construction [scope] entries lie in O_X(U_i), not in the unrelated global ring. -/
abbrev LocalFamilies (D : Data X I r) := ∀ i : I, Fin r → Γ(X, D.opens i)

/-- [source] CLS2011 [locator] Proposition 6.0.16(b).
[relation] the local transition matrix acts after restriction to the same overlap.
[status] construction [scope] the orientation is s_i=g_ij*s_j. -/
def transitionAction (D : Data X I r) (i j : I) :
    (Fin r → Γ(X, D.opens i ⊓ D.opens j)) →ₗ[Γ(X, ⊤)]
      (Fin r → Γ(X, D.opens i ⊓ D.opens j)) :=
  matrixAction X _ r (D.transition i j : Matrix (Fin r) (Fin r) _)

/-- [source] CLS2011 [locator] Proposition 6.0.16(b).
[relation] literal equality of restricted vectors under the prescribed transition matrix.
[status] definition [scope] all pairs of chart indices are tested. -/
def Compatible (D : Data X I r) (s : LocalFamilies X D) : Prop :=
  ∀ i j : I,
    restrictVector X (show D.opens i ⊓ D.opens j ≤ D.opens i from inf_le_left) r (s i) =
      transitionAction X D i j
        (restrictVector X (show D.opens i ⊓ D.opens j ≤ D.opens j from inf_le_right) r (s j))

/-- [source] CLS2011 [locator] Proposition 6.0.16(b), module of compatible local sections.
[relation] actual compatible tuples form a submodule of the product of local section modules.
[status] proved construction [scope] closure is proved from the specified restriction and transition linear maps. This has not yet been identified with sections of a geometric total space. -/
def compatibleModule (D : Data X I r) : Submodule Γ(X, ⊤) (LocalFamilies X D) where
  carrier := {s | Compatible X D s}
  zero_mem' := by intro i j; simp only [Pi.zero_apply, map_zero]
  add_mem' := by
    intro s t hs ht i j
    change restrictVector X inf_le_left r (s i + t i) =
      transitionAction X D i j (restrictVector X inf_le_right r (s j + t j))
    rw [map_add, map_add, map_add, hs i j, ht i j]
  smul_mem' := by
    intro c s hs i j
    change restrictVector X inf_le_left r (c • s i) =
      transitionAction X D i j (restrictVector X inf_le_right r (c • s j))
    rw [map_smul, map_smul, map_smul, hs i j]

end Toric.FullBook.TransitionMatrices
