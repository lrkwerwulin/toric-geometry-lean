module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# The actual ideal-torsion functor and the local cohomology comparison

CLS §9.5 defines local cohomology as derived ideal torsion; Mathlib's
`localCohomology` instead uses colimits of Ext. This module constructs the
ideal-torsion functor, including its action on morphisms, so that Theorem
9.5.4 can be stated as a comparison of two actual functors.
-/

@[expose] public noncomputable section
namespace Toric.FullBook.IdealTorsion

open CategoryTheory CategoryTheory.Limits
universe u
variable {R : Type u} [CommRing R]

/-- [source] CLS2011 [locator] §9.5, Γ_I(M).
[status] definition [scope] the increasing union of submodules annihilated
by an entire power of I. No single arbitrary generator is substituted. -/
def torsionSubmodule (I : Ideal R) (M : ModuleCat.{u} R) : Submodule R M :=
  ⨆ k : ℕ, Submodule.torsionBySet R M (I ^ k : Ideal R)

/-- [source] CLS2011 [locator] §9.5, definition of I-torsion.
[status] proved [scope] the actual submodule has the required elementwise
description, including k=0 and the zero ideal. -/
theorem mem_torsionSubmodule_iff (I : Ideal R) (M : ModuleCat.{u} R) (m : M) :
    m ∈ torsionSubmodule I M ↔ ∃ k : ℕ, ∀ a ∈ I ^ k, a • m = 0 := by
  rw [torsionSubmodule, Submodule.mem_iSup_of_directed _
    (fun i j => ⟨i + j,
      Submodule.torsionBySet_le_torsionBySet_pow _ _ (Nat.le_add_right i j) I,
      Submodule.torsionBySet_le_torsionBySet_pow _ _ (Nat.le_add_left j i) I⟩)]
  simp only [Submodule.mem_torsionBySet_iff, SetLike.mem_coe, Subtype.forall]

/-- [source] CLS2011 [locator] §9.5, functoriality of Γ_I.
[status] definition [scope] the restriction of an actual linear map to
its actual I-torsion submodules. -/
def torsionMap (I : Ideal R) {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    torsionSubmodule I M →ₗ[R] torsionSubmodule I N where
  toFun m := ⟨f.hom m, by
    obtain ⟨k, hk⟩ := (mem_torsionSubmodule_iff I M m).mp m.property
    apply (mem_torsionSubmodule_iff I N (f.hom m)).mpr
    refine ⟨k, ?_⟩
    intro a ha
    rw [← f.hom.map_smul, hk a ha, f.hom.map_zero]⟩
  map_add' a b := by apply Subtype.ext; exact f.hom.map_add a b
  map_smul' a b := by apply Subtype.ext; exact f.hom.map_smul a b

/-- [source] CLS2011 [locator] §9.5, the ideal-torsion functor.
[status] definition [scope] objects and morphisms are both constructed,
with identity and composition laws proved. -/
def torsionFunctor (I : Ideal R) : ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj M := ModuleCat.of R (torsionSubmodule I M)
  map f := ModuleCat.ofHom (torsionMap I f)
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

instance torsionFunctor_additive (I : Ideal R) : (torsionFunctor I).Additive where
  map_add := by intros; ext x; rfl

/-- [source] CLS2011 [locator] §9.5, Γ_I(M) as a submodule of M.
[status] definition [scope] the natural inclusion consists of the actual
submodule inclusions, not an arbitrary chosen embedding. -/
def torsionInclusion (I : Ideal R) : torsionFunctor I ⟶ 𝟭 (ModuleCat.{u} R) where
  app M := ModuleCat.ofHom (torsionSubmodule I M).subtype
  naturality _ _ _ := by ext x; rfl

/-- [source] CLS2011 [locator] §9.5, definition of H_I^p.
[status] definition [scope] the actual right-derived ideal-torsion functor. -/
def derivedTorsion (I : Ideal R) (p : ℕ) : ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  (torsionFunctor I).rightDerived p

/-- [source] CLS2011 [locator] Theorem 9.5.4.
[status] statement [scope] a natural isomorphism between the actual
derived-torsion and colimit-of-Ext functors; the Noetherian hypothesis is
explicit. This comparison is a target, not an assumed instance. -/
def localCohomologyComparisonStatement (I : Ideal R) : Prop :=
  IsNoetherianRing R → ∀ p : ℕ,
    Nonempty (derivedTorsion I p ≅ _root_.localCohomology I p)

end Toric.FullBook.IdealTorsion
