module

public import Toric.FullBook.CoxGrading
public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! # CLS 5.3.1: graded Cox modules, graded maps and shifts -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits DirectSum
open Toric.FanoMirrorStatements

namespace Toric.FullBook.CoxGradedModules

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)

/-- [source] CLS2011 [locator] Definition 5.3.1.
[relation] an actual module with an internal direct-sum decomposition and the required degree-compatible scalar action.
[status] structure definition [scope] the grading is by the actual coefficient cokernel; geometric class-group comparison remains separate. -/
structure Data where
  carrier : ModuleCat (CoxRing.Ring R)
  piece : CoxRing.DegreeGroup R → AddSubgroup carrier
  decomposition : DirectSum.Decomposition piece
  smul_mem : ∀ {a b : CoxRing.DegreeGroup R} {s : CoxRing.Ring R} {m : carrier},
    s ∈ CoxGrading.piece R a → m ∈ piece b → s • m ∈ piece (a + b)

attribute [instance] Data.decomposition

/-- [source] CLS2011 [locator] morphisms of graded modules in sections 5.3 and 6.0.10.
[relation] an actual S-linear map preserving each prescribed homogeneous piece.
[status] structure definition [scope] all degree-zero maps, not arbitrary maps of the underlying modules. -/
structure Hom (M N : Data R) where
  linear : M.carrier ⟶ N.carrier
  degree : ∀ (a : CoxRing.DegreeGroup R) (m : M.carrier),
    m ∈ M.piece a → linear m ∈ N.piece a

variable {R}

@[ext] theorem hom_ext {M N : Data R} {f g : Hom R M N} (h : f.linear = g.linear) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance : Category (Data R) where
  Hom M N := Hom R M N
  id M := ⟨𝟙 M.carrier, fun _ _ hm => hm⟩
  comp f g := ⟨f.linear ≫ g.linear, fun a m hm => g.degree a _ (f.degree a m hm)⟩
  id_comp f := by apply hom_ext; exact Category.id_comp _
  comp_id f := by apply hom_ext; exact Category.comp_id _
  assoc f g h := by apply hom_ext; exact Category.assoc _ _ _

instance (M N : Data R) : Zero (M ⟶ N) :=
  ⟨⟨0, fun a _ _ => by change (0 : N.carrier) ∈ N.piece a; exact (N.piece a).zero_mem⟩⟩

instance : HasZeroMorphisms (Data R) where
  comp_zero := by intro X Y f Z; apply hom_ext; exact comp_zero
  zero_comp := by intro X Y Z f; apply hom_ext; exact zero_comp

/-- [source] CLS2011 [locator] underlying module and exactness in sections 5.3 and 6.0.10.
[relation] the actual functor forgetting only the grading.
[status] construction [scope] its maps are the same S-linear maps. -/
def forget : Data R ⥤ ModuleCat (CoxRing.Ring R) where
  obj M := M.carrier
  map f := f.linear

instance : (forget (R := R)).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- [source] CLS2011 [locator] an exact sequence of graded modules in Example 6.0.10.
[relation] short exactness is tested on the actual underlying S-module complex.
[status] definition [scope] the maps must still preserve degrees because the input is a complex in the graded-module category. -/
def IsShortExact (S : ShortComplex (Data R)) : Prop := (S.map forget).ShortExact

section Reindex

universe u v w
variable {A : Type u} {I : Type v} {J : Type w}
variable [AddCommGroup A] [DecidableEq I] [DecidableEq J]
variable (P : J → AddSubgroup A) [DirectSum.Decomposition P] (e : I ≃ J)

/-- [source] CLS2011 [locator] reindexing the decomposition in the shift of Definition 5.3.1.
[relation] an actual internal direct-sum decomposition is preserved by bijective reindexing.
[status] proved construction [scope] the recombination map is unchanged on every component. -/
@[instance_reducible]
def reindexDecomposition : DirectSum.Decomposition (fun i => P (e i)) := by
  let rename : (⨁ j, P j) ≃+ (⨁ i, P (e i)) := DirectSum.equivCongrLeft e.symm
  have hsum : (DirectSum.coeAddMonoidHom (fun i => P (e i))).comp rename.toAddMonoidHom =
      DirectSum.coeAddMonoidHom P := by
    apply DirectSum.addHom_ext
    intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    intro x
    rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of]
    change DirectSum.coeAddMonoidHom (fun i => P (e i))
      (rename (DirectSum.of (fun j => P j) (e i) x)) = (x : A)
    have hx : rename (DirectSum.of (fun j => P j) (e i) x) =
        DirectSum.of (fun i => P (e i)) i x := by
      simpa only [rename, Equiv.symm_symm] using
        (DirectSum.equivCongrLeft_of (β := fun j => P j) e.symm i x)
    rw [hx]
    exact DirectSum.coeAddMonoidHom_of _ _ _
  refine ⟨fun a => rename (DirectSum.decompose P a), ?_, ?_⟩
  · intro a
    exact (DFunLike.congr_fun hsum (DirectSum.decompose P a)).trans
      (DirectSum.Decomposition.left_inv a)
  · intro x
    have hx : DirectSum.coeAddMonoidHom (fun i => P (e i)) x =
        DirectSum.coeAddMonoidHom P (rename.symm x) := by
      simpa using DFunLike.congr_fun hsum (rename.symm x)
    rw [hx]
    exact (congrArg rename (DirectSum.Decomposition.right_inv (rename.symm x))).trans
      (rename.apply_symm_apply x)

end Reindex

variable (R)

/-- [source] CLS2011 [locator] M(alpha)_beta=M_(alpha+beta), Definition 5.3.1.
[relation] the shifted module retains the actual S-module and reindexes its direct-sum decomposition.
[status] construction [scope] the source sign convention is alpha plus beta, not beta minus alpha. -/
def shift (M : Data R) (a : CoxRing.DegreeGroup R) : Data R where
  carrier := M.carrier
  piece b := M.piece (a + b)
  decomposition := reindexDecomposition M.piece (Equiv.addLeft a)
  smul_mem := by
    intro b c s m hs hm
    simpa [add_assoc, add_left_comm] using M.smul_mem hs hm

/-- [source] CLS2011 [locator] the graded module S in section 5.3.
[relation] the Cox ring acts on itself with its constructed weighted grading.
[status] construction [scope] uses the actual internal direct-sum decomposition of the polynomial ring. -/
def regular : Data R where
  carrier := ModuleCat.of (CoxRing.Ring R) (CoxRing.Ring R)
  piece a := (CoxGrading.piece R a).toAddSubgroup
  decomposition := inferInstanceAs (DirectSum.Decomposition (CoxGrading.piece R))
  smul_mem := by
    intro a b s m hs hm
    exact SetLike.mul_mem_graded hs hm

/-- [source] CLS2011 [locator] S(alpha) preceding Proposition 5.3.7.
[relation] the shifted regular Cox module with the exact stated degree convention.
[status] construction [scope] it is an actual graded S-module, before any associated-sheaf construction. -/
def shiftedRing (a : CoxRing.DegreeGroup R) : Data R := shift R (regular R) a

end Toric.FullBook.CoxGradedModules
