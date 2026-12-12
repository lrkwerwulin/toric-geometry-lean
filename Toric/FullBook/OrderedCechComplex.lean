module

public import Toric.FullBook.OrderedCech
public import Toric.FullBook.AlternatingCofaces
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Data.Fintype.Order

/-!
# The actual ordered Cech complex

This builds a cochain complex from the book's increasing-index cochains.
The two-index deletion identity and the functoriality of restriction maps
give the coface identity, so the differential squares to zero by the
proved alternating-sum cancellation lemma.
-/

@[expose] public noncomputable section
set_option maxHeartbeats 400000
namespace Toric.FullBook.OrderedCechComplex

open CategoryTheory AlgebraicGeometry Opposite OrderedCech
open scoped Simplicial BigOperators DirectSum
universe u
variable {X : Scheme.{u}} {r : ℕ} (U : Fin r → X.Opens) (F : X.Modules)

/-- [source] CLS2011 [locator] Exercise 9.0.2, double omission of indices.
[status] proved [scope] actual equality of the increasing tuples, with the correct shifted index. -/
theorem delete_delete {p : ℕ} (J : Simplex r (p + 2))
    (i : Fin (p + 2)) (j : Fin (p + 3)) (h : j.val ≤ i.val) :
    deleteIndex (deleteIndex J j) i =
      deleteIndex (deleteIndex J i.succ) (j.castLT (lt_of_le_of_lt h i.is_lt)) := by
  apply DFunLike.ext
  intro k
  change J (j.succAbove (i.succAbove k)) =
    J (i.succ.succAbove ((j.castLT (lt_of_le_of_lt h i.is_lt)).succAbove k))
  have e := SimplexCategory.δ_comp_δ'' (n := p) (i := j) (j := i)
    (show j ≤ i.castSucc from h)
  have ek := congrArg (fun f => f.toOrderHom k) e
  exact congrArg J ek.symm

/-- [source] CLS2011 [locator] Definition 9.0.1, one coface term.
[status] definition [scope] the actual additive restriction map on ordered cochains. -/
def cofaceMap (p : ℕ) (k : Fin (p + 2)) : cochains U F p →+ cochains U F (p + 1) where
  toFun a J := (Scheme.Modules.presheaf F).map (homOfLE (intersection_le_omit U J k)).op
    (a (deleteIndex J k))
  map_zero' := by funext J; exact map_zero _
  map_add' a b := by funext J; exact map_add _ _ _

theorem restriction_trans {V W Z : X.Opens} (hZW : Z ≤ W) (hWV : W ≤ V)
    (s : Γ(F, V)) :
    (Scheme.Modules.presheaf F).map (homOfLE hZW).op
      ((Scheme.Modules.presheaf F).map (homOfLE hWV).op s) =
    (Scheme.Modules.presheaf F).map (homOfLE (hZW.trans hWV)).op s := by
  change (((Scheme.Modules.presheaf F).map (homOfLE hWV).op) ≫
    ((Scheme.Modules.presheaf F).map (homOfLE hZW).op)) s = _
  rw [← Functor.map_comp]
  rfl

theorem restriction_index_congr {p : ℕ} (a : cochains U F p)
    {V : X.Opens} {I J : Simplex r p}
    (hI : V ≤ intersection U I) (hJ : V ≤ intersection U J) (e : I = J) :
    (Scheme.Modules.presheaf F).map (homOfLE hI).op (a I) =
      (Scheme.Modules.presheaf F).map (homOfLE hJ).op (a J) := by
  cases e
  rfl

theorem coface_identity (p : ℕ) (i : Fin (p + 2)) (j : Fin (p + 3))
    (h : j.val ≤ i.val) :
    (cofaceMap U F (p + 1) j).comp (cofaceMap U F p i) =
      (cofaceMap U F (p + 1) i.succ).comp
        (cofaceMap U F p (j.castLT (lt_of_le_of_lt h i.is_lt))) := by
    apply AddMonoidHom.ext
    intro a
    funext J
    change (Scheme.Modules.presheaf F).map (homOfLE (intersection_le_omit U J j)).op
      ((Scheme.Modules.presheaf F).map
        (homOfLE (intersection_le_omit U (deleteIndex J j) i)).op
        (a (deleteIndex (deleteIndex J j) i))) =
      (Scheme.Modules.presheaf F).map (homOfLE (intersection_le_omit U J i.succ)).op
        ((Scheme.Modules.presheaf F).map
          (homOfLE (intersection_le_omit U (deleteIndex J i.succ)
            (j.castLT (lt_of_le_of_lt h i.is_lt)))).op
          (a (deleteIndex (deleteIndex J i.succ) (j.castLT (lt_of_le_of_lt h i.is_lt)))))
    rw [restriction_trans F (intersection_le_omit U J j)
      (intersection_le_omit U (deleteIndex J j) i),
      restriction_trans F (intersection_le_omit U J i.succ)
        (intersection_le_omit U (deleteIndex J i.succ) (j.castLT (lt_of_le_of_lt h i.is_lt)))]
    exact restriction_index_congr U F a _ _ (delete_delete (p := p) J i j h)

/-- [source] CLS2011 [locator] Definitions 9.0.1--9.0.2.
[status] proved construction [scope] the concrete restriction maps satisfy
the coface identity; no square-zero property is assumed as input. -/
abbrev cofaceSystem : AlternatingCofaces.System AddCommGrpCat.{u} where
  obj p := AddCommGrpCat.of (cochains U F p)
  coface p k := AddCommGrpCat.ofHom (cofaceMap U F p k)
  relation p i j h := by
    apply AddCommGrpCat.hom_ext
    exact coface_identity U F p i j h

/-- [source] CLS2011 [locator] Definition 9.0.2.
[status] proved construction [scope] actual increasing-index Cech cochain complex. -/
def complex : CochainComplex AddCommGrpCat.{u} ℕ :=
  AlternatingCofaces.complex (cofaceSystem U F)

/-- [source] CLS2011 [locator] Definition 9.0.1, displayed differential.
[status] proved [scope] the bundled differential is exactly the earlier
literal sum of signed restrictions, not a changed cochain model. -/
theorem differential_apply (p : ℕ) (a : cochains U F p) :
    AlternatingCofaces.differential (cofaceSystem U F) p a = OrderedCech.differential U F p a := by
  change (AddCommGrpCat.homAddEquiv
    (∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val •
      AddCommGrpCat.ofHom (cofaceMap U F p i))) a = _
  rw [map_sum]
  simp only [map_zsmul]
  change (∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • cofaceMap U F p i) a = _
  funext J
  change ((∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • cofaceMap U F p i) a) J =
    ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val •
      (Scheme.Modules.presheaf F).map (homOfLE (intersection_le_omit U J i)).op
        (a (deleteIndex J i))
  simp [cofaceMap]

/-- [source] CLS2011 [locator] Exercise 9.0.2; Definition 9.0.2.
[status] proved [scope] the previously registered square-zero proposition is now proved. -/
theorem differentialSquareZero : differentialSquareZeroStatement U F := by
  intro p a
  have h := AlternatingCofaces.differential_squared (cofaceSystem U F) p
  have ha := congrArg (fun f => f a) h
  change AlternatingCofaces.differential (cofaceSystem U F) (p + 1)
    (AlternatingCofaces.differential (cofaceSystem U F) p a) = 0 at ha
  rw [differential_apply, differential_apply] at ha
  exact ha

/-- [source] CLS2011 [locator] Definition 9.0.1, direct-sum convention.
[status] proved construction [scope] the finite product model is canonically
isomorphic to the literal direct sum in the book, on the same section groups. -/
def directSumEquiv (p : ℕ) :
    (⨁ I : Simplex r p, Γ(F, intersection U I)) ≃+ cochains U F p := by
  classical
  letI := Fintype.ofFinite (Simplex r p)
  exact DirectSum.addEquivProd _

/-- [source] CLS2011 [locator] Definition 9.0.1, additivity.
[status] proved [scope] the earlier proposition follows from the actual
additive differential of the constructed complex. -/
theorem differentialAdditive : differentialAdditiveStatement U F := by
  intro p a b
  have h := (AlternatingCofaces.differential (cofaceSystem U F) p).hom.map_add a b
  change AlternatingCofaces.differential (cofaceSystem U F) p (a + b) =
    AlternatingCofaces.differential (cofaceSystem U F) p a +
      AlternatingCofaces.differential (cofaceSystem U F) p b at h
  rw [differential_apply, differential_apply, differential_apply] at h
  exact h

/-- [source] CLS2011 [locator] Definition 9.0.1, vanishing past a finite cover.
[status] proved [scope] there are no increasing tuples longer than the
index set, hence the corresponding cochain group is zero. -/
theorem highDegreeVanishing : highDegreeVanishingStatement U F := by
  intro p hp
  have : IsEmpty (Simplex r p) := ⟨fun I => by
    have h := Fintype.card_le_of_injective I I.injective
    simp only [Fintype.card_fin] at h
    omega⟩
  infer_instance

/-- [source] CLS2011 [locator] Definition 9.0.2.
[status] definition [scope] cohomology of the actual ordered Cech complex. -/
def cohomology (p : ℕ) : AddCommGrpCat.{u} := (complex U F).homology p

end Toric.FullBook.OrderedCechComplex
