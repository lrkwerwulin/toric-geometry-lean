module

public import Toric.CLS.Chapter01.ConeFaces

/-! Canonical definitions relocated from `Toric/CLS/Chapter02/NormalFans.lean`.
Original public names and definition bodies are preserved. -/

@[expose] public noncomputable section

namespace Toric.CLS.Chapter02.NormalFans

variable {n : ℕ}

/-- [source] CLS2011 [locator] Remark 2.3.3, p.77.
[relation] finite rational strongly convex cone collection with the two source incidence conditions.
[status] definition [scope] faces use the Chapter 1 exposed-face convention, with its separate Mathlib-face bridge. -/
def IsFan (fanSet : Set (Cone n)) : Prop :=
  fanSet.Finite ∧
    (∀ C ∈ fanSet, RationalPolyhedral C ∧ StronglyConvex C) ∧
    (∀ C ∈ fanSet, ∀ F : Cone n, Chapter01.Cones.IsFace F C → F ∈ fanSet) ∧
    ∀ C ∈ fanSet, ∀ D ∈ fanSet,
      Chapter01.Cones.IsFace (C ⊓ D) C ∧ Chapter01.Cones.IsFace (C ⊓ D) D

end Toric.CLS.Chapter02.NormalFans
