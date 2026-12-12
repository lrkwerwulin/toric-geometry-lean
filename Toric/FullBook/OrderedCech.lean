module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Order.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The book's increasing-index Cech cochains

CLS Definitions 9.0.1--9.0.2 use strictly increasing tuples of indices.
This module implements those tuples, their intersections, and the signed
restriction differential directly. `OrderedCechComplex` proves d²=0 and
constructs the corresponding complex, its cohomology, and the canonical
finite-product/direct-sum equivalence. The existing `Cohomology` module uses
Mathlib's proved unnormalized complex, with all tuples, as a separate model.
-/

@[expose] public noncomputable section
namespace Toric.FullBook.OrderedCech

open CategoryTheory AlgebraicGeometry Opposite
open scoped BigOperators

universe u
variable {X : Scheme.{u}} {r : ℕ} (U : Fin r → X.Opens) (F : X.Modules)

/-- [source] CLS2011 [locator] Definition 9.0.1, [l]_p.
[status] definition [scope] a strictly increasing tuple, represented by an
order embedding; repeated indices and permutations are excluded. -/
abbrev Simplex (r p : ℕ) := Fin (p + 1) ↪o Fin r

/-- [source] CLS2011 [locator] Definition 9.0.1, U_i₀ ∩ ... ∩ U_iₚ.
[status] definition [scope] intersection in the actual lattice of opens of X. -/
def intersection {p : ℕ} (I : Simplex r p) : X.Opens := ⨅ j, U (I j)

/-- [source] CLS2011 [locator] Definition 9.0.1, omission of index k.
[status] definition [scope] the remaining tuple retains its increasing order. -/
def deleteIndex {p : ℕ} (J : Simplex r (p + 1)) (k : Fin (p + 2)) : Simplex r p :=
  (Fin.succAboveOrderEmb k).trans J

/-- [source] CLS2011 [locator] Definition 9.0.1, restriction of sections.
[status] proved [scope] the intersection over all indices lies in the
intersection obtained after deleting one index. -/
theorem intersection_le_omit {p : ℕ} (J : Simplex r (p + 1)) (k : Fin (p + 2)) :
    intersection U J ≤ intersection U (deleteIndex J k) := by
  apply le_iInf
  intro j
  exact iInf_le (fun i => U (J i)) ((Fin.succAboveOrderEmb k) j)

/-- [source] CLS2011 [locator] Definition 9.0.1, Cech cochains.
[status] definition [scope] families of actual sections over increasing
tuples. The index type is finite, so this product is canonically the finite
direct sum appearing in the book. No assertion about infinite sums is made. -/
abbrev cochains (p : ℕ) := ∀ I : Simplex r p, Γ(F, intersection U I)

/-- [source] CLS2011 [locator] Definition 9.0.1, alternating differential.
[status] definition [scope] the k-th term restricts the section on the
omitted-index intersection and multiplies it by the integer sign (-1)^k. -/
def differential (p : ℕ) (a : cochains U F p) : cochains U F (p + 1) :=
  fun J => ∑ k : Fin (p + 2), (-1 : ℤ) ^ (k : ℕ) •
    (Scheme.Modules.presheaf F).map (homOfLE (intersection_le_omit U J k)).op
      (a (deleteIndex J k))

/-- [source] CLS2011 [locator] Definitions 9.0.1--9.0.2.
[status] statement [scope] additivity of the explicitly constructed map. -/
def differentialAdditiveStatement : Prop :=
  ∀ p (a b : cochains U F p),
    differential U F p (a + b) = differential U F p a + differential U F p b

/-- [source] CLS2011 [locator] Definition 9.0.2; Exercise 9.0.2.
[status] statement [scope] composition of the actual consecutive signed
restriction maps is zero. This proposition is not assumed as an axiom. -/
def differentialSquareZeroStatement : Prop :=
  ∀ p (a : cochains U F p),
    differential U F (p + 1) (differential U F p a) = 0

/-- [source] CLS2011 [locator] Definition 9.0.1, finite cover convention.
[status] statement [scope] a tuple of p+1 distinct indices cannot exist once
p is at least the number of cover members, so that cochain group is zero. -/
def highDegreeVanishingStatement : Prop :=
  ∀ p, r ≤ p → Subsingleton (cochains U F p)

end Toric.FullBook.OrderedCech
