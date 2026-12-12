module

public import Toric.FullBook.Polyhedra
public import Mathlib.Tactic.Linarith

/-! # Integral points of the homogenized cone of an unbounded polyhedron -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric

namespace Toric.FullBook.PolyhedronConeLattice

variable {n : ℕ} (H : Polyhedra.HalfspacePresentation n)

/-- [source] CLS2011 [locator] (7.1.2)--(7.1.3), lattice points of C(P).
[relation] integral pairs (m,k) satisfying nonnegative height and every homogenized inequality.
[status] construction [scope] includes all height-zero recession directions; H may describe an unbounded polyhedron. -/
def coneMonoid : AddSubmonoid (Lattice n × ℤ) where
  carrier := {z | 0 ≤ z.2 ∧ ∀ i, -((z.2 : ℝ) * H.constant i) ≤
    realPairing (realize z.1) (H.normal i)}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨add_nonneg ha hb, ?_⟩
    intro i
    have h₁ := ha' i
    have h₂ := hb' i
    change -(((a.2 + b.2 : ℤ) : ℝ) * H.constant i) ≤
      realPairing (realize (a.1 + b.1)) (H.normal i)
    simp only [map_add, LinearMap.add_apply, Int.cast_add]
    linarith

/-- [source] CLS2011 [locator] C(P) at integral points in (7.1.3).
[relation] the monoid's defining inequalities agree with the actual real homogenization.
[status] proved [scope] integer nonnegative height is equivalent to nonnegative real height. -/
theorem mem_coneMonoid (z : Lattice n × ℤ) :
    z ∈ coneMonoid H ↔ (realize z.1, (z.2 : ℝ)) ∈ H.homogenization := by
  change (0 ≤ z.2 ∧ _) ↔ (0 ≤ (z.2 : ℝ) ∧ _)
  constructor
  · intro hz
    exact ⟨by exact_mod_cast hz.1, hz.2⟩
  · intro hz
    exact ⟨by exact_mod_cast hz.1, hz.2⟩

/-- [source] CLS2011 [locator] nonnegative height grading after (7.1.3).
[relation] the exact natural height of an actual integral cone point.
[status] construction [scope] nonnegativity is proved by monoid membership, not assumed as an external theorem. -/
def height : coneMonoid H →+ ℕ where
  toFun z := z.val.2.toNat
  map_zero' := rfl
  map_add' a b := Int.toNat_add a.property.1 b.property.1

/-- [source] CLS2011 [locator] height in (7.1.3).
[relation] recovering the original integral last coordinate from the natural grade.
[status] proved [scope] no truncation of negative degrees occurs in this monoid. -/
theorem height_cast (z : coneMonoid H) : (height H z : ℤ) = z.val.2 :=
  Int.toNat_of_nonneg z.property.1

/-- [source] CLS2011 [locator] the recession cone in (7.1.1), integral points.
[relation] the same homogeneous inequalities at height zero.
[status] construction [scope] does not discard unbounded directions or replace them by vertices. -/
def recessionMonoid : AddSubmonoid (Lattice n) where
  carrier := {m | ∀ i, 0 ≤ realPairing (realize m) (H.normal i)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i
    simpa only [map_add, LinearMap.add_apply] using add_nonneg (ha i) (hb i)

/-- [source] CLS2011 [locator] (S_P)_0 after Theorem 7.1.13.
[relation] include every recession lattice point with height exactly zero.
[status] construction [scope] this is the specified degree-zero semigroup map. -/
def zeroLift : recessionMonoid H →+ coneMonoid H where
  toFun m := ⟨(m.val, 0), by
    change (0 : ℤ) ≤ 0 ∧ ∀ i, -(((0 : ℤ) : ℝ) * H.constant i) ≤
      realPairing (realize m.val) (H.normal i)
    exact ⟨le_refl 0, fun i => by
      simpa only [Int.cast_zero, zero_mul, neg_zero] using m.property i⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- [source] CLS2011 [locator] the degree-zero inclusion following Theorem 7.1.13.
[relation] recession lattice points have grade zero.
[status] proved [scope] exact height, not a limiting statement. -/
@[simp] theorem height_zeroLift (m : recessionMonoid H) : height H (zeroLift H m) = 0 := rfl

/-- [source] CLS2011 [locator] characters chi^m t^k in (7.1.3).
[relation] forget only the height of an integral cone point.
[status] construction [scope] the target is the full lattice, so the corresponding character is a unit. -/
def exponent : coneMonoid H →+ Lattice n :=
  (AddMonoidHom.fst (Lattice n) ℤ).comp (coneMonoid H).subtype

/-- [source] CLS2011 [locator] vertex character chi^v t in the proof of Theorem 7.1.13.
[relation] include an integral point of P at height one.
[status] construction [scope] defined for every lattice point of P, not only its vertices. -/
def degreeOne (m : Lattice n) (hm : realize m ∈ H.carrier) : coneMonoid H :=
  ⟨(m, 1), by
    change (0 : ℤ) ≤ 1 ∧ ∀ i, -(((1 : ℤ) : ℝ) * H.constant i) ≤
      realPairing (realize m) (H.normal i)
    exact ⟨by decide, by simpa [Polyhedra.HalfspacePresentation.carrier] using hm⟩⟩

/-- [source] CLS2011 [locator] the positive-degree vertex generators in Theorem 7.1.13.
[relation] a point at height one has grade exactly one.
[status] proved [scope] used for genuine standard opens of Proj. -/
@[simp] theorem height_degreeOne (m : Lattice n) (hm : realize m ∈ H.carrier) :
    height H (degreeOne H m hm) = 1 := rfl

/-- [source] CLS2011 [locator] (7.1.1) and the paragraph after Theorem 7.1.13.
[relation] the recession monoid agrees with lattice points of the geometric recession set.
[status] statement; unproved [scope] the carrier must be nonempty for this equivalence. -/
def recessionStatement : Prop := H.carrier.Nonempty → ∀ m : Lattice n,
  m ∈ recessionMonoid H ↔ realize m ∈ Polyhedra.recessionDirections H.carrier

end Toric.FullBook.PolyhedronConeLattice
