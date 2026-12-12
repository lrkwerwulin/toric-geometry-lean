module

public import Toric.FullBook.BlockLattice
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # The actual quotient lattice used by the projective bundle fan in CLS 7.3.3 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric

namespace Toric.FullBook.ProjectiveFiberLattice

/-- [source] CLS2011 [locator] the quotient by e_0+...+e_r before Proposition 7.3.3.
[relation] subtract the zeroth coordinate from every remaining coordinate.
[status] construction [scope] the same linear formula is used over Z and R. -/
def difference (R : Type*) [CommRing R] (r : ℕ) :
    (Fin (r + 1) → R) →ₗ[R] (Fin r → R) where
  toFun x i := x i.succ - x 0
  map_add' x y := by ext i; simp; ring
  map_smul' a x := by ext i; simp [mul_sub]

/-- [source] CLS2011 [locator] fixed coordinates on the quotient lattice in section 7.3.
[relation] choose the representative with zeroth coordinate zero.
[status] construction [scope] an actual linear right inverse, not a choice from surjectivity. -/
def zeroSection (R : Type*) [CommRing R] (r : ℕ) :
    (Fin r → R) →ₗ[R] (Fin (r + 1) → R) where
  toFun x := Fin.cons 0 x
  map_add' x y := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' a x := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- [source] CLS2011 [locator] the fixed-rank coordinates following Proposition 7.3.3.
[relation] the chosen representative projects to the original coordinate vector.
[status] proved [scope] valid also for r=0. -/
@[simp] theorem difference_section (R : Type*) [CommRing R] (r : ℕ) (x : Fin r → R) :
    difference R r (zeroSection R r x) = x := by
  ext i
  simp [difference, zeroSection]

/-- [source] CLS2011 [locator] quotient coordinates in section 7.3.
[relation] the difference projection is surjective over the original coefficient ring.
[status] proved [scope] uses the explicit zeroth-coordinate-zero representative. -/
theorem difference_surjective (R : Type*) [CommRing R] (r : ℕ) :
    Function.Surjective (difference R r) := fun x => ⟨zeroSection R r x, difference_section R r x⟩

/-- [source] CLS2011 [locator] e_0+...+e_r before Proposition 7.3.3.
[relation] the all-ones vector in the original (r+1)-coordinate module.
[status] construction [scope] integral and real uses have identical ordering. -/
def ones (R : Type*) [One R] (r : ℕ) : Fin (r + 1) → R := fun _ => 1

/-- [source] CLS2011 [locator] the real diagonal subspace for the projective quotient.
[relation] the kernel is exactly the span of the all-ones vector.
[status] proved [scope] no larger subspace or chosen complement is substituted. -/
theorem kernel_span (R : Type*) [CommRing R] (r : ℕ) :
    (difference R r).ker = Submodule.span R {ones R r} := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hx
    refine ⟨x 0, ?_⟩
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [ones]
    · have hj := congrFun hx j
      change x j.succ - x 0 = 0 at hj
      simpa [ones] using (sub_eq_zero.mp hj).symm
  · rintro ⟨a, rfl⟩
    ext i
    simp [difference, ones]

/-- [source] CLS2011 [locator] Nbar=Z^(r+1)/Z(e_0+...+e_r).
[relation] the literal cyclic diagonal subgroup of the original integral lattice.
[status] construction [scope] includes every integral multiple, with no saturation approximation. -/
def diagonal (r : ℕ) : AddSubgroup (Lattice (r + 1)) := AddSubgroup.zmultiples (ones ℤ r)

/-- [source] CLS2011 [locator] the integral quotient map for the projective fiber.
[relation] the original lattice homomorphism induced by the fixed difference formula.
[status] construction [scope] its exact kernel is established below. -/
def projection (r : ℕ) : Lattice (r + 1) →+ Lattice r := (difference ℤ r).toAddMonoidHom

/-- [source] CLS2011 [locator] the exact quotient subgroup defining Nbar.
[relation] the integral projection kernel is exactly the diagonal cyclic subgroup.
[status] proved [scope] identifies the source quotient before using a coordinate equivalence. -/
theorem kernel_diagonal (r : ℕ) : (projection r).ker = diagonal r := by
  ext x
  change difference ℤ r x = 0 ↔ x ∈ AddSubgroup.zmultiples (ones ℤ r)
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro hx
    refine ⟨x 0, ?_⟩
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [ones]
    · have hj := congrFun hx j
      change x j.succ - x 0 = 0 at hj
      simpa [ones] using (sub_eq_zero.mp hj).symm
  · rintro ⟨a, rfl⟩
    ext i
    simp [difference, ones]

/-- [source] CLS2011 [locator] the projective fiber lattice Nbar.
[relation] the actual quotient by the stated integral diagonal.
[status] construction [scope] not just a fresh copy of Z^r. -/
abbrev Quotient (r : ℕ) := Lattice (r + 1) ⧸ diagonal r

/-- [source] CLS2011 [locator] images of the original coordinate vectors in Nbar.
[relation] the canonical integral quotient map.
[status] construction [scope] retains the original vector representatives. -/
def quotientMap (r : ℕ) : Lattice (r + 1) →+ Quotient r := QuotientAddGroup.mk' (diagonal r)

/-- [source] CLS2011 [locator] replacing Nbar with Z^r after Proposition 7.3.3.
[relation] an actual additive equivalence induced by the proved exact kernel and explicit section.
[status] construction [scope] the source remains the literal quotient lattice. -/
def coordinates (r : ℕ) : Quotient r ≃+ Lattice r :=
  (QuotientAddGroup.quotientAddEquivOfEq (kernel_diagonal r).symm).trans
    (QuotientAddGroup.quotientKerEquivOfRightInverse (projection r) (zeroSection ℤ r)
      (difference_section ℤ r))

/-- [source] CLS2011 [locator] the specified coordinates of a quotient lattice vector.
[relation] the equivalence sends each quotient class to the original difference vector.
[status] proved [scope] fixes the coordinate equivalence, rather than asserting an unspecified isomorphism. -/
@[simp] theorem coordinates_quotientMap (r : ℕ) (x : Lattice (r + 1)) :
    coordinates r (quotientMap r x) = projection r x := rfl

/-- [source] CLS2011 [locator] ebar_0 and ebar_i before (7.3.2).
[relation] each projective ray is the specified image of an original standard basis vector.
[status] construction [scope] the zeroth ray is not chosen independently. -/
def ray (r : ℕ) (i : Fin (r + 1)) : Lattice r := projection r (Pi.single i 1)

/-- [source] CLS2011 [locator] ebar_0=-e_1-...-e_r.
[relation] the zeroth ray has every fixed coordinate equal to -1.
[status] proved [scope] follows from the same quotient projection as the remaining rays. -/
theorem ray_zero (r : ℕ) : ray r 0 = fun _ => -1 := by
  ext i
  simp [ray, projection, difference, Pi.single_apply]

/-- [source] CLS2011 [locator] ebar_i for i>0 in (7.3.2).
[relation] the remaining quotient rays are the usual coordinate basis vectors.
[status] proved [scope] preserves the original successor indexing. -/
theorem ray_succ (r : ℕ) (i : Fin r) : ray r i.succ = Pi.single i 1 := by
  ext j
  simp [ray, projection, difference, Pi.single_apply]

end Toric.FullBook.ProjectiveFiberLattice
