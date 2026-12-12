module

public import Toric.ConeMorphismStatements
public import Mathlib.Algebra.BigOperators.Fin

/-! # The fixed product lattice N times Z in the line-bundle fan construction -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric

namespace Toric.FullBook.ExtendedLattice

variable {n : ℕ}

/-- [source] CLS2011 [locator] N times Z preceding Proposition 7.3.1.
[relation] the first n coordinates of the fixed extended coordinate lattice or real space.
[status] construction [scope] the last coordinate is kept separately, with no choice of basis. -/
def base {R : Type*} (x : Fin (n + 1) → R) : Fin n → R := fun i => x i.castSucc

/-- [source] CLS2011 [locator] N times Z preceding Proposition 7.3.1.
[relation] the last coordinate in the fixed product realization.
[status] construction [scope] valid also when the base lattice has rank zero. -/
def height {R : Type*} (x : Fin (n + 1) → R) : R := x (Fin.last n)

/-- [source] CLS2011 [locator] (u,lambda) preceding Proposition 7.3.1.
[relation] append the actual fiber coordinate to the actual base coordinates.
[status] construction [scope] integral and real uses have the same coordinate convention. -/
def pack {R : Type*} (u : Fin n → R) (a : R) : Fin (n + 1) → R := Fin.snoc u a

/-- [source] CLS2011 [locator] projection N times Z to N in Proposition 7.3.1.
[relation] projecting an appended vector recovers its base.
[status] proved [scope] equality of coordinate functions. -/
@[simp] theorem base_pack {R : Type*} (u : Fin n → R) (a : R) : base (pack u a) = u := by
  funext i
  simp [base, pack]

/-- [source] CLS2011 [locator] the fiber coordinate preceding Proposition 7.3.1.
[relation] the last coordinate of an appended vector is the specified scalar.
[status] proved [scope] integral and real specializations. -/
@[simp] theorem height_pack {R : Type*} (u : Fin n → R) (a : R) : height (pack u a) = a := by
  simp [height, pack]

/-- [source] CLS2011 [locator] the product-lattice coordinates in section 7.3.
[relation] reconstruct every extended vector from its two projections.
[status] proved [scope] no dimensional restriction on the base. -/
@[simp] theorem pack_base_height {R : Type*} (x : Fin (n + 1) → R) :
    pack (base x) (height x) = x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [pack, base, height]

/-- [source] CLS2011 [locator] the product N times Z and its real extension in section 7.3.
[relation] an actual linear equivalence with the product of base and fiber modules.
[status] construction [scope] applies over the integers and reals with exactly the same ordering. -/
def split (R : Type*) [CommRing R] (n : ℕ) :
    (Fin (n + 1) → R) ≃ₗ[R] (Fin n → R) × R where
  toFun x := (base x, height x)
  invFun x := pack x.1 x.2
  left_inv := pack_base_height
  right_inv x := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- [source] CLS2011 [locator] the lattice projection in Proposition 7.3.1.
[relation] the actual additive map forgetting the fiber coordinate.
[status] construction [scope] its real extension is verified below. -/
def projection : Lattice (n + 1) →+ Lattice n :=
  (LinearMap.fst ℤ (Lattice n) ℤ).comp (split ℤ n).toLinearMap |>.toAddMonoidHom

/-- [source] CLS2011 [locator] compatibility of integral and real coordinates in section 7.3.
[relation] coordinatewise realization commutes with appending a fiber coordinate.
[status] proved [scope] fixes the pairing convention used by fiber characters. -/
theorem realize_pack (u : Lattice n) (a : ℤ) :
    realize (pack u a) = pack (realize u) (a : ℝ) := by
  apply (split ℝ n).injective
  apply Prod.ext
  · funext i
    simp [split, base, pack]
  · simp [split, height, pack]

/-- [source] CLS2011 [locator] the natural pairing on (M times Z) times (N times Z).
[relation] the extended real pairing is the base pairing plus the product of fiber coordinates.
[status] proved [scope] applies to arbitrary extended real vectors. -/
theorem realPairing_split (u v : RealSpace (n + 1)) :
    realPairing u v = realPairing (base u) (base v) + height u * height v := by
  change (∑ i : Fin (n + 1), u i * v i) = _
  rw [Fin.sum_univ_castSucc]
  rfl

/-- [source] CLS2011 [locator] the natural integral pairing in section 7.3.
[relation] the extended lattice pairing is the base pairing plus the product of fiber coordinates.
[status] proved [scope] no rationalization of the lattice is used. -/
theorem pairing_split (u v : Lattice (n + 1)) :
    pairing u v = pairing (base u) (base v) + height u * height v := by
  change (∑ i : Fin (n + 1), u i * v i) = _
  rw [Fin.sum_univ_castSucc]
  rfl

/-- [source] CLS2011 [locator] the real projection used to construct the toric bundle morphism.
[relation] the real extension of the integral projection is the same coordinate projection.
[status] proved [scope] equality of actual real linear maps evaluated on every vector. -/
theorem realExtension_projection (u : RealSpace (n + 1)) :
    ConeMorphismStatements.realExtension projection u = base u := by
  funext j
  simp [ConeMorphismStatements.realExtension, projection, split, base,
    LatticeTorusStatements.coordinateVector, Fin.sum_univ_castSucc, Pi.single_apply]

end Toric.FullBook.ExtendedLattice
