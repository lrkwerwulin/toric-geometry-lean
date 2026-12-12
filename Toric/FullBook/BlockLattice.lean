module

public import Toric.FullBook.ExtendedLattice

/-! # Fixed coordinates on N times Z^r for split toric bundles -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric

namespace Toric.FullBook.BlockLattice

variable {n r : ℕ}

/-- [source] CLS2011 [locator] N times Z^r after (7.3.1).
[relation] the first coordinate block in the fixed product lattice or real space.
[status] construction [scope] no complement or basis is chosen. -/
def base {R : Type*} (x : Fin (n + r) → R) : Fin n → R := fun i => x (i.castAdd r)

/-- [source] CLS2011 [locator] fiber coordinates after (7.3.1).
[relation] the final r coordinates in the fixed block ordering.
[status] construction [scope] includes arbitrary finite rank r. -/
def fiber {R : Type*} (x : Fin (n + r) → R) : Fin r → R := fun j => x (j.natAdd n)

/-- [source] CLS2011 [locator] u+sum lambda_i e_i after (7.3.1).
[relation] concatenate the actual base and fiber coordinate vectors.
[status] construction [scope] integral and real coordinates use the same order. -/
def pack {R : Type*} (u : Fin n → R) (v : Fin r → R) : Fin (n + r) → R := Fin.addCases u v

/-- [source] CLS2011 [locator] the block projection in section 7.3.
[relation] recover the base block of a packed vector.
[status] proved [scope] equality of actual functions. -/
@[simp] theorem base_pack {R : Type*} (u : Fin n → R) (v : Fin r → R) : base (pack u v) = u := by
  funext i
  simp [base, pack]

/-- [source] CLS2011 [locator] the fiber coordinates in section 7.3.
[relation] recover the fiber block of a packed vector.
[status] proved [scope] all fiber coordinates are retained. -/
@[simp] theorem fiber_pack {R : Type*} (u : Fin n → R) (v : Fin r → R) : fiber (pack u v) = v := by
  funext j
  simp [fiber, pack]

/-- [source] CLS2011 [locator] the product coordinate description following (7.3.1).
[relation] every extended vector is reconstructed from its two blocks.
[status] proved [scope] zero-rank blocks are permitted. -/
@[simp] theorem pack_base_fiber {R : Type*} (x : Fin (n + r) → R) : pack (base x) (fiber x) = x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [base, fiber, pack]

/-- [source] CLS2011 [locator] N times Z^r and its real vector space in section 7.3.
[relation] the actual linear equivalence between block coordinates and a product.
[status] construction [scope] works over integers or reals with no change of convention. -/
def split (R : Type*) [CommRing R] (n r : ℕ) :
    (Fin (n + r) → R) ≃ₗ[R] (Fin n → R) × (Fin r → R) where
  toFun x := (base x, fiber x)
  invFun x := pack x.1 x.2
  left_inv := pack_base_fiber
  right_inv x := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- [source] CLS2011 [locator] the toric vector-bundle lattice projection.
[relation] the actual additive projection N times Z^r to N.
[status] construction [scope] its real extension is compared below. -/
def projection : Lattice (n + r) →+ Lattice n :=
  ((LinearMap.fst ℤ (Lattice n) (Lattice r)).comp (split ℤ n r).toLinearMap).toAddMonoidHom

/-- [source] CLS2011 [locator] integral and real block coordinates in section 7.3.
[relation] realization commutes with concatenation.
[status] proved [scope] the actual lattice embedding is preserved. -/
theorem realize_pack (u : Lattice n) (v : Lattice r) :
    realize (pack u v) = pack (realize u) (realize v) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [pack]

/-- [source] CLS2011 [locator] the pairing in M times Z^r used for (7.3.1).
[relation] the full real pairing is the sum of its base and fiber pairings.
[status] proved [scope] arbitrary vectors, without cone conditions. -/
theorem realPairing_split (u v : RealSpace (n + r)) :
    realPairing u v = realPairing (base u) (base v) + realPairing (fiber u) (fiber v) := by
  change (∑ i : Fin (n + r), u i * v i) = _
  rw [Fin.sum_univ_add]
  rfl

/-- [source] CLS2011 [locator] the integral product pairing in section 7.3.
[relation] the lattice pairing is the sum of its two block pairings.
[status] proved [scope] does not pass to a rational or real quotient lattice. -/
theorem pairing_split (u v : Lattice (n + r)) :
    pairing u v = pairing (base u) (base v) + pairing (fiber u) (fiber v) := by
  change (∑ i : Fin (n + r), u i * v i) = _
  rw [Fin.sum_univ_add]
  rfl

/-- [source] CLS2011 [locator] the projection of the split vector-bundle fan.
[relation] the real extension of the integral projection is the block projection.
[status] proved [scope] fixes the toric morphism on the entire real vector space. -/
theorem realExtension_projection (u : RealSpace (n + r)) :
    ConeMorphismStatements.realExtension (projection (n := n) (r := r)) u = base u := by
  funext j
  simp [ConeMorphismStatements.realExtension, projection, split, base,
    LatticeTorusStatements.coordinateVector, Fin.sum_univ_add, Pi.single_apply]

end Toric.FullBook.BlockLattice
