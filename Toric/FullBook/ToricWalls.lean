module

public import Toric.FullBook.FanGeometry
public import Mathlib.LinearAlgebra.Quotient.Defs

/-! # Actual walls, their integral span quotient and positive primitive generators -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements

namespace Toric.FullBook.ToricWalls

variable {n : ℕ} (fan : FiniteRationalFan n)

/-- [source] CLS2011 [locator] tau=sigma intersect sigma-prime in Sigma(n-1), preceding Proposition 6.3.8.
[relation] two DISTINCT full-dimensional original fan cones meet in the original codimension-one wall.
[status] structure definition [scope] the relation dim(tau)+1=n excludes dimension-zero walls without truncated subtraction. The whole fan need not be complete or smooth. -/
structure Wall where
  left : ConeIndex fan
  right : ConeIndex fan
  face : ConeIndex fan
  distinct : left ≠ right
  intersection : left.val ⊓ right.val = face.val
  leftDimension : ConeFaceStatements.coneDimension left.val = n
  rightDimension : ConeFaceStatements.coneDimension right.val = n
  faceDimension : ConeFaceStatements.coneDimension face.val + 1 = n

variable (W : Wall fan)

/-- [source] CLS2011 [locator] N(tau)_R before Proposition 6.3.8.
[relation] the actual real vector-space quotient by the ORIGINAL real linear span of tau.
[status] construction [scope] uses the cone span rather than its lineality and supplies no arbitrary coordinate line. -/
abbrev RealQuotient := RealSpace n ⧸ ConeFaceStatements.coneSpan W.face.val

/-- [source] CLS2011 [locator] N_tau=Span(tau) intersect N, preceding Proposition 6.3.8.
[relation] map the original lattice into the actual real span quotient.
[status] construction [scope] its kernel defines the full integral span intersection below. -/
def latticeProjection : Lattice n →+ RealQuotient fan W :=
  (ConeFaceStatements.coneSpan W.face.val).mkQ.toAddMonoidHom.comp realize

/-- [source] CLS2011 [locator] N_tau=Span(tau) intersect N, preceding Proposition 6.3.8.
[relation] the exact kernel of the original lattice-to-real-quotient map.
[status] construction [scope] no selected ray-generated sublattice replaces the FULL integral span intersection. -/
abbrev spanLattice : AddSubgroup (Lattice n) := (latticeProjection fan W).ker

/-- [source] CLS2011 [locator] N_tau=Span(tau) intersect N, preceding Proposition 6.3.8.
[relation] the actual integral subgroup is exactly membership of the original realized vector in the real span.
[status] proved [scope] verifies the full intersection, not a finite-index ray sublattice. -/
theorem mem_spanLattice (u : Lattice n) : u ∈ spanLattice fan W ↔
    realize u ∈ ConeFaceStatements.coneSpan W.face.val := by
  change (ConeFaceStatements.coneSpan W.face.val).mkQ (realize u) = 0 ↔ _
  exact Submodule.Quotient.mk_eq_zero _

/-- [source] CLS2011 [locator] N(tau)=N/N_tau, preceding Proposition 6.3.8.
[relation] the actual quotient of the original lattice by its full integral span intersection.
[status] construction [scope] no abstract copy of Z is used to define this quotient. -/
abbrev Quotient := Lattice n ⧸ spanLattice fan W

/-- [source] CLS2011 [locator] the natural map N to N(tau), preceding Proposition 6.3.8.
[relation] the original actual additive quotient map.
[status] construction [scope] surjectivity is the native quotient-map surjectivity. -/
def quotientMap : Lattice n →+ Quotient fan W := QuotientAddGroup.mk' (spanLattice fan W)

/-- [source] CLS2011 [locator] u in sigma-prime intersect N mapping to the MINIMAL positive generator in Proposition 6.3.8.
[relation] the original lattice vector lies in the original right cone, maps to one under a genuine additive coordinate of the ORIGINAL quotient, and all right-cone lattice points have nonnegative coordinate.
[status] structure definition [scope] this fixes both primitive index one and the right-side orientation, not merely an arbitrary nonzero transverse vector. -/
structure Generator where
  vector : Lattice n
  mem_right : realize vector ∈ W.right.val
  coordinate : Quotient fan W ≃+ ℤ
  primitive : coordinate (quotientMap fan W vector) = 1
  nonnegative : ∀ u : Lattice n, realize u ∈ W.right.val →
    0 ≤ coordinate (quotientMap fan W u)

/-- [source] CLS2011 [locator] N(tau) is isomorphic to Z and the choice of u preceding Proposition 6.3.8.
[relation] the actual original wall quotient has a positively oriented primitive generator with a lift INSIDE sigma-prime.
[status] statement; unproved [scope] quotient-coordinate existence and the primitive lift are conclusions; fan completeness is not assumed. -/
def generatorExistenceStatement : Prop := Nonempty (Generator fan W)

/-- [source] CLS2011 [locator] the primitive transverse u in Proposition 6.3.8.
[relation] its actual class in the ORIGINAL quotient lattice is nonzero.
[status] proved [scope] follows from index one under the actual quotient coordinate. -/
theorem generator_nonzero (u : Generator fan W) : quotientMap fan W u.vector ≠ 0 := by
  intro hz
  have h := u.primitive
  rw [hz, map_zero] at h
  exact zero_ne_one h

end Toric.FullBook.ToricWalls
