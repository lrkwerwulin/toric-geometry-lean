module

public import Toric.FullBook.SplitProjectiveGeometry

/-! # The four fan cones and the bundle comparison in CLS Example 7.3.4 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements

namespace Toric.FullBook.HirzebruchBundles

variable (a : ℤ)

/-- [source] CLS2011 [locator] Example 7.3.4, O plus O(a).
[relation] the one-entry twisting vector for the base P^1 and fiber P^1.
[status] construction [scope] nonnegativity is an explicit hypothesis of the existence statement. -/
def twists : Fin 1 → ℤ := fun _ => a

/-- [source] CLS2011 [locator] Example 7.3.4, basis u_1,e_1.
[relation] the base standard vector in the actual rank-two block lattice.
[status] construction [scope] base-first ordering. -/
def u : Lattice (1 + 1) := BlockLattice.pack (fun _ : Fin 1 => 1) 0

/-- [source] CLS2011 [locator] Example 7.3.4, basis u_1,e_1.
[relation] the fiber standard vector in the same lattice.
[status] construction [scope] fiber is the last coordinate. -/
def e : Lattice (1 + 1) := BlockLattice.pack 0 (fun _ : Fin 1 => 1)

/-- [source] CLS2011 [locator] Example 7.3.4, the four displayed cones.
[relation] the actual nonnegative hull of the indicated two integral rays.
[status] construction [scope] used to compare the independent displayed formula with the general fan construction. -/
def pairCone (x y : Lattice (1 + 1)) : Cone (1 + 1) :=
  coneOf (fun i : Fin 2 => if i = 0 then x else y)

/-- [source] CLS2011 [locator] the four maximal cones of H_a in Example 7.3.4.
[relation] exactly Cone(u,e), Cone(u,-e), Cone(-u+a e,e), Cone(-u+a e,-e).
[status] construction [scope] includes all four sign choices from the source. -/
def fourCones : Set (Cone (1 + 1)) :=
  {C | C = pairCone u e ∨ C = pairCone u (-e) ∨
    C = pairCone (-u + a • e) e ∨ C = pairCone (-u + a • e) (-e)}

/-- [source] CLS2011 [locator] Example 7.3.4, identification with the Hirzebruch fan.
[relation] the maximal cones of the specified split fan are exactly the four original cones.
[status] statement; unproved [scope] the associated surface remains the actual fan scheme. -/
def fourConesStatement (A : SplitProjectiveFans.Data 1 1 (twists a)) : Prop :=
  0 ≤ a → ∀ C, IsMaximalCone A.fan C ↔ C ∈ fourCones a

/-- [source] CLS2011 [locator] Example 7.3.4, H_a=P(O plus O(a)) and its projection.
[relation] the same exact fan, dual-convention sheaf projectivization and block-projection compatibility as the general realization, specialized to rank one.
[status] statement; unproved [scope] no surface is identified merely by naming it H_a; the four-cone formula is also required. -/
def bundleStatement : Prop := 0 ≤ a →
  ∃ B : SplitProjectiveGeometry.Realization 1 1 (twists a),
    fourConesStatement a B.totalFan

end Toric.FullBook.HirzebruchBundles
