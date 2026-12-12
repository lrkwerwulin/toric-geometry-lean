module

public import Toric.FullBook.SplitProjectiveRays
public import Toric.FullBook.PrimitiveRelations

/-! # The exact fan and primitive collections of CLS Example 7.3.5 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric Toric.FanoMirrorStatements
open scoped Classical

namespace Toric.FullBook.SplitProjectiveFans

variable (s r : ℕ) (a : Fin r → ℤ)

/-- [source] CLS2011 [locator] Example 7.3.5, Sigma_E.
[relation] an actual rational fan with exactly the faces of the displayed cones and exactly the displayed primitive rays.
[status] structure definition [scope] existence, smoothness and completeness are conclusions below. -/
structure Data where
  fan : FiniteRationalFan (s + r)
  cones_iff : ∀ C, C ∈ fan.cones ↔ ∃ j i,
    C.IsFaceOf (SplitProjectiveRays.maximalCone s r a j i)
  rays : RayEnumeration fan
  index : Fin rays.count ≃ (Fin (s + 1) ⊕ Fin (r + 1))
  ray_formula : ∀ ρ, rays.vector ρ = SplitProjectiveRays.ray s r a (index ρ)

/-- [source] CLS2011 [locator] Example 7.3.5, existence of the displayed fan.
[relation] the prescribed admissible twists give the exact fan and ray enumeration.
[status] statement; unproved [scope] fan axioms and ray primitivity are not assumed by the numerical input. -/
def existenceStatement : Prop := SplitProjectiveRays.Admissible s r a → Nonempty (Data s r a)

variable (A : Data s r a)

/-- [source] CLS2011 [locator] the maximal-cone formula in Example 7.3.5.
[relation] maximality in the original fan is equivalent to one of the displayed omitted-pair cones.
[status] statement; unproved [scope] includes both directions, beyond the defining face closure. -/
def maximalConesStatement : Prop := SplitProjectiveRays.Admissible s r a → ∀ C,
  IsMaximalCone A.fan C ↔ ∃ j i, C = SplitProjectiveRays.maximalCone s r a j i

/-- [source] CLS2011 [locator] Example 7.3.5, smoothness and completeness.
[relation] the actual fan satisfies the integral-basis condition and covers the whole real space.
[status] statement; unproved [scope] geometric smoothness is a separate target on the fan scheme. -/
def smoothCompleteStatement : Prop := SplitProjectiveRays.Admissible s r a →
  IsSmooth A.fan ∧ IsComplete A.fan

/-- [source] CLS2011 [locator] Example 7.3.5, the count s+r+2.
[relation] count the actual primitive rays using the specified bijective labeling.
[status] proved [scope] no assertion about Picard rank is inferred without its geometric comparison. -/
theorem ray_count : A.rays.count = (s + 1) + (r + 1) := by
  simpa using Fintype.card_congr A.index

/-- [source] CLS2011 [locator] the primitive collection {v_0,...,v_s} in Example 7.3.5.
[relation] select exactly the base-labeled rays of the actual enumeration.
[status] construction [scope] distinctness comes from the stored bijection. -/
def baseCollection : Finset (Fin A.rays.count) :=
  Finset.univ.filter (fun ρ => ∃ j, A.index ρ = Sum.inl j)

/-- [source] CLS2011 [locator] the primitive collection {e_0,...,e_r} in Example 7.3.5.
[relation] select exactly the fiber-labeled rays of the actual enumeration.
[status] construction [scope] uses the same ray family as the fan. -/
def fiberCollection : Finset (Fin A.rays.count) :=
  Finset.univ.filter (fun ρ => ∃ i, A.index ρ = Sum.inr i)

/-- [source] CLS2011 [locator] Example 7.3.5 and the classification discussion after it.
[relation] the two displayed collections are precisely all primitive collections.
[status] statement; unproved [scope] extremality and generation of the geometric Mori cone remain separate assertions. -/
def primitiveCollectionsStatement : Prop := SplitProjectiveRays.Admissible s r a →
  ∀ P, CoxRing.IsPrimitiveCollection A.rays P ↔
    P = baseCollection s r a A ∨ P = fiberCollection s r a A

end Toric.FullBook.SplitProjectiveFans
