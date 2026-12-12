module

public import Toric.FullBook.ExtendedLattice
public import Toric.PolytopeSupportStatements
public import Toric.FanSchemeStatements

/-! # Epigraph cones and their fiber characters in CLS 7.3.1 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric

namespace Toric.FullBook.CartierLineCones

open ExtendedLattice FanoMirrorStatements PolytopeSupportStatements ConeMorphismStatements FanSchemeStatements

variable {n : ℕ}

/-- [source] CLS2011 [locator] lambda minus phi_D(u), preceding Proposition 7.3.1.
[relation] the base-coordinate projection as a real linear map.
[status] construction [scope] uses the fixed product-lattice ordering. -/
def baseMap : RealSpace (n + 1) →ₗ[ℝ] RealSpace n where
  toFun := base
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- [source] CLS2011 [locator] the fiber coordinate preceding Proposition 7.3.1.
[relation] the last-coordinate real linear map.
[status] construction [scope] independent of the local Cartier equation. -/
def heightMap : RealSpace (n + 1) →ₗ[ℝ] ℝ where
  toFun := height
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- [source] CLS2011 [locator] the graph inequality in the definition of tilde sigma.
[relation] the actual linear function lambda minus the local Cartier support value.
[status] construction [scope] m is the integral local support exponent, not the local equation exponent -m. -/
def excess (m : Lattice n) : RealSpace (n + 1) →ₗ[ℝ] ℝ :=
  heightMap - (realPairing (realize m)).comp baseMap

/-- [source] CLS2011 [locator] tilde sigma before Proposition 7.3.1.
[relation] the pointed cone of (u,lambda) with u in sigma and lambda at least the local support value.
[status] construction [scope] closure under addition and nonnegative real scaling is proved. -/
def cone (C : Cone n) (m : Lattice n) : Cone (n + 1) where
  carrier := {x | base x ∈ C ∧ 0 ≤ excess m x}
  zero_mem' := by
    refine ⟨?_, by simp⟩
    change (0 : RealSpace n) ∈ C
    exact C.zero_mem
  add_mem' := by
    intro x y hx hy
    exact ⟨C.add_mem hx.1 hy.1, by simpa only [map_add] using add_nonneg hx.2 hy.2⟩
  smul_mem' := by
    intro a x hx
    refine ⟨C.smul_mem a.property hx.1, ?_⟩
    change 0 ≤ excess m ((a : ℝ) • x)
    simpa only [map_smul, smul_eq_mul] using mul_nonneg a.property hx.2

/-- [source] CLS2011 [locator] the epigraph inequality in section 7.3.
[relation] membership is exactly the two written inequalities in the fixed product coordinates.
[status] proved [scope] arbitrary base cone and integral local linear part. -/
theorem mem_cone (C : Cone n) (m : Lattice n) (x : RealSpace (n + 1)) :
    x ∈ cone C m ↔ base x ∈ C ∧ realPairing (realize m) (base x) ≤ height x := by
  change (_ ∧ 0 ≤ height x - realPairing (realize m) (base x)) ↔ _
  rw [sub_nonneg]

/-- [source] CLS2011 [locator] strong convexity of tilde sigma before Proposition 7.3.1.
[relation] the epigraph cone is strongly convex whenever its original cone is.
[status] proved [scope] integrality and rationality are not needed for this part. -/
theorem stronglyConvex (C : Cone n) (m : Lattice n) (hC : StronglyConvex C) :
    StronglyConvex (cone C m) := by
  intro x hx hn
  have hnB : base (-x) = -base x := rfl
  have hb : base x = 0 := hC _ hx.1 (by rw [← hnB]; exact hn.1)
  have he : excess m x = 0 := le_antisymm (by simpa only [map_neg, neg_nonneg] using hn.2) hx.2
  have hh : height x = 0 := by simpa [excess, baseMap, heightMap, hb] using he
  apply (split ℝ n).injective
  exact Prod.ext hb hh

/-- [source] CLS2011 [locator] rational polyhedrality of tilde sigma before Proposition 7.3.1.
[relation] an integral linear epigraph over a rational polyhedral cone is rational polyhedral.
[status] statement; unproved [scope] no generators or rationality proof are assumed for the new cone. -/
def rationalStatement (C : Cone n) (m : Lattice n) : Prop :=
  RationalPolyhedral C → RationalPolyhedral (cone C m)

/-- [source] CLS2011 [locator] hat sigma in the proof of Proposition 7.3.1.
[relation] the actual zero face of lambda minus the local support value.
[status] construction [scope] the graph is an exposed face of the constructed epigraph cone. -/
def graph (C : Cone n) (m : Lattice n) : Cone (n + 1) := exposedFace (cone C m) (excess m)

/-- [source] CLS2011 [locator] hat sigma is a face of tilde sigma, proof of Proposition 7.3.1.
[relation] the graph is an actual cone face, using the nonnegative excess functional.
[status] proved [scope] arbitrary local integral support exponent. -/
theorem graph_isFace (C : Cone n) (m : Lattice n) : (graph C m).IsFaceOf (cone C m) :=
  exposedFace_isFace _ _ (fun _ hx => hx.2)

/-- [source] CLS2011 [locator] the projection of tilde sigma into sigma.
[relation] the original integral projection preserves the actual new cone.
[status] proved [scope] this is the compatibility used to construct the bundle's toric morphism. -/
theorem projection_preserves (C : Cone n) (m : Lattice n) :
    PreservesCone ExtendedLattice.projection (cone C m) C := by
  intro x hx
  rw [realExtension_projection]
  exact hx.1

/-- [source] CLS2011 [locator] chi^(-m_sigma,1), proof of Proposition 7.3.1.
[relation] the specified integral fiber exponent with last coordinate one.
[status] construction [scope] uses the negative of the support linear part. -/
def fiberExponent (m : Lattice n) : Lattice (n + 1) := pack (-m) 1

/-- [source] CLS2011 [locator] (-m_sigma,1) is in the dual of tilde sigma.
[relation] the fiber character is nonnegative on the constructed epigraph cone.
[status] proved [scope] the pairing equals the defining excess. -/
theorem fiberExponent_mem (C : Cone n) (m : Lattice n) : fiberExponent m ∈ dualSemigroup (cone C m) := by
  intro x hx
  change 0 ≤ realPairing x (realize (pack (-m) 1))
  rw [realize_pack, realPairing_split]
  have hc : realPairing (base x) (realize m) = realPairing (realize m) (base x) := by
    change (∑ i, base x i * realize m i) = ∑ i, realize m i * base x i
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  simpa [excess, baseMap, heightMap, hc, sub_eq_add_neg, add_comm] using hx.2

/-- [source] CLS2011 [locator] projection to C in the local trivialization of Proposition 7.3.1.
[relation] the actual element of the dual-cone semigroup defining the fiber coordinate.
[status] construction [scope] membership is proved, not a supplied nonnegativity premise. -/
def fiberCharacter (C : Cone n) (m : Lattice n) : dualSemigroup (cone C m) :=
  ⟨fiberExponent m, fiberExponent_mem C m⟩

variable (fan : FiniteRationalFan n) (R : RayEnumeration fan) (a : DivisorCoefficients R)
variable (d : LocalCartierData fan R a)

/-- [source] CLS2011 [locator] the ray presentation of tilde sigma preceding Proposition 7.3.1.
[relation] the vertical ray and exactly the lifted original rays in the given cone.
[status] construction [scope] the lift is (u_rho,-a_rho), with integral coordinates. -/
def generator (σ : ConeIndex fan) :
    Unit ⊕ {i : Fin R.count // realize (R.vector i) ∈ σ.val} → Lattice (n + 1) :=
  Sum.elim (fun _ => pack 0 1) (fun i => pack (R.vector i.val) (-a i.val))

/-- [source] CLS2011 [locator] both presentations of tilde sigma before Proposition 7.3.1.
[relation] the constructed inequality cone is exactly the cone generated by the written lifted rays and vertical ray.
[status] statement; unproved [scope] the generators come from the same fan, divisor coefficients and local support data. -/
def generatorsStatement : Prop := ∀ σ : ConeIndex fan,
  cone σ.val (d.linearPart σ) = coneOf (generator fan R a σ)

end Toric.FullBook.CartierLineCones
