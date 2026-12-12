module

public import Toric.FullBook.BlockLattice
public import Toric.FanSchemeStatements
public import Toric.PolytopeSupportStatements

/-! # The simultaneous epigraph cones of a direct sum of Cartier line bundles -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric

namespace Toric.FullBook.SplitBundleCones

open FanoMirrorStatements FanSchemeStatements PolytopeSupportStatements ConeMorphismStatements

variable {n r : ℕ}

/-- [source] CLS2011 [locator] the inequalities after (7.3.1).
[relation] the base block as an actual real linear map.
[status] construction [scope] uses the fixed N times Z^r coordinates. -/
def baseMap : RealSpace (n + r) →ₗ[ℝ] RealSpace n where
  toFun := BlockLattice.base
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- [source] CLS2011 [locator] the i-th fiber coordinate after (7.3.1).
[relation] one specified coordinate of the fiber block as a real linear map.
[status] construction [scope] independent of the local Cartier exponents. -/
def fiberMap (i : Fin r) : RealSpace (n + r) →ₗ[ℝ] ℝ where
  toFun x := BlockLattice.fiber x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- [source] CLS2011 [locator] lambda_i minus phi_(D_i) after (7.3.1).
[relation] each exact linear inequality for the split vector-bundle cone.
[status] construction [scope] m_i is the support exponent of D_i. -/
def excess (m : Fin r → Lattice n) (i : Fin r) : RealSpace (n + r) →ₗ[ℝ] ℝ :=
  fiberMap i - (realPairing (realize (m i))).comp baseMap

/-- [source] CLS2011 [locator] tilde sigma after (7.3.1); Exercise 7.3.3.
[relation] the actual cone above all r local support functions simultaneously.
[status] construction [scope] all inequalities are retained and closure is proved. -/
def cone (C : Cone n) (m : Fin r → Lattice n) : Cone (n + r) where
  carrier := {x | BlockLattice.base x ∈ C ∧ ∀ i, 0 ≤ excess m i x}
  zero_mem' := by
    refine ⟨?_, fun i => by simp⟩
    change (0 : RealSpace n) ∈ C
    exact C.zero_mem
  add_mem' := by
    intro x y hx hy
    exact ⟨C.add_mem hx.1 hy.1, fun i => by
      simpa only [map_add] using add_nonneg (hx.2 i) (hy.2 i)⟩
  smul_mem' := by
    intro a x hx
    refine ⟨C.smul_mem a.property hx.1, fun i => ?_⟩
    change 0 ≤ excess m i ((a : ℝ) • x)
    simpa only [map_smul, smul_eq_mul] using mul_nonneg a.property (hx.2 i)

/-- [source] CLS2011 [locator] the displayed simultaneous inequalities after (7.3.1).
[relation] cone membership is exactly the written base condition and every fiber lower bound.
[status] proved [scope] no rank-one specialization. -/
theorem mem_cone (C : Cone n) (m : Fin r → Lattice n) (x : RealSpace (n + r)) :
    x ∈ cone C m ↔ BlockLattice.base x ∈ C ∧
      ∀ i, realPairing (realize (m i)) (BlockLattice.base x) ≤ BlockLattice.fiber x i := by
  change (BlockLattice.base x ∈ C ∧ ∀ i : Fin r,
    0 ≤ BlockLattice.fiber x i - realPairing (realize (m i)) (BlockLattice.base x)) ↔ _
  simp only [sub_nonneg]

/-- [source] CLS2011 [locator] the split vector-bundle fan after (7.3.1).
[relation] simultaneous epigraphs over a strongly convex cone remain strongly convex.
[status] proved [scope] every fiber coordinate is forced to zero in the lineality. -/
theorem stronglyConvex (C : Cone n) (m : Fin r → Lattice n) (hC : StronglyConvex C) :
    StronglyConvex (cone C m) := by
  intro x hx hn
  have hnB : BlockLattice.base (-x) = -BlockLattice.base x := rfl
  have hb : BlockLattice.base x = 0 := hC _ hx.1 (by rw [← hnB]; exact hn.1)
  have hf : BlockLattice.fiber x = 0 := by
    funext i
    have he : excess m i x = 0 :=
      le_antisymm (by simpa only [map_neg, neg_nonneg] using hn.2 i) (hx.2 i)
    simpa [excess, baseMap, fiberMap, hb] using he
  apply (BlockLattice.split ℝ n r).injective
  exact Prod.ext hb hf

/-- [source] CLS2011 [locator] rationality of the cones used in Exercise 7.3.3.
[relation] integral simultaneous epigraphs preserve rational polyhedrality.
[status] statement; unproved [scope] no new generators are assumed in this predicate. -/
def rationalStatement (C : Cone n) (m : Fin r → Lattice n) : Prop :=
  RationalPolyhedral C → RationalPolyhedral (cone C m)

/-- [source] CLS2011 [locator] the graph cones in the split bundle construction.
[relation] the zero face of the sum of the nonnegative excess functionals.
[status] construction [scope] all local graph equalities are imposed simultaneously. -/
def graph (C : Cone n) (m : Fin r → Lattice n) : Cone (n + r) :=
  exposedFace (cone C m) (∑ i, excess m i)

/-- [source] CLS2011 [locator] the graph-face argument extended from Proposition 7.3.1.
[relation] the simultaneous graph is an actual face of the epigraph cone.
[status] proved [scope] nonnegativity follows term by term. -/
theorem graph_isFace (C : Cone n) (m : Fin r → Lattice n) : (graph C m).IsFaceOf (cone C m) := by
  apply exposedFace_isFace
  intro x hx
  simp only [LinearMap.sum_apply]
  exact Finset.sum_nonneg (fun i _ => hx.2 i)

/-- [source] CLS2011 [locator] the toric projection after (7.3.1).
[relation] the actual integral block projection preserves each simultaneous epigraph cone.
[status] proved [scope] no alternate map is selected. -/
theorem projection_preserves (C : Cone n) (m : Fin r → Lattice n) :
    PreservesCone (BlockLattice.projection (r := r)) (cone C m) C := by
  intro x hx
  rw [BlockLattice.realExtension_projection]
  exact hx.1

/-- [source] CLS2011 [locator] the local vector-bundle coordinates in Exercise 7.3.3.
[relation] the i-th fiber exponent is (-m_i,e_i) in the actual dual lattice.
[status] construction [scope] all r fiber coordinates are separately specified. -/
def fiberExponent (m : Fin r → Lattice n) (i : Fin r) : Lattice (n + r) :=
  BlockLattice.pack (-m i) (Pi.single i 1)

/-- [source] CLS2011 [locator] regularity of the local fiber coordinates in Exercise 7.3.3.
[relation] each (-m_i,e_i) lies in the dual of the simultaneous epigraph cone.
[status] proved [scope] uses exactly its corresponding inequality. -/
theorem fiberExponent_mem (C : Cone n) (m : Fin r → Lattice n) (i : Fin r) :
    fiberExponent m i ∈ dualSemigroup (cone C m) := by
  intro x hx
  change 0 ≤ realPairing x (realize (BlockLattice.pack (-m i) (Pi.single i 1)))
  rw [BlockLattice.realize_pack, BlockLattice.realPairing_split]
  have hc : realPairing (BlockLattice.base x) (realize (m i)) =
      realPairing (realize (m i)) (BlockLattice.base x) := by
    change (∑ j, BlockLattice.base x j * realize (m i) j) =
      ∑ j, realize (m i) j * BlockLattice.base x j
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have he : realPairing (BlockLattice.fiber x) (realize (Pi.single i 1)) =
      BlockLattice.fiber x i := by
    simp [realPairing, realize, Pi.single_apply, mul_ite]
  simpa [excess, baseMap, fiberMap, hc, he, sub_eq_add_neg, add_comm] using hx.2 i

/-- [source] CLS2011 [locator] the actual regular fiber character in Exercise 7.3.3.
[relation] the integral exponent as an element of the chart dual semigroup.
[status] construction [scope] dual membership is proved above. -/
def fiberCharacter (C : Cone n) (m : Fin r → Lattice n) (i : Fin r) : dualSemigroup (cone C m) :=
  ⟨fiberExponent m i, fiberExponent_mem C m i⟩

variable (fan : FiniteRationalFan n) (R : RayEnumeration fan)
variable (a : Fin r → DivisorCoefficients R) (d : ∀ i, LocalCartierData fan R (a i))

/-- [source] CLS2011 [locator] the lifted-ray presentation following (7.3.1).
[relation] all vertical basis rays and all original rays lifted by every negative coefficient.
[status] construction [scope] the ray list contains exactly the original rays in the specified base cone. -/
def generator (σ : ConeIndex fan) :
    Fin r ⊕ {j : Fin R.count // realize (R.vector j) ∈ σ.val} → Lattice (n + r) :=
  Sum.elim (fun i => BlockLattice.pack 0 (Pi.single i 1))
    (fun j => BlockLattice.pack (R.vector j.val) (fun i => -a i j.val))

/-- [source] CLS2011 [locator] the two presentations of tilde sigma following (7.3.1).
[relation] the simultaneous inequality cone equals the displayed finite lifted-ray cone.
[status] statement; unproved [scope] uses the same original divisors and their integral local support data. -/
def generatorsStatement : Prop := ∀ σ : ConeIndex fan,
  cone σ.val (fun i => (d i).linearPart σ) = coneOf (generator fan R a σ)

end Toric.FullBook.SplitBundleCones
