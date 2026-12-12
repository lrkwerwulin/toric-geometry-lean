module

public import Toric.FullBook.ProjectiveFiberCones
public import Toric.FanSchemeStatements
public import Toric.PolytopeSupportStatements

/-! # The exact cones of the toric projective bundle in CLS 7.3.3 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric

namespace Toric.FullBook.ProjectiveBundleCones

open FanoMirrorStatements FanSchemeStatements PolytopeSupportStatements ConeMorphismStatements

/-- [source] CLS2011 [locator] projection N times Z^(r+1) to N times Nbar before 7.3.3.
[relation] keep the base block and apply the original difference quotient to the fiber block.
[status] construction [scope] the same map is defined over integers and reals. -/
def totalProjection (R : Type*) [CommRing R] (n r : ℕ) :
    (Fin (n + (r + 1)) → R) →ₗ[R] (Fin (n + r) → R) where
  toFun x := BlockLattice.pack (BlockLattice.base x)
    (ProjectiveFiberLattice.difference R r (BlockLattice.fiber x))
  map_add' x y := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [BlockLattice.pack, BlockLattice.base, BlockLattice.fiber, ProjectiveFiberLattice.difference] <;> ring
  map_smul' a x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [BlockLattice.pack, BlockLattice.base, BlockLattice.fiber, ProjectiveFiberLattice.difference, mul_sub]

/-- [source] CLS2011 [locator] the product quotient projection in section 7.3.
[relation] its exact formula on every base/fiber pair.
[status] proved [scope] no change of the original base coordinates. -/
theorem totalProjection_pack (R : Type*) [CommRing R] (n r : ℕ)
    (u : Fin n → R) (v : Fin (r + 1) → R) :
    totalProjection R n r (BlockLattice.pack u v) =
      BlockLattice.pack u (ProjectiveFiberLattice.difference R r v) := by
  simp [totalProjection]

/-- [source] CLS2011 [locator] the lattice quotient defining the cones sigma_i.
[relation] the actual additive map on the original product lattice.
[status] construction [scope] identifies the fiber quotient by its already proved coordinate equivalence. -/
def latticeProjection (n r : ℕ) : Lattice (n + (r + 1)) →+ Lattice (n + r) :=
  (totalProjection ℤ n r).toAddMonoidHom

variable {n r : ℕ} (fan : FiniteRationalFan n) (R : RayEnumeration fan)
variable (a : Fin (r + 1) → DivisorCoefficients R)

/-- [source] CLS2011 [locator] the positive lift for the DUAL vector bundle before 7.3.3.
[relation] the original ray is lifted by all coefficients +a_i,rho.
[status] construction [scope] this sign differs deliberately from the vector bundle of direct sum O(D_i). -/
def unprojectedRay (ρ : Fin R.count) : Lattice (n + (r + 1)) :=
  BlockLattice.pack (R.vector ρ) (fun i => a i ρ)

/-- [source] CLS2011 [locator] equation (7.3.3).
[relation] the projected ray has fiber coordinates a_i,rho-a_0,rho.
[status] construction [scope] i ranges over the nonzero original fiber coordinates. -/
def liftedRay (ρ : Fin R.count) : Lattice (n + r) :=
  BlockLattice.pack (R.vector ρ) (fun i => a i.succ ρ - a 0 ρ)

/-- [source] CLS2011 [locator] the positive lift followed by the projective quotient.
[relation] the original quotient map gives exactly the difference-coefficient ray.
[status] proved [scope] verifies the source sign and coordinate ordering. -/
theorem project_unprojectedRay (ρ : Fin R.count) :
    latticeProjection n r (unprojectedRay fan R a ρ) = liftedRay fan R a ρ := by
  change totalProjection ℤ n r (BlockLattice.pack _ _) = _
  rw [totalProjection_pack]
  rfl

/-- [source] CLS2011 [locator] the projective fiber rays in (7.3.2).
[relation] include the exact quotient ray with zero base component.
[status] construction [scope] the zeroth fiber ray is the negative sum of the other rays. -/
def verticalRay (i : Fin (r + 1)) : Lattice (n + r) :=
  BlockLattice.pack 0 (ProjectiveFiberLattice.ray r i)

/-- [source] CLS2011 [locator] the generators of sigma_i in (7.3.3).
[relation] all lifted original rays in sigma and every fiber ray except the ith one.
[status] construction [scope] both parts of the generating set are exact finite subtypes. -/
def generator (σ : ConeIndex fan) (i : Fin (r + 1)) :
    {ρ : Fin R.count // realize (R.vector ρ) ∈ σ.val} ⊕
      {j : Fin (r + 1) // j ≠ i} → Lattice (n + r) :=
  Sum.elim (fun ρ => liftedRay fan R a ρ.val) (fun j => verticalRay j.val)

/-- [source] CLS2011 [locator] the cones sigma_i in Proposition 7.3.3.
[relation] the actual nonnegative hull of the exact displayed integral generators.
[status] construction [scope] no fan axioms or geometric comparison are assumed by this definition. -/
def cone (σ : ConeIndex fan) (i : Fin (r + 1)) : Cone (n + r) :=
  coneOf (generator fan R a σ i)

/-- [source] CLS2011 [locator] the unprojected cones preceding Proposition 7.3.3.
[relation] the positive dual-bundle lifts together with the original orthant facet generators.
[status] construction [scope] uses the same index set as the projected cone. -/
def unprojectedCone (σ : ConeIndex fan) (i : Fin (r + 1)) : Cone (n + (r + 1)) :=
  coneOf (Sum.elim (fun ρ : {ρ : Fin R.count // realize (R.vector ρ) ∈ σ.val} =>
      unprojectedRay fan R a ρ.val)
    (fun j : {j : Fin (r + 1) // j ≠ i} => BlockLattice.pack 0 (Pi.single j.val 1)))

/-- [source] CLS2011 [locator] sigma_i is the image of the original cone under the quotient.
[relation] the actual real extension maps the unprojected cone to the displayed fixed-coordinate cone.
[status] statement; unproved [scope] the quotient map is constructed from the original lattice projection. -/
def imageStatement : Prop := ∀ (σ : ConeIndex fan) (i : Fin (r + 1)),
  (unprojectedCone fan R a σ i).map (realExtension (latticeProjection n r)) = cone fan R a σ i

/-- [source] CLS2011 [locator] rationality of the projective-bundle cones.
[relation] every finite integral generating family gives a rational polyhedral cone.
[status] proved [scope] the finite index is explicitly reindexed by Fin of its cardinality. -/
theorem rational_coneOf {k : ℕ} {ι : Type*} [Fintype ι] (A : ι → Lattice k) : RationalPolyhedral (coneOf A) := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, (fun j => A (e.symm j)), ?_⟩
  unfold coneOf
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨e i, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨e.symm i, rfl⟩

/-- [source] CLS2011 [locator] the rational cones defining Sigma_E in Proposition 7.3.3.
[relation] rational polyhedrality of every explicitly generated projective-bundle cone.
[status] proved [scope] strong convexity and fan existence remain separate geometric targets. -/
theorem cone_rational (σ : ConeIndex fan) (i : Fin (r + 1)) : RationalPolyhedral (cone fan R a σ i) := by
  classical
  exact rational_coneOf _

/-- [source] CLS2011 [locator] projection Sigma_E to the original fan in the proof of 7.3.3.
[relation] the integral base projection sends the constructed cone into its original base cone.
[status] proved [scope] established on the full hull, not only asserted on ray labels. -/
theorem projection_preserves (σ : ConeIndex fan) (i : Fin (r + 1)) :
    PreservesCone (BlockLattice.projection (r := r)) (cone fan R a σ i) σ.val := by
  have h : cone fan R a σ i ≤ σ.val.comap (realExtension (BlockLattice.projection (r := r))) := by
    change Submodule.span (Nonneg ℝ) (Set.range _) ≤ _
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    cases g with
    | inl ρ =>
      simpa [generator, liftedRay, BlockLattice.realExtension_projection, BlockLattice.realize_pack]
        using ρ.property
    | inr j =>
      simpa [generator, verticalRay, BlockLattice.realExtension_projection, BlockLattice.realize_pack]
        using σ.val.zero_mem
  exact fun x hx => h hx

variable (d : ∀ i, LocalCartierData fan R (a i))

/-- [source] CLS2011 [locator] fiber coordinate ratio t_j/t_i for the dual bundle in 7.3.3.
[relation] the quotient-lattice character has base exponent m_j-m_i and fiber exponent delta_j-delta_i.
[status] construction [scope] its sign follows from the positive lift of the dual vector bundle. -/
def ratioExponent (σ : ConeIndex fan) (i j : Fin (r + 1)) : Lattice (n + r) :=
  BlockLattice.pack ((d j).linearPart σ - (d i).linearPart σ)
    (fun k => (if j = k.succ then 1 else 0) - (if i = k.succ then 1 else 0))

/-- [source] CLS2011 [locator] regular projective coordinates on the affine sigma_i chart.
[relation] every specified ratio exponent is in the actual dual cone semigroup.
[status] statement; unproved [scope] the full Cartier conditions for all divisors are retained. -/
def ratioMembershipStatement : Prop := ∀ (σ : ConeIndex fan) (i j : Fin (r + 1)),
  ratioExponent fan R a d σ i j ∈ dualSemigroup (cone fan R a σ i)

end Toric.FullBook.ProjectiveBundleCones
