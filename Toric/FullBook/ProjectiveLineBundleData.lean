module

public import Toric.FullBook.ProjectiveGeometry
public import Toric.FullBook.AlgebraicVectorBundles
public import Mathlib.Basic.Complex.Basic

/-!
# Coordinate transition functions of the projective tautological line bundle

All ratios below are actual regular sections of the structure sheaf of the
polynomial Proj. The convention is that local fiber coordinates satisfy
s_i = g_ij s_j. Thus the tautological bundle has g_ij = x_i/x_j.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace Toric.FullBook.ProjectiveLineBundleData

attribute [local instance] MvPolynomial.gradedAlgebra

variable (n : ℕ)

abbrev Polynomial := MvPolynomial (Fin (n + 1)) ℂ
abbrev grading := ProjectiveGeometry.projectiveGrading ℂ n
abbrev Base := ProjectiveGeometry.projectiveSpace ℂ n

/-- [source] CLS2011 [locator] Example 6.0.19, standard projective chart U_i.
[relation] the actual Proj basic open D_+(x_i).
[status] construction [scope] points are homogeneous primes of the polynomial ring. -/
def chart (i : Fin (n + 1)) : (Base n).Opens := Proj.basicOpen (grading n) (MvPolynomial.X i)

/-- [source] CLS2011 [locator] Example 6.0.19, coordinate quotients on the chart x_j nonzero.
[relation] an actual regular section x_i/x_j on any open contained in D_+(x_j).
[status] construction [scope] equal-degree homogeneous fractions define the structure-sheaf section. -/
def ratioOn (U : (Base n).Opens) (i j : Fin (n + 1)) (h : U ≤ chart n j) : Γ(Base n, U) :=
  ⟨fun p => HomogeneousLocalization.mk
    ⟨1, ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i⟩,
      ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X ℂ j⟩, h p.property⟩,
    fun p => ⟨U, p.property, 𝟙 U, 1,
      ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i⟩,
      ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X ℂ j⟩,
      fun q => h q.property, fun _ => rfl⟩⟩

/-- [source] CLS2011 [locator] restriction of coordinate quotients in Example 6.0.19.
[relation] restricting the actual section x_i/x_j gives the same fraction on the smaller open.
[status] proved [scope] inclusion witnesses do not change the underlying section. -/
theorem restrict_ratioOn {U V : (Base n).Opens} (hUV : V ≤ U)
    (i j : Fin (n + 1)) (hU : U ≤ chart n j) :
    TransitionMatrices.restrictRing (Base n) hUV (ratioOn n U i j hU) =
      ratioOn n V i j (hUV.trans hU) := rfl

/-- [source] CLS2011 [locator] x_i/x_i=1 in the trivialization of Example 6.0.19.
[relation] the diagonal coordinate ratio is the unit section.
[status] proved [scope] equality is in the actual structure-sheaf ring. -/
theorem ratioOn_self (U : (Base n).Opens) (i : Fin (n + 1)) (h : U ≤ chart n i) :
    ratioOn n U i i h = 1 := by
  apply Subtype.ext
  funext p
  change (ratioOn n U i i h).val p = 1
  apply HomogeneousLocalization.val_injective
  simp only [ratioOn, HomogeneousLocalization.val_mk,
    HomogeneousLocalization.val_one]
  exact Localization.mk_self ⟨MvPolynomial.X i, h p.property⟩

/-- [source] CLS2011 [locator] coordinate transition cocycle, Example 6.0.19.
[relation] (x_i/x_j)(x_j/x_k)=x_i/x_k as actual regular sections.
[status] proved [scope] denominators are invertible on the specified common open. -/
theorem ratioOn_mul (U : (Base n).Opens) (i j k : Fin (n + 1))
    (hj : U ≤ chart n j) (hk : U ≤ chart n k) :
    ratioOn n U i j hj * ratioOn n U j k hk = ratioOn n U i k hk := by
  apply Subtype.ext
  funext p
  change (ratioOn n U i j hj).val p * (ratioOn n U j k hk).val p =
    (ratioOn n U i k hk).val p
  apply HomogeneousLocalization.val_injective
  simp only [ratioOn, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.val_mk]
  rw [Localization.mk_mul, Localization.mk_eq_mk_iff]
  apply Localization.r_of_eq
  simp only [Submonoid.coe_mul]
  ring

/-- [source] CLS2011 [locator] invertible transition functions in Example 6.0.19.
[relation] x_i/x_j is a unit on D_+(x_i) intersection D_+(x_j).
[status] construction [scope] its specified inverse is x_j/x_i. -/
def ratioUnit (U : (Base n).Opens) (i j : Fin (n + 1))
    (hi : U ≤ chart n i) (hj : U ≤ chart n j) : Γ(Base n, U)ˣ where
  val := ratioOn n U i j hj
  inv := ratioOn n U j i hi
  val_inv := by rw [ratioOn_mul, ratioOn_self]
  inv_val := by rw [ratioOn_mul, ratioOn_self]

/-- [source] CLS2011 [locator] standard chart cover in Example 6.0.19.
[relation] every homogeneous prime of projective space lies in some coordinate chart.
[status] proved [scope] includes projective zero-space. -/
theorem charts_cover : ∀ p : Base n, ∃ i : Fin (n + 1), p ∈ chart n i := by
  have htop : (⨆ i, chart n i) = ⊤ := by
    apply Proj.iSup_basicOpen_eq_top'
    · intro i
      exact ⟨1, MvPolynomial.isHomogeneous_X ℂ i⟩
    · apply top_unique
      intro p _
      induction p using MvPolynomial.induction_on with
      | C a =>
          exact (Algebra.adjoin (grading n 0) (Set.range (MvPolynomial.X))).algebraMap_mem
            ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a⟩
      | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
      | mul_X p i hp => exact mul_mem (hp trivial) (Algebra.subset_adjoin ⟨i, rfl⟩)
  intro p
  apply Opens.mem_iSup.mp
  rw [htop]
  trivial

/-- [source] CLS2011 [locator] affine charts of projective space, Example 6.0.19.
[relation] every coordinate chart is an actual affine open subscheme.
[status] proved [scope] follows from the positive-degree Proj localization isomorphism. -/
theorem chart_isAffine (i : Fin (n + 1)) : IsAffineOpen (chart n i) :=
  Proj.isAffineOpen_basicOpen (grading n) (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X ℂ i) (by decide)

/-- [source] CLS2011 [locator] restriction of transition units in (6.0.2).
[relation] restricting a coordinate-ratio unit gives the same unit on the smaller open.
[status] proved [scope] both numerator and denominator are nonvanishing there. -/
theorem restrict_ratioUnit {U V : (Base n).Opens} (hUV : V ≤ U)
    (i j : Fin (n + 1)) (hi : U ≤ chart n i) (hj : U ≤ chart n j) :
    Units.map (TransitionMatrices.restrictRing (Base n) hUV) (ratioUnit n U i j hi hj) =
      ratioUnit n V i j (hUV.trans hi) (hUV.trans hj) := by
  apply Units.ext
  exact restrict_ratioOn n hUV i j hj

/-- [source] CLS2011 [locator] diagonal transition in (6.0.2).
[relation] the coordinate-ratio unit x_i/x_i is one.
[status] proved [scope] identity in the actual unit group of regular sections. -/
theorem ratioUnit_self (U : (Base n).Opens) (i : Fin (n + 1)) (h : U ≤ chart n i) :
    ratioUnit n U i i h h = 1 := Units.ext (ratioOn_self n U i h)

/-- [source] CLS2011 [locator] inverse transition in (6.0.2).
[relation] interchanging numerator and denominator inverts the regular unit.
[status] proved [scope] all inclusion proofs refer to the same open. -/
theorem ratioUnit_symm (U : (Base n).Opens) (i j : Fin (n + 1))
    (hi : U ≤ chart n i) (hj : U ≤ chart n j) :
    ratioUnit n U j i hj hi = (ratioUnit n U i j hi hj)⁻¹ := Units.ext rfl

/-- [source] CLS2011 [locator] transition cocycle in (6.0.2).
[relation] coordinate-ratio units obey the cocycle multiplication law.
[status] proved [scope] equality in the unit group, not only equality of point values. -/
theorem ratioUnit_mul (U : (Base n).Opens) (i j k : Fin (n + 1))
    (hi : U ≤ chart n i) (hj : U ≤ chart n j) (hk : U ≤ chart n k) :
    ratioUnit n U i j hi hj * ratioUnit n U j k hj hk = ratioUnit n U i k hi hk :=
  Units.ext (ratioOn_mul n U i j k hj hk)

/-- [source] CLS2011 [locator] Examples 6.0.19, 6.0.21, twisting line bundles.
[relation] actual rank-one transition data for O(d), with g_ij=(x_j/x_i)^d.
[status] proved construction [scope] every diagonal, inverse and cocycle identity is verified; negative powers use the actual unit group. -/
def twistingData (d : ℤ) : TransitionMatrices.Data (Base n) (Fin (n + 1)) 1 where
  opens := chart n
  cover := charts_cover n
  transition i j := Matrix.GeneralLinearGroup.scalar (Fin 1)
    (ratioUnit n (chart n i ⊓ chart n j) j i inf_le_right inf_le_left ^ d)
  diagonal i := by rw [ratioUnit_self, one_zpow, map_one]
  inverse i j := by
    rw [Matrix.GeneralLinearGroup.map_scalar, map_zpow, restrict_ratioUnit,
      ratioUnit_symm, inv_zpow, map_inv]
  cocycle i j k := by
    simp only [Matrix.GeneralLinearGroup.map_scalar, map_zpow, restrict_ratioUnit]
    rw [← map_zpow, ← map_zpow, ← map_zpow, ← map_mul, ← mul_zpow]
    congr 2
    rw [mul_comm, ratioUnit_mul]

/-- [source] CLS2011 [locator] Proposition 6.0.16 applied to Example 6.0.19.
[relation] all opens in the constructed twisting transition data are affine.
[status] proved [scope] does not assert existence of a geometric total space without the separate gluing theorem. -/
theorem twistingData_affine (d : ℤ) :
    TransitionMatrices.HasAffineCover (Base n) (twistingData n d) := chart_isAffine n

/-- [source] CLS2011 [locator] Example 6.0.19, transition orientation for the tautological bundle.
[relation] the exponent -1 gives exactly g_ij=x_i/x_j.
[status] proved [scope] equality of actual GL_1 elements on the common projective chart. -/
theorem tautological_transition (i j : Fin (n + 1)) :
    (twistingData n (-1)).transition i j = Matrix.GeneralLinearGroup.scalar (Fin 1)
      (ratioUnit n (chart n i ⊓ chart n j) i j inf_le_left inf_le_right) := by
  change Matrix.GeneralLinearGroup.scalar (Fin 1)
    ((ratioUnit n (chart n i ⊓ chart n j) j i inf_le_right inf_le_left) ^ (-1 : ℤ)) = _
  rw [zpow_neg_one, ratioUnit_symm, inv_inv]

end Toric.FullBook.ProjectiveLineBundleData
