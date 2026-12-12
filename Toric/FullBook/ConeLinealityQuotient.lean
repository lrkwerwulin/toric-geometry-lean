module

public import Toric.CLS.Chapter01.Cones
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # The actual quotient lattice and real quotient by lineality -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric
open scoped TensorProduct

namespace Toric.FullBook.ConeLinealityQuotient

variable {n : ℕ} (C : Cone n)

/-- [source] CLS2011 [locator] paragraph preceding Theorem 7.1.10; introduction to section 7.2.
[relation] reuse the actual real span of the cone's lineality set.
[status] definition reuse [scope] its equality with C intersect negative C remains the existing explicit carrier target. -/
abbrev lineality := Toric.CLS.Chapter01.Cones.linealitySubspace C

/-- [source] CLS2011 [locator] N_R/W before Theorem 7.1.10.
[relation] the actual quotient vector space by the lineality subspace.
[status] construction [scope] no coordinate basis for the quotient is chosen. -/
abbrev RealQuotient := RealSpace n ⧸ lineality C

/-- [source] CLS2011 [locator] the quotient map N_R to N_R/W.
[relation] the actual quotient linear map restricted to lattice vectors.
[status] construction [scope] its kernel is the integral lineality subgroup. -/
def ambientRealization : Lattice n →+ RealQuotient C :=
  (lineality C).mkQ.toAddMonoidHom.comp realize

/-- [source] CLS2011 [locator] W intersect N before Theorem 7.1.10 and in section 7.2.
[relation] the kernel of the actual lattice-to-real-quotient map.
[status] construction [scope] this records the entire integral intersection, not a selected subgroup of generators. -/
def linealityLattice : AddSubgroup (Lattice n) := (ambientRealization C).ker

/-- [source] CLS2011 [locator] W intersect N.
[relation] the kernel description equals literal membership of the realized lattice vector in W.
[status] proved [scope] follows from the quotient-vector-space zero criterion. -/
theorem mem_linealityLattice (u : Lattice n) :
    u ∈ linealityLattice C ↔ realize u ∈ lineality C := by
  change (lineality C).mkQ (realize u) = 0 ↔ _
  exact Submodule.Quotient.mk_eq_zero _

/-- [source] CLS2011 [locator] N_P=N/(W intersect N), and N_Sigma in section 7.2.
[relation] the actual quotient of the original integral lattice.
[status] construction [scope] not an arbitrarily isomorphic free abelian group. -/
abbrev LatticeQuotient := Lattice n ⧸ linealityLattice C

/-- [source] CLS2011 [locator] the canonical integral quotient map before (7.2.1).
[relation] maps every original lattice vector to its actual quotient class.
[status] construction [scope] surjectivity is the quotient construction's surjectivity. -/
def latticeProjection : Lattice n →+ LatticeQuotient C := QuotientAddGroup.mk' (linealityLattice C)

/-- [source] CLS2011 [locator] (N_P)_R=N_R/W.
[relation] the canonical realization of a quotient lattice class in the real quotient.
[status] construction [scope] well-defined because the subgroup was the exact kernel. -/
def realization : LatticeQuotient C →+ RealQuotient C :=
  QuotientAddGroup.lift (linealityLattice C) (ambientRealization C) le_rfl

/-- [source] CLS2011 [locator] compatibility of the integral and real quotient maps.
[relation] realization sends the class of u to the class of its real coordinate vector.
[status] proved [scope] the exact generator formula. -/
@[simp] theorem realization_projection (u : Lattice n) :
    realization C (latticeProjection C u) = (lineality C).mkQ (realize u) := rfl

/-- [source] CLS2011 [locator] the quotient lattice inside its real vector space.
[relation] different integral quotient classes have different real realizations.
[status] proved [scope] no rationality is needed for this injectivity. -/
theorem realization_injective : Function.Injective (realization C) :=
  (QuotientAddGroup.injective_lift_iff (linealityLattice C) (ambientRealization C) le_rfl).mpr rfl

/-- [source] CLS2011 [locator] sigma_P and sigma_Sigma, the image of the support cone modulo lineality.
[relation] reuse the actual nonnegative hull of the quotient image.
[status] construction [scope] equality with the raw image and its inverse-image property are separate targets. -/
abbrev quotientCone := Toric.CLS.Chapter01.Cones.quotientByLineality C

/-- [source] CLS2011 [locator] Exercise 7.1.6, image cone.
[relation] the conical hull introduces no additional points beyond the actual linear image.
[status] statement; unproved [scope] the input is already a convex cone. -/
def imageStatement : Prop :=
  (quotientCone C : Set (RealQuotient C)) = (lineality C).mkQ '' (C : Set (RealSpace n))

/-- [source] CLS2011 [locator] Exercise 7.1.6 and the properness argument before (7.2.1).
[relation] the quotient cone is strongly convex and its inverse image is exactly C.
[status] statement; unproved [scope] stated on the actual quotient type, without choosing a complement. -/
def quotientStatement : Prop :=
  (∀ x ∈ quotientCone C, -x ∈ quotientCone C → x = 0) ∧
  (lineality C).mkQ ⁻¹' (quotientCone C : Set (RealQuotient C)) = (C : Set (RealSpace n))

/-- [source] CLS2011 [locator] rational lineality and quotient lattice before (7.2.1).
[relation] the integral quotient is free of the expected rank and spans the real quotient after scalar extension.
[status] statement; unproved [scope] rationality is required; the real-linear comparison fixes every integral quotient class. -/
def latticeStatement : Prop := RationalPolyhedral C →
  Module.Free ℤ (LatticeQuotient C) ∧
  Module.finrank ℤ (LatticeQuotient C) + Module.finrank ℝ (lineality C) = n ∧
  ∃ e : (ℝ ⊗[ℤ] LatticeQuotient C) ≃ₗ[ℝ] RealQuotient C,
    ∀ u : Lattice n, e ((1 : ℝ) ⊗ₜ[ℤ] latticeProjection C u) = realization C (latticeProjection C u)

end Toric.FullBook.ConeLinealityQuotient
