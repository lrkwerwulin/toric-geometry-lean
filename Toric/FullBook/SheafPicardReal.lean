module

public import Toric.PicardGroupStructureStatements
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Actual invertible-sheaf Picard classes, their real scalar extension and Cartier map -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory AlgebraicGeometry
open Toric.CartierDivisorStatements Toric.CartierTensorStatements Toric.CartierPicardStatements
open Toric.PicardGroupStructureStatements
open scoped TensorProduct

namespace Toric.FullBook.SheafPicardReal

variable (X : Scheme) [IsIntegral X]

/-- [source] CLS2011; Stacks01CX [locator] Theorem 6.0.20, Proposition 6.0.22 and Picard scalar extension before (6.3.2).
[relation] named proof obligations for the ORIGINAL invertible-sheaf isomorphism quotient, its prescribed tensor group and its FIXED Cartier class map.
[status] proposition structure [scope] no arbitrary group operation, abstract Picard group or comparison map is a field. Existence is a conclusion below. -/
structure Realization : Prop where
  tensorClosed : ∀ L M : X.Modules, tensorInvertibleStatement X L M
  tensorWellDefined : tensorClassWellDefinedStatement X tensorClosed
  tensorLaws : picardTensorLawsStatement X tensorClosed tensorWellDefined
  descent : cartierToPicardDescentStatement X
  bijective : cartierClassToPicardBijectiveStatement X descent
  tensorCompatible : cartierPicardTensorCompatibilityStatement X tensorClosed tensorWellDefined descent

/-- [source] CLS2011; Stacks01CX [locator] Theorem 6.0.20(a), Proposition 6.0.22 and actual Picard tensor laws.
[relation] the ORIGINAL actual invertible-sheaf quotient has its prescribed tensor group and fixed Cartier additive comparison.
[status] statement; unproved [scope] all tensor/descent/bijectivity laws are conclusions, not a global group instance or an arbitrary supplied equivalence. -/
def realizationStatement : Prop := Nonempty (Realization X)

/-- [source] CLS2011; Stacks01CX [locator] the actual Picard group used before equation (6.3.2).
[relation] the ORIGINAL actual sheaf-isomorphism quotient with its prescribed tensor addition, unit sheaf zero and tensor inverse.
[status] construction conditional on the named original laws [scope] reuses the actual native picardAddCommGroup; no global instance on all PicardClass types is installed. -/
@[instance_reducible] def group (R : Realization X) : AddCommGroup (PicardClass X) :=
  picardAddCommGroup X R.tensorClosed R.tensorWellDefined R.tensorLaws

/-- [source] CLS2011 [locator] the actual Picard group used before (6.3.2).
[relation] the SAME original invertible-sheaf isomorphism quotient, named together with its fixed tensor-law realization for native instance inference.
[status] type alias [scope] no new quotient, arbitrary group or class is introduced; ofClass below is the identity on original classes. -/
def Carrier (_R : Realization X) := PicardClass X

/-- [source] CLS2011; Stacks01CX [locator] the prescribed Picard tensor group before (6.3.2).
[relation] the named ORIGINAL carrier has exactly the fixed native tensor group of its realization.
[status] construction conditional on the named laws [scope] naming the carrier retains the original group parameter in native instance inference. -/
@[instance_reducible] instance carrierGroup (R : Realization X) : AddCommGroup (Carrier X R) := group X R

/-- [source] CLS2011 [locator] actual sheaf classes in Pic(X) before (6.3.2).
[relation] an ORIGINAL invertible-sheaf class is the SAME element of the named carrier with its prescribed tensor group.
[status] construction [scope] the map is literally the identity on the original quotient. -/
def ofClass (R : Realization X) (p : PicardClass X) : Carrier X R := p

/-- [source] CLS2011 [locator] Pic(X)_R before equation (6.3.2).
[relation] the ACTUAL real tensor product of the ORIGINAL invertible-sheaf Picard quotient with its prescribed group.
[status] construction [scope] R is proof data for the original operations; this space is not the Cartier quotient renamed as a sheaf Picard group. R is first by canonical tensor symmetry. -/
abbrev Space (R : Realization X) := ℝ ⊗[ℤ] Carrier X R

/-- [source] CLS2011; Mathlib401d [locator] Pic(X)_R before (6.3.2); native tensor additive group.
[relation] the ACTUAL tensor space carries its native additive group.
[status] proved construction [scope] exposes the fixed native tensor instance across the named space definition. -/
@[instance_reducible] instance spaceAddCommGroup (R : Realization X) : AddCommGroup (Space X R) :=
  inferInstanceAs (AddCommGroup (ℝ ⊗[ℤ] Carrier X R))

/-- [source] CLS2011; Mathlib401d [locator] Pic(X)_R before (6.3.2); native tensor scalar extension.
[relation] the ACTUAL original sheaf-Picard scalar extension has its standard real vector-space structure.
[status] proved construction [scope] no replacement coordinate vector space or arbitrary real action is supplied. -/
@[instance_reducible] instance spaceModule (R : Realization X) : Module ℝ (Space X R) :=
  inferInstanceAs (Module ℝ (ℝ ⊗[ℤ] Carrier X R))

/-- [source] CLS2011 [locator] Pic(X) maps into Pic(X)_R before (6.3.2).
[relation] the ORIGINAL actual sheaf class maps to one tensor that SAME class.
[status] construction [scope] injectivity is NOT assumed; the integral Picard group is the prescribed native tensor group. -/
def classMap (R : Realization X) : Carrier X R →+ Space X R := {
    toFun p := (1 : ℝ) ⊗ₜ[ℤ] p
    map_zero' := by
      change (1 : ℝ) ⊗ₜ[ℤ] (0 : Carrier X R) = 0
      simp only [TensorProduct.tmul_zero]
    map_add' p q := by
      change (1 : ℝ) ⊗ₜ[ℤ] (p + q) = (1 : ℝ) ⊗ₜ[ℤ] p + (1 : ℝ) ⊗ₜ[ℤ] q
      exact TensorProduct.tmul_add _ _ _ }

/-- [source] CLS2011 [locator] actual real Picard classes before (6.3.2).
[relation] evaluate the FIXED one-tensor class map at an ORIGINAL sheaf-isomorphism class.
[status] construction [scope] the carrier remains the independently defined invertible-sheaf quotient. -/
def value (R : Realization X) (p : PicardClass X) : Space X R := classMap X R (ofClass X R p)

/-- [source] CLS2011 [locator] tensor addition of the original real Picard classes.
[relation] the ORIGINAL sheaf tensor operation maps to addition in the ACTUAL real tensor space.
[status] proved conditional on the named original tensor laws [scope] uses the prescribed tensor operation, not an arbitrary chosen group structure. -/
theorem value_tensor (R : Realization X) (p q : PicardClass X) :
    value X R (picardTensor X R.tensorClosed R.tensorWellDefined p q) = value X R p + value X R q := by
  exact (classMap X R).map_add (ofClass X R p) (ofClass X R q)

/-- [source] CLS2011 [locator] the structure-sheaf unit in Pic(X)_R.
[relation] the ORIGINAL unit sheaf class maps to zero in the ACTUAL real Picard space.
[status] proved conditional on the named original tensor laws [scope] no original geometric class is changed. -/
theorem value_unit (R : Realization X) : value X R (unitPicardClass X) = 0 := by
  exact (classMap X R).map_zero

/-- [source] CLS2011 [locator] the integral Picard image called a lattice before (6.3.2).
[relation] the ACTUAL integral submodule is the image of the ORIGINAL fixed one-tensor class map.
[status] construction [scope] no arbitrary lattice, basis, rank or supplied integer generators are substituted. -/
def integralImage (R : Realization X) : Submodule ℤ (Space X R) := (classMap X R).toIntLinearMap.range

/-- [source] CLS2011 [locator] the original Picard classes in their real tensor space, before (6.3.2).
[relation] every ORIGINAL sheaf class maps into the ACTUAL integral image submodule.
[status] proved [scope] gives its original representative, not a separately chosen integral vector. -/
theorem value_mem_image (R : Realization X) (p : PicardClass X) : value X R p ∈ integralImage X R := by
  exact ⟨ofClass X R p, rfl⟩

/-- [source] CLS2011 [locator] the actual Cartier quotient model used for Picard before (6.3.2).
[relation] the native real tensor product of the ORIGINAL principal-Cartier quotient.
[status] construction [scope] kept distinct from the actual invertible-sheaf quotient Space. -/
abbrev CartierSpace := ℝ ⊗[ℤ] CartierClassGroup X

/-- [source] CLS2011 [locator] Theorem 6.0.20(a), Proposition 6.0.22 and the Cartier/Picard interpretation of (6.3.2).
[relation] the native FIXED additive equivalence sends original Cartier classes to original actual O(D) sheaf classes.
[status] construction conditional on the named original comparison laws [scope] no arbitrary additive equivalence is selected. -/
def cartierEquiv (R : Realization X) : CartierClassGroup X ≃+ Carrier X R :=
  cartierPicardAddEquiv X R.tensorClosed R.tensorWellDefined R.tensorLaws
    R.descent R.bijective R.tensorCompatible

/-- [source] CLS2011; Mathlib401d [locator] actual real Picard comparison before (6.3.2); LinearEquiv.baseChange.
[relation] real scalar extension of the ORIGINAL FIXED Cartier/Picard additive equivalence.
[status] construction conditional on the explicit original comparison laws [scope] this is an actual native real-linear equivalence of the two independently defined tensor spaces, not merely an existence target or dimension equality. -/
def realCartierEquiv (R : Realization X) : CartierSpace X ≃ₗ[ℝ] Space X R :=
  (cartierEquiv X R).toIntLinearEquiv.baseChange ℤ ℝ _ _

/-- [source] CLS2011 [locator] the ORIGINAL representative map [D] to [O(D)] in the real comparison before (6.3.2).
[relation] the constructed real equivalence sends EVERY original Cartier divisor representative to exactly its original actual sheaf class tensor one.
[status] proved conditional on the named original comparison laws [scope] fixes the real comparison on every original divisor; no unrelated abstract equivalence can replace it. -/
theorem realCartierEquiv_on_divisor (R : Realization X) (D : CartierDivisor X) :
    realCartierEquiv X R ((1 : ℝ) ⊗ₜ[ℤ] cartierClassMap X D) = value X R (cartierToPicard X D) := by
  rfl

/-- [source] CLS2011; Mathlib401d [locator] the lattice in Pic(X)_R before (6.3.2); moduleTopology.
[relation] the canonical real module topology on the ACTUAL original invertible-sheaf Picard tensor space.
[status] construction [scope] no arbitrary norm or coordinate lattice determines the topology. -/
@[instance_reducible] def topology (R : Realization X) : TopologicalSpace (Space X R) :=
  moduleTopology ℝ (Space X R)

end Toric.FullBook.SheafPicardReal
