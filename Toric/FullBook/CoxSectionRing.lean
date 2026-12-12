module

public import Toric.FullBook.CoxGrading
public import Toric.FullBook.ExternalGrading

/-! # The nonnegative section ring in a fixed Cox degree

The ring is an external direct sum. In particular, equal Cox degrees for
different integers, as can occur with torsion, do not identify its graded
summands. The natural map to the Cox ring need not be injective.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open DirectSum Toric.FanoMirrorStatements

namespace Toric.FullBook.CoxSectionRing

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)
variable (α : CoxRing.DegreeGroup R)

/-- [source] CLS2011 [locator] Theorem 5.4.8, direct sum of S_(k alpha).
[relation] the kth actual Cox homogeneous component, indexed by a nonnegative integer.
[status] construction [scope] torsion in alpha is allowed and does not identify the external indices. -/
def family (k : ℕ) : Submodule ℂ (CoxRing.Ring R) := CoxGrading.piece R (k • α)

instance familyGradedMonoid : SetLike.GradedMonoid (family R α) where
  one_mem := by
    change (1 : CoxRing.Ring R) ∈ CoxGrading.piece R ((0 : ℕ) • α)
    rw [zero_nsmul]
    exact SetLike.GradedOne.one_mem (A := CoxGrading.piece R)
  mul_mem := by
    intro i j a b ha hb
    change a ∈ CoxGrading.piece R (i • α) at ha
    change b ∈ CoxGrading.piece R (j • α) at hb
    change a * b ∈ CoxGrading.piece R ((i + j) • α)
    rw [add_nsmul]
    exact SetLike.GradedMul.mul_mem (A := CoxGrading.piece R) ha hb

/-- [source] CLS2011 [locator] Theorem 5.4.8.
[relation] the actual external direct-sum algebra of the specified Cox components.
[status] construction [scope] multiplication is induced by the actual Cox polynomial product. -/
abbrev Ring := ExternalGrading.Ring ℂ (family R α)

/-- [source] CLS2011 [locator] the nonnegative grading in Theorem 5.4.8.
[relation] the internal degree-k submodule of the actual external section ring.
[status] construction [scope] degrees are nonnegative integers, not the quotient Cox degrees. -/
def grading : ℕ → Submodule ℂ (Ring R α) := ExternalGrading.piece ℂ (family R α)

instance gradingIsGradedAlgebra : GradedAlgebra (grading R α) :=
  ExternalGrading.pieceGradedAlgebra ℂ (family R α)

/-- [source] CLS2011 [locator] homogeneous summand inclusion in Theorem 5.4.8.
[relation] the actual complex-linear map from the kth component to its external summand.
[status] construction [scope] a polynomial keeps the specified integer degree. -/
def component (k : ℕ) : family R α k →ₗ[ℂ] Ring R α :=
  DirectSum.lof ℂ ℕ (fun j => family R α j) k

/-- [source] CLS2011 [locator] grading of the section ring.
[relation] the component inclusion lands in its prescribed internal graded piece.
[status] proved [scope] this is actual range membership. -/
theorem component_mem (k : ℕ) (p : family R α k) : component R α k p ∈ grading R α k := ⟨p, rfl⟩

/-- [source] CLS2011 [locator] the direct sum of Cox pieces preceding Theorem 5.4.8.
[relation] the natural algebra map that forgets the external degree and sums the polynomial components.
[status] construction [scope] injectivity is not asserted when different degrees coincide in the Cox group. -/
def toCox : Ring R α →ₐ[ℂ] CoxRing.Ring R :=
  DirectSum.toAlgebra ℂ (fun j => family R α j) (fun j => (family R α j).subtype)
    rfl (fun _ _ => rfl)

/-- [source] CLS2011 [locator] the component polynomial of the section ring.
[relation] forgetting external degree sends every component to its actual polynomial.
[status] proved [scope] fixes the natural map on all homogeneous elements. -/
theorem toCox_component (k : ℕ) (p : family R α k) : toCox R α (component R α k p) = p.val := by
  simp [toCox, component, DirectSum.toAlgebra, DirectSum.lof_eq_of, DirectSum.toAddMonoid_of]

/-- [source] CLS2011 [locator] Theorem 5.4.8(c)(4).
[relation] the section ring is generated as a complex algebra by its actual degree-one summand.
[status] definition [scope] generators lie in external degree one even if alpha has torsion. -/
def GeneratedInDegreeOne : Prop :=
  Algebra.adjoin ℂ (Set.range (component R α 1)) = (⊤ : Subalgebra ℂ (Ring R α))

end Toric.FullBook.CoxSectionRing
