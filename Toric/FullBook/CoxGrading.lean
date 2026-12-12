module

public import Toric.FullBook.CoxRing
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The actual class-group grading of the Cox polynomial ring

The polynomial grading is the weighted grading whose variable weights are
the images of the standard ray divisors in the coefficient cokernel.
The cokernel is not identified with the geometric class group by notation.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped BigOperators
open Toric.FanoMirrorStatements Toric.ToricClassStatements

namespace Toric.FullBook.CoxGrading

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)

instance degreeDecidableEq : DecidableEq (CoxRing.DegreeGroup R) := Classical.decEq _

/-- [source] CLS2011 [locator] degree of x_rho in sections 5.1 and 5.3.
[relation] the variable weight is the class of the actual standard ray coefficient vector.
[status] construction [scope] takes values in the existing coefficient cokernel. -/
def weight (i : Fin R.count) : CoxRing.DegreeGroup R := coefficientClassMap R (Pi.single i 1)

/-- [source] CLS2011 [locator] S_alpha in sections 5.1 and 5.3.
[relation] the actual complex submodule of homogeneous polynomials of the specified class degree.
[status] construction [scope] uses weighted monomial degrees and includes the zero polynomial in every piece. -/
abbrev piece (a : CoxRing.DegreeGroup R) : Submodule ℂ (CoxRing.Ring R) :=
  MvPolynomial.weightedHomogeneousSubmodule ℂ (weight R) a

/-- [source] CLS2011; Mathlib401d [locator] class grading preceding Proposition 5.3.3; weightedGradedAlgebra.
[relation] the homogeneous pieces form an actual graded algebra and direct-sum decomposition of the Cox polynomial ring.
[status] proved construction [scope] the grading group may have torsion. -/
instance gradedAlgebra : GradedAlgebra (piece R) := MvPolynomial.weightedGradedAlgebra ℂ (weight R)

/-- [source] CLS2011 [locator] class degree of a monomial in section 5.1.
[relation] the weighted degree agrees with the explicit quotient class of its exponent vector.
[status] proved [scope] aligns the Mathlib grading with the previously defined Cox degree. -/
theorem monomial_weight (a : Fin R.count →₀ ℕ) :
    Finsupp.weight (weight R) a = CoxRing.monomialDegree R a := by
  classical
  rw [Finsupp.weight_eq_sum]
  simp_rw [weight, ← map_nsmul]
  rw [← map_sum]
  apply congrArg (coefficientClassMap R)
  funext i
  simp [Pi.single_apply, Finset.sum_apply]

/-- [source] CLS2011 [locator] homogeneous polynomials S_alpha in sections 5.1 and 5.3.
[relation] the actual graded submodule has exactly the existing support-wise degree predicate.
[status] proved [scope] no alternate grading is silently installed. -/
theorem mem_piece_iff (a : CoxRing.DegreeGroup R) (p : CoxRing.Ring R) :
    p ∈ piece R a ↔ CoxRing.IsHomogeneousOfDegree R a p := by
  change (∀ ⦃v⦄, p.coeff v ≠ 0 → Finsupp.weight (weight R) v = a) ↔ _
  simp only [CoxRing.IsHomogeneousOfDegree, MvPolynomial.mem_support_iff, monomial_weight]

/-- [source] CLS2011 [locator] notation S_alpha in Proposition 5.3.7.
[relation] the graded submodule and the old homogeneous-piece set have the same carrier.
[status] proved [scope] a set equality preserving the specified monomial grading. -/
theorem coe_piece (a : CoxRing.DegreeGroup R) :
    (piece R a : Set (CoxRing.Ring R)) = CoxRing.homogeneousPiece R a := by
  ext p
  exact mem_piece_iff R a p

/-- [source] CLS2011 [locator] degree of x-hat-sigma in section 5.3.
[relation] the degree is the sum of the classes of rays outside the cone.
[status] construction [scope] uses the same finite product as the existing complement monomial. -/
def complementDegree (σ : Cone n) : CoxRing.DegreeGroup R := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i => Toric.realize (R.vector i) ∉ σ), weight R i

/-- [source] CLS2011 [locator] homogeneous localization preceding Proposition 5.3.3.
[relation] the actual complement monomial is homogeneous of its prescribed class degree.
[status] proved [scope] includes the empty product and the zero degree. -/
theorem complement_homogeneous (σ : Cone n) :
    CoxRing.complementMonomial R σ ∈ piece R (complementDegree R σ) := by
  classical
  exact SetLike.prod_mem_graded (piece R) (weight R) MvPolynomial.X
    (fun i _ => MvPolynomial.isWeightedHomogeneous_X ℂ (weight R) i)

end Toric.FullBook.CoxGrading
