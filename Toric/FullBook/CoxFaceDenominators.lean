module

public import Toric.FullBook.CoxGrading

/-! # Factoring complement monomials along cone inclusions -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric.FanoMirrorStatements
open scoped BigOperators

namespace Toric.FullBook.CoxFaceDenominators

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)

/-- [source] CLS2011 [locator] complement monomials in the proof of Lemma 5.3.2.
[relation] the finite set of ray indices outside a cone.
[status] construction [scope] membership uses the actual primitive lattice vector. -/
def outside (σ : Cone n) : Finset (Fin R.count) := by
  classical
  exact Finset.univ.filter (fun i => realize (R.vector i) ∉ σ)

/-- [source] CLS2011 [locator] denominator inclusion for a face in Lemma 5.3.2.
[relation] cone inclusion reverses inclusion of the outside-ray index sets.
[status] proved [scope] valid for any cone inclusion, not only a face. -/
theorem outside_antitone {τ σ : Cone n} (h : τ ≤ σ) : outside R σ ⊆ outside R τ := by
  classical
  intro i hi
  simp only [outside, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact fun hτ => hi (h hτ)

/-- [source] CLS2011 [locator] factoring x-hat-tau in Lemma 5.3.2.
[relation] the product of variables newly inverted on the smaller cone.
[status] construction [scope] an empty difference gives the unit polynomial. -/
def factor (τ σ : Cone n) : CoxRing.Ring R := by
  classical
  exact ∏ i ∈ outside R τ \ outside R σ, MvPolynomial.X i

/-- [source] CLS2011 [locator] degree of the additional denominator in Lemma 5.3.2.
[relation] the sum of the actual class degrees of the newly inverted variables.
[status] construction [scope] no ordered or torsion-free assumption on the class group. -/
def factorDegree (τ σ : Cone n) : CoxRing.DegreeGroup R := by
  classical
  exact ∑ i ∈ outside R τ \ outside R σ, CoxGrading.weight R i

/-- [source] CLS2011 [locator] complement denominator identity, Lemma 5.3.2.
[relation] x-hat-tau equals x-hat-sigma times the constructed factor.
[status] proved [scope] the factor uses precisely the set difference of outside indices. -/
theorem complement_mul_factor {τ σ : Cone n} (h : τ ≤ σ) :
    CoxRing.complementMonomial R σ * factor R τ σ = CoxRing.complementMonomial R τ := by
  classical
  simpa only [factor, outside, CoxRing.complementMonomial, mul_comm] using
    (Finset.prod_sdiff (f := fun i : Fin R.count => (MvPolynomial.X i : CoxRing.Ring R))
      (outside_antitone R h))

/-- [source] CLS2011 [locator] degree identity for complement denominators, Lemma 5.3.2.
[relation] the class degree of x-hat-tau is the sum of the old denominator degree and the factor degree.
[status] proved [scope] this is an equality in the actual coefficient cokernel. -/
theorem complement_degree_add {τ σ : Cone n} (h : τ ≤ σ) :
    CoxGrading.complementDegree R σ + factorDegree R τ σ = CoxGrading.complementDegree R τ := by
  classical
  simpa only [factorDegree, outside, CoxGrading.complementDegree, add_comm] using
    (Finset.sum_sdiff (f := CoxGrading.weight R) (outside_antitone R h))

/-- [source] CLS2011 [locator] homogeneous localization under faces, Proposition 5.3.3.
[relation] the actual additional denominator is homogeneous of the constructed class degree.
[status] proved [scope] the same finite product defines both polynomial and degree. -/
theorem factor_homogeneous (τ σ : Cone n) : factor R τ σ ∈ CoxGrading.piece R (factorDegree R τ σ) := by
  classical
  exact SetLike.prod_mem_graded (CoxGrading.piece R) (CoxGrading.weight R) MvPolynomial.X
    (fun i _ => MvPolynomial.isWeightedHomogeneous_X ℂ (CoxGrading.weight R) i)

end Toric.FullBook.CoxFaceDenominators
