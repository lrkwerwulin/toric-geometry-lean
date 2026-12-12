module

public import Toric.FullBook.QuinticGroupAction

/-! # The actual mirror hyperplane section and its diagonal normalization -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric Toric.CLS.Chapter02
open Toric.FullBook.QuinticHomogenization Toric.FullBook.QuinticGroupAction

namespace Toric.FullBook.QuinticMirrorFamily

/-- [source] CLS2011 [locator] the hypersurface following Example 5.4.10.
[relation] the actual linear equation in the six coordinates indexed by u_0,...,u_4,0.
[status] construction [scope] its pullback is the quintic polynomial in five Cox coordinates. -/
def linearEquation (c : Fin 5 → ℂ) (t : ℂ) : MvPolynomial (Fin 6) ℂ :=
  (∑ i : Fin 5, MvPolynomial.C (c i) * MvPolynomial.X (i.castAdd 1)) +
    MvPolynomial.C t * MvPolynomial.X (Fin.natAdd 5 (0 : Fin 1))

/-- [source] CLS2011 [locator] Y inside X_(P^circ) after Example 5.4.10.
[relation] the actual hyperplane zero locus intersected with the specified projective monomial closure.
[status] construction [scope] this is a classical projective set; no scheme-structure comparison is implicit. -/
def hypersurface (c : Fin 5 → ℂ) (t : ℂ) : Set (ProjectivePoint 6) :=
  ProjectiveToric.projectiveMonomialClosure configuration ∩
    projectiveZeroLocus (Ideal.span {linearEquation c t})

/-- [source] CLS2011 [locator] equation c_0*y_0^5+...+c_4*y_4^5+c_5*y_0...y_4=0.
[relation] the actual projective quintic zero locus before the finite quotient.
[status] construction [scope] zero loci use the existing all-representatives definition. -/
def upstairs (c : Fin 5 → ℂ) (t : ℂ) : Set (ProjectivePoint 5) :=
  projectiveZeroLocus (Ideal.span {familyPolynomial c t})

/-- [source] CLS2011 [locator] the displayed hypersurface polynomial following Example 5.4.10.
[relation] pullback of the actual six-coordinate linear equation is the actual quintic family polynomial.
[status] proved [scope] this is equality of polynomials under the specified substitution. -/
theorem pullback_linearEquation (c : Fin 5 → ℂ) (t : ℂ) :
    SimplexQuotient.powerProductPullback 4 (linearEquation c t) = familyPolynomial c t := by
  have hl : SimplexQuotient.powerProductForms 4 (Fin.natAdd 5 (0 : Fin 1)) =
      ∏ i : Fin 5, (MvPolynomial.X i : Ring) := by
    exact Fin.addCases_right _
  have hv (i : Fin 5) : SimplexQuotient.powerProductForms 4 (i.castAdd 1) =
      (MvPolynomial.X i : Ring) ^ 5 := by
    exact Fin.addCases_left _
  simp only [SimplexQuotient.powerProductPullback, linearEquation, map_add, map_sum,
    map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, hl, hv, familyPolynomial]
  rfl

/-- [source] CLS2011 [locator] Y is defined by the displayed P^circ monomials.
[relation] the actual inverse image of Y under the specified quotient map is its actual quintic zero locus.
[status] statement; unproved [scope] includes the quotient-image membership and all representative issues. -/
def inverseImageStatement : Prop :=
  ∀ c t, quotientMap ⁻¹' hypersurface c t = upstairs c t

/-- [source] CLS2011 [locator] torus rescaling of coefficients after Example 5.4.10.
[relation] the actual substitution y_i maps to z_i*y_i.
[status] construction [scope] all z_i are units, so negative and inverse rescalings are meaningful. -/
def rescale (z : Torus ℂ 5) : Ring →ₐ[ℂ] Ring :=
  MvPolynomial.aeval fun i => MvPolynomial.C (z i : ℂ) * MvPolynomial.X i

/-- [source] CLS2011 [locator] torus action in the mirror-family normalization.
[relation] the actual inverse-coordinate substitution makes rescale an algebra automorphism.
[status] proved construction [scope] neither the polynomial nor the rescaling map is arbitrary. -/
def rescaleEquiv (z : Torus ℂ 5) : Ring ≃ₐ[ℂ] Ring :=
  AlgEquiv.ofAlgHom (rescale z) (rescale z⁻¹)
    (by ext i; simp [rescale])
    (by ext i; simp [rescale])

/-- [source] CLS2011 [locator] induced torus action on the six P^circ coordinates.
[relation] powers scale by z_i^5 and the origin monomial scales by their product.
[status] construction [scope] the last coordinate is the product, in the same order as configuration. -/
def targetWeights (z : Torus ℂ 5) : Torus ℂ 6 :=
  fun j => Fin.addCases (motive := fun _ => ℂˣ)
    (fun i : Fin 5 => z i ^ 5) (fun _ : Fin 1 => ∏ i, z i) j

/-- [source] CLS2011 [locator] coefficient normalization following Example 5.4.10.
[relation] for nonzero pure-term coefficients, a specified diagonal rescaling gives the normalized polynomial and the same projective hypersurface under the induced torus action.
[status] statement; unproved [scope] nonzero coefficients are sufficient for this normalization; no necessity for irreducibility is asserted. -/
def normalFormStatement : Prop :=
  ∀ (c : Fin 5 → ℂ) (t : ℂ), (∀ i, c i ≠ 0) →
    ∃ (z : Torus ℂ 5) (a : ℂ),
      (∀ i, c i * (z i : ℂ) ^ 5 = 1) ∧
      a = t * ∏ i, (z i : ℂ) ∧
      rescaleEquiv z (familyPolynomial c t) = mirrorPolynomial a ∧
      ProjectiveToric.diagonalProjectiveAction (targetWeights z) ''
        hypersurface (fun _ => 1) a = hypersurface c t

/-- [source] CLS2011 [locator] the irreducibility sentence following Example 5.4.10.
[relation] preserves the literal claim that irreducibility of the stated hypersurface forces every pure coefficient to be nonzero.
[status] source statement; unverified and not an accepted theorem target [scope] this necessity is separate from the valid normalization implication and requires a source/counterexample review. -/
def literalIrreducibilityNecessity : Prop :=
  ∀ (c : Fin 5 → ℂ) (t : ℂ),
    linearEquation c t ≠ 0 →
    IsIrreducibleProjectiveVariety (hypersurface c t) → ∀ i, c i ≠ 0

end Toric.FullBook.QuinticMirrorFamily
