module

public import Toric.FullBook.CartierLineCharts

/-! # Actual character units on line-bundle overlaps -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric

namespace Toric.FullBook.CartierLineTransitions

open ExtendedLattice ConeMorphismStatements

variable {n : ℕ} (C : Cone n) (m v : Lattice n)

/-- [source] CLS2011 [locator] equality of local support functions on sigma intersect tau, Proposition 7.3.1.
[relation] the difference exponent vanishes on every point of the actual base cone.
[status] definition [scope] used on an overlap, not asserted for unrelated local exponents. -/
def Vanishes : Prop := ∀ x ∈ C, realPairing x (realize v) = 0

/-- [source] CLS2011 [locator] the overlap character chi^(m_tau-m_sigma) in Proposition 7.3.1.
[relation] extend a vanishing base exponent with zero fiber coordinate in the actual dual cone.
[status] construction [scope] nonnegativity follows from vanishing on the base, for any local support part m. -/
def exponent (hv : Vanishes C v) : dualSemigroup (CartierLineCones.cone C m) :=
  ⟨pack v 0, by
    intro x hx
    change 0 ≤ realPairing x (realize (pack v 0))
    rw [realize_pack, realPairing_split]
    simpa only [base_pack, height_pack, Int.cast_zero, mul_zero, add_zero, hv (base x) hx.1]
      using (le_refl (0 : ℝ))⟩

/-- [source] CLS2011 [locator] invertibility of the overlap character in Proposition 7.3.1.
[relation] the negative difference exponent also vanishes on the same overlap cone.
[status] proved [scope] provides the inverse character rather than assuming a unit. -/
theorem vanishes_neg (hv : Vanishes C v) : Vanishes C (-v) := by
  intro x hx
  simp only [map_neg, hv x hx, neg_zero]

/-- [source] CLS2011 [locator] g_(sigma,tau)=chi^(m_tau-m_sigma), Proposition 7.3.1.
[relation] an actual unit of the epigraph-chart coordinate ring, with inverse the negative character.
[status] construction [scope] no abstract invertibility witness or unspecified regular function is substituted. -/
def characterUnit (hv : Vanishes C v) :
    (AddMonoidAlgebra ℂ (dualSemigroup (CartierLineCones.cone C m)))ˣ where
  val := chi (exponent C m v hv)
  inv := chi (exponent C m (-v) (vanishes_neg C v hv))
  val_inv := by
    rw [← chi_add]
    have h : exponent C m v hv + exponent C m (-v) (vanishes_neg C v hv) = 0 := by
      apply Subtype.ext
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [exponent, pack]
    rw [h, chi_zero]
  inv_val := by
    rw [mul_comm]
    rw [← chi_add]
    have h : exponent C m v hv + exponent C m (-v) (vanishes_neg C v hv) = 0 := by
      apply Subtype.ext
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [exponent, pack]
    rw [h, chi_zero]

/-- [source] CLS2011 [locator] fiber coordinate comparison in Exercise 7.3.1.
[relation] shift the original fiber exponent by the inverse overlap character.
[status] construction [scope] its integral value is exactly (-m-v,1), established below. -/
def shiftedFiber (hv : Vanishes C v) : dualSemigroup (CartierLineCones.cone C m) :=
  CartierLineCones.fiberCharacter C m + exponent C m (-v) (vanishes_neg C v hv)

/-- [source] CLS2011 [locator] the two fiber coordinates in the proof of Proposition 7.3.1.
[relation] the shifted fiber really is the character with local exponent m+v.
[status] proved [scope] equality in the original integral product lattice. -/
theorem shiftedFiber_val (hv : Vanishes C v) :
    (shiftedFiber C m v hv).val = CartierLineCones.fiberExponent (m + v) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp [shiftedFiber, exponent, CartierLineCones.fiberCharacter,
      CartierLineCones.fiberExponent, pack, neg_add_rev, add_comm]

/-- [source] CLS2011 [locator] t_sigma=g_(sigma,tau)*t_tau, Proposition 7.3.1 and Exercise 7.3.1.
[relation] the two actual fiber monomials differ by the actual overlap unit.
[status] proved [scope] put v=m_tau-m_sigma to obtain the written character and orientation. -/
theorem fiber_transition (hv : Vanishes C v) :
    (characterUnit C m v hv : AddMonoidAlgebra ℂ (dualSemigroup (CartierLineCones.cone C m))) *
      chi (shiftedFiber C m v hv) = chi (CartierLineCones.fiberCharacter C m) := by
  change chi (exponent C m v hv) * chi (shiftedFiber C m v hv) = _
  rw [← chi_add]
  congr 1
  apply Subtype.ext
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp [shiftedFiber, exponent, CartierLineCones.fiberCharacter,
      CartierLineCones.fiberExponent, pack, add_assoc, add_comm, add_left_comm]

end Toric.FullBook.CartierLineTransitions
