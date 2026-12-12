module

public import Toric.FullBook.CoxHomogenization
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # Multiplication in the homogenization diagram -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric.FanoMirrorStatements Toric.PolytopeSupportStatements Toric.ToricClassStatements
open scoped Pointwise TensorProduct

namespace Toric.FullBook.CoxHomogenizationProducts

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)
variable (a b : DivisorCoefficients R)

/-- [source] CLS2011 [locator] multiplication preceding equation (5.4.3).
[relation] the sum of allowed character exponents satisfies the inequalities for D+E.
[status] proved construction [scope] the actual lattice vectors and coefficient functions are added. -/
def addExponent (m : sectionExponents R a) (p : sectionExponents R b) : sectionExponents R (a + b) :=
  ⟨m.val + p.val, by
    intro i
    have hm := m.property i
    have hp := p.property i
    change -(a i + b i) ≤ pairing (m.val + p.val) (R.vector i)
    simp only [pairing, Pi.add_apply, add_mul, Finset.sum_add_distrib] at *
    omega⟩

/-- [source] CLS2011 [locator] homogenization of products in equation (5.4.3).
[relation] the actual natural exponent vectors of homogenized characters add.
[status] proved [scope] no truncation error occurs because every exponent is already nonnegative. -/
theorem exponent_add (m : sectionExponents R a) (p : sectionExponents R b) :
    CoxHomogenization.exponent R (a + b) (addExponent R a b m p) =
      CoxHomogenization.exponent R a m + CoxHomogenization.exponent R b p := by
  ext i
  apply Int.ofNat_injective
  change (CoxHomogenization.exponent R (a + b) (addExponent R a b m p) i : ℤ) =
    ((CoxHomogenization.exponent R a m i + CoxHomogenization.exponent R b p i : ℕ) : ℤ)
  rw [Nat.cast_add, CoxHomogenization.exponent_cast, CoxHomogenization.exponent_cast,
    CoxHomogenization.exponent_cast]
  change pairing (m.val + p.val) (R.vector i) + (a i + b i) =
    (pairing m.val (R.vector i) + a i) + (pairing p.val (R.vector i) + b i)
  simp only [pairing, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  omega

/-- [source] CLS2011 [locator] equation (5.4.2) and Exercise 5.4.1.
[relation] translating the character exponent while adding the principal coefficient vector preserves the homogenized exponent.
[status] proved [scope] the translation is the existing canonical principalExponentEquiv. -/
theorem principal_exponent (m : Lattice n) (p : sectionExponents R a) :
    CoxHomogenization.exponent R (a + principalCoefficients R m)
      (DivisorialModuleStatements.principalExponentEquiv R a m p) = CoxHomogenization.exponent R a p := by
  ext i
  apply Int.ofNat_injective
  change (CoxHomogenization.exponent R (a + principalCoefficients R m)
      (DivisorialModuleStatements.principalExponentEquiv R a m p) i : ℤ) =
    (CoxHomogenization.exponent R a p i : ℤ)
  rw [CoxHomogenization.exponent_cast, CoxHomogenization.exponent_cast]
  change pairing (p.val - m) (R.vector i) + (a i + pairing m (R.vector i)) =
    pairing p.val (R.vector i) + a i
  simp only [pairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  omega

/-- [source] CLS2011 [locator] equation (5.4.2) and Exercise 5.4.1.
[relation] homogenization commutes with the actual principal-section equivalence on the full Laurent modules.
[status] statement; unproved [scope] the two outputs are compared inside the same Cox ring, avoiding an arbitrary identification of homogeneous pieces. -/
def principalCompatibilityStatement : Prop :=
  ∀ (m : Lattice n) (s : DivisorialModuleStatements.sectionModule (k := ℂ) R a),
    (CoxHomogenization.homogenize R (a + principalCoefficients R m)
      (DivisorialModuleStatements.principalSectionEquiv R a m s) : CoxRing.Ring R) =
        (CoxHomogenization.homogenize R a s : CoxRing.Ring R)

/-- [source] CLS2011 [locator] multiplication in equation (5.4.3).
[relation] character monomial homogenization preserves the actual products.
[status] proved [scope] equality is in the same Cox polynomial ring. -/
theorem monomial_mul (m : sectionExponents R a) (p : sectionExponents R b) :
    (CoxHomogenization.monomial R a m : CoxRing.Ring R) * CoxHomogenization.monomial R b p =
      CoxHomogenization.monomial R (a + b) (addExponent R a b m p) := by
  change MvPolynomial.monomial _ 1 * MvPolynomial.monomial _ 1 = MvPolynomial.monomial _ 1
  rw [MvPolynomial.monomial_mul_monomial, one_mul, exponent_add]

/-- [source] CLS2011 [locator] upper multiplication map in equation (5.4.3), Laurent-module model.
[relation] multiplication of the actual supported Laurent polynomials lands in the D+E section module.
[status] proved construction [scope] closure is checked on the actual support of the product. -/
def sectionProduct (s : DivisorialModuleStatements.sectionModule (k := ℂ) R a)
    (t : DivisorialModuleStatements.sectionModule (k := ℂ) R b) :
    DivisorialModuleStatements.sectionModule (k := ℂ) R (a + b) :=
  ⟨s.val * t.val, by
    classical
    change ↑(s.val * t.val).coeff.support ⊆ sectionExponents R (a + b)
    intro z hz
    have hsum := AddMonoidAlgebra.support_coeff_mul_subset s.val t.val hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hsum
    exact (addExponent R a b ⟨x, s.property hx⟩ ⟨y, t.property hy⟩).property⟩

/-- [source] CLS2011 [locator] upper multiplication map in equation (5.4.3).
[relation] the actual Laurent-section product is bilinear over C.
[status] proved construction [scope] neither factor is replaced by an arbitrary vector space. -/
def sectionBilinear : DivisorialModuleStatements.sectionModule (k := ℂ) R a →ₗ[ℂ]
    DivisorialModuleStatements.sectionModule (k := ℂ) R b →ₗ[ℂ]
      DivisorialModuleStatements.sectionModule (k := ℂ) R (a + b) where
  toFun s := {
    toFun := sectionProduct R a b s
    map_add' t u := Subtype.ext (mul_add s.val t.val u.val)
    map_smul' c t := Subtype.ext (mul_smul_comm c s.val t.val) }
  map_add' s t := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    exact add_mul s.val t.val u.val
  map_smul' c s := by
    apply LinearMap.ext
    intro t
    apply Subtype.ext
    exact smul_mul_assoc c s.val t.val

/-- [source] CLS2011 [locator] upper tensor-product arrow in equation (5.4.3).
[relation] the actual linear map induced by multiplication of Laurent sections.
[status] construction [scope] its source is the actual tensor product over C. -/
def sectionTensorProduct :
    (DivisorialModuleStatements.sectionModule (k := ℂ) R a ⊗[ℂ]
      DivisorialModuleStatements.sectionModule (k := ℂ) R b) →ₗ[ℂ]
        DivisorialModuleStatements.sectionModule (k := ℂ) R (a + b) :=
  TensorProduct.lift (sectionBilinear R a b)

/-- [source] CLS2011 [locator] lower multiplication map in equation (5.4.3).
[relation] multiplication of the actual homogeneous Cox components is bilinear.
[status] proved construction [scope] the target degree uses the actual class of a+b. -/
def coxBilinear : CoxGrading.piece R (coefficientClassMap R a) →ₗ[ℂ]
    CoxGrading.piece R (coefficientClassMap R b) →ₗ[ℂ] CoxGrading.piece R (coefficientClassMap R (a + b)) where
  toFun s := {
    toFun := fun t => ⟨s.val * t.val, by
      simpa only [map_add] using SetLike.mul_mem_graded s.property t.property⟩
    map_add' t u := Subtype.ext (mul_add s.val t.val u.val)
    map_smul' c t := Subtype.ext (mul_smul_comm c s.val t.val) }
  map_add' s t := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    exact add_mul s.val t.val u.val
  map_smul' c s := by
    apply LinearMap.ext
    intro t
    apply Subtype.ext
    exact smul_mul_assoc c s.val t.val

/-- [source] CLS2011 [locator] lower tensor-product arrow in equation (5.4.3).
[relation] the actual multiplication map on the homogeneous Cox components.
[status] construction [scope] every pure tensor is sent to the product of its two polynomials. -/
def coxTensorProduct :
    (CoxGrading.piece R (coefficientClassMap R a) ⊗[ℂ] CoxGrading.piece R (coefficientClassMap R b)) →ₗ[ℂ]
      CoxGrading.piece R (coefficientClassMap R (a + b)) := TensorProduct.lift (coxBilinear R a b)

/-- [source] CLS2011 [locator] commutative diagram (5.4.3), algebraic section model.
[relation] the actual homogenization maps commute with the two actual tensor-product multiplication maps.
[status] statement; unproved [scope] equality is of linear maps on the full tensor product, not just dimensions or existence of some map. -/
def compatibilityStatement : Prop :=
  (CoxHomogenization.homogenize R (a + b)).comp (sectionTensorProduct R a b) =
    (coxTensorProduct R a b).comp
      (TensorProduct.map (CoxHomogenization.homogenize R a) (CoxHomogenization.homogenize R b))

end Toric.FullBook.CoxHomogenizationProducts
