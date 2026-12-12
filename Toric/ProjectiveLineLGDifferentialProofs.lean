module
public import Toric.ProjectiveLineLGDifferentialStatements

/-!
# Verified relative differentials and the unramified locus of W=z+q/z

For every commutative ring k and every q in k, the actual logarithmic span
map a |-> a*dlog(z) is proved surjective with kernel precisely the actual
Jacobian ideal (z-q/z)=(z^2-q). It induces a specified linear equivalence
from the quotient algebra, regarded as a Laurent module, to the actual
relative Kaehler differential module for k[t] acting by W. The inverse is
proved equal to the map induced by the actual Euler derivation after passage
to the Jacobian quotient. No presentation, freeness, or inverse conclusion
is supplied as a proof parameter.

The proof constructs a genuine k[t]-derivation into that quotient: its
linearity is verified because the quotient Euler derivation kills every
polynomial in W. The potential Algebra and its Algebra.toModule are explicit
where the independent Laurent polynomial module action could otherwise enter.

The support of the relative module is proved to be V(z^2-q). The actual
prime-local formally-unramified locus is therefore D(z-q/z), which is the
same open because z is a unit. Both remaining targets of the preceding LG
differential module are discharged. The characteristic-two square target
was already proved in that module. No reducedness or two-point conclusion
is imposed on an arbitrary coefficient ring.

These are algebraic differential and locus results on the whole Laurent
scheme. They do not identify analytic critical points with scheme points,
construct vanishing cycles, or establish a perverse/weight comparison.
The closed subscheme was already constructed from the Jacobian ideal;
this module proves the corresponding module-support and unramified-open
identifications, without introducing an additional abstract critical object.
-/

open CategoryTheory AlgebraicGeometry
open scoped Polynomial LaurentPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
@[expose] public noncomputable section
namespace Toric.ProjectiveLineLGDifferentialProofs
open Toric.ProjectiveLineLGAlgebraStatements Toric.ProjectiveLineLGPresentationStatements
open Toric.ProjectiveLineLGDifferentialStatements
universe u
variable (k : Type u) [CommRing k] (q : k)
local notation "L" => LaurentCoordinateAlgebra k
local notation "B" => Polynomial k
local notation "d" => KaehlerDifferential.D B L

/-- The actual potential-relative derivation kills every coefficient from k.

[source] Mathlib401d
[locator] Mathlib/RingTheory/Derivation/Basic.lean, Derivation.map_algebraMap, leibniz, leibniz_of_mul_eq_one, map_aeval and Derivation structure fields.
[relation] existing proved derivation rules and actual constructor
[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Defs.lean, RingHom.toAlgebra and Algebra.toModule.
[relation] explicit potential and quotient algebra/module structures
[status] proved
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere.
-/
theorem relativeD_constant (a : k) :
    letI := potentialAlgebra k q
    letI : Module B L := (potentialAlgebra k q).toModule
    d (LaurentPolynomial.C a) = 0 := by
  let : Algebra B L := potentialAlgebra k q
  let : Module B L := (potentialAlgebra k q).toModule
  have h := (d).map_algebraMap (Polynomial.C a)
  change d (potentialHom k q (Polynomial.C a)) = 0 at h
  simpa only [potentialHom_C] using h

/-- The actual potential-relative derivation kills W, the image of t.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15.
[relation] proved algebraic rank-one consequence; arbitrary coefficient rings are an explicit generalization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Derivation/Basic.lean, Derivation.map_algebraMap, leibniz, leibniz_of_mul_eq_one, map_aeval and Derivation structure fields.
[relation] existing proved derivation rules and actual constructor
[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Defs.lean, RingHom.toAlgebra and Algebra.toModule.
[relation] explicit potential and quotient algebra/module structures
[status] proved
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere.
-/
theorem relativeD_potential :
    letI := potentialAlgebra k q
    letI : Module B L := (potentialAlgebra k q).toModule
    d (potential k q) = 0 := by
  let : Algebra B L := potentialAlgebra k q
  let : Module B L := (potentialAlgebra k q).toModule
  have h := (d).map_algebraMap Polynomial.X
  change d (potentialHom k q Polynomial.X) = 0 at h
  simpa only [potentialHom_X] using h

/-- The inverse-coordinate derivative follows from the actual unit relation.

[source] Mathlib401d
[locator] Mathlib/RingTheory/Derivation/Basic.lean, Derivation.map_algebraMap, leibniz, leibniz_of_mul_eq_one, map_aeval and Derivation structure fields.
[relation] existing proved derivation rules and actual constructor
[status] proved
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere.
-/
theorem relativeD_inverse :
    letI := potentialAlgebra k q
    letI : Module B L := (potentialAlgebra k q).toModule
    d (inverseCoordinate k) = -(inverseCoordinate k ^ 2) • d (coordinate k) := by
  let : Algebra B L := potentialAlgebra k q
  let : Module B L := (potentialAlgebra k q).toModule
  exact (d).leibniz_of_mul_eq_one (by rw [mul_comm]; exact coordinate_mul_inverse k)

/-- The specified logarithmic span map sends z to dz.

[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D, span_range_derivation, Derivation.liftKaehlerDifferential and liftKaehlerDifferential_comp_D.
[relation] actual universal relative derivation and universal linear map
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial.induction_on, T_add and T_sub.
[relation] actual Laurent induction proving the prescribed logarithmic generator spans
[status] proved
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere.
-/
theorem relativeDlog_coordinate :
    letI := potentialAlgebra k q
    letI : Module B L := (potentialAlgebra k q).toModule
    relativeDlogSpan k q (coordinate k) = d (coordinate k) := by
  let : Algebra B L := potentialAlgebra k q
  let : Module B L := (potentialAlgebra k q).toModule
  change coordinate k • (inverseCoordinate k • d (coordinate k)) = _
  rw [smul_smul,coordinate_mul_inverse,one_smul]

/-- The actual relative logarithmic differential generates the relative Kaehler module.

[source] Stacks00RX
[locator] Lemma 10.131.14, polynomial differential basis.
[relation] Laurent rank-one specialization; the implemented proof uses explicit Laurent induction
[source] Stacks00RT
[locator] Lemma 10.131.8(2), localization in the target algebra.
[relation] Laurent and prime-local differential interpretation
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D, span_range_derivation, Derivation.liftKaehlerDifferential and liftKaehlerDifferential_comp_D.
[relation] actual universal relative derivation and universal linear map
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial.induction_on, T_add and T_sub.
[relation] actual Laurent induction proving the prescribed logarithmic generator spans
[status] proved
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere.
-/
theorem relativeDlogSpan_surjective :
    letI := potentialAlgebra k q
    Function.Surjective (relativeDlogSpan k q) := by
  let : Algebra B L := potentialAlgebra k q
  let : Module B L := (potentialAlgebra k q).toModule
  rw [← LinearMap.range_eq_top]
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation B L, Submodule.span_le]
  rintro _ ⟨f,rfl⟩
  have hz : d (coordinate k) ∈ LinearMap.range (relativeDlogSpan k q) :=
    ⟨coordinate k, relativeDlog_coordinate k q⟩
  have hi : d (inverseCoordinate k) ∈ LinearMap.range (relativeDlogSpan k q) := by
    rw [relativeD_inverse]
    exact Submodule.smul_mem _ _ hz
  induction f using LaurentPolynomial.induction_on with
  | h_C a =>
    rw [relativeD_constant]
    exact Submodule.zero_mem _
  | h_add hf hg =>
    rw [map_add]
    exact Submodule.add_mem _ hf hg
  | h_C_mul_T n a ih =>
    rw [LaurentPolynomial.T_add, ← mul_assoc, Derivation.leibniz]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hz) (Submodule.smul_mem _ _ ih)
  | h_C_mul_T_Z n a ih =>
    rw [LaurentPolynomial.T_sub, ← mul_assoc, Derivation.leibniz]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hi) (Submodule.smul_mem _ _ ih)

/-- The logarithmic derivative of W annihilates the relative logarithmic differential.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15.
[relation] proved algebraic rank-one consequence; arbitrary coefficient rings are an explicit generalization
[source] Stacks00RS
[locator] Lemma 10.131.7, relative differential transitivity sequence and proof.
[relation] derived explicit presentation verified here through derivation and quotient universal properties
[source] Mathlib401d
[locator] Mathlib/RingTheory/Derivation/Basic.lean, Derivation.map_algebraMap, leibniz, leibniz_of_mul_eq_one, map_aeval and Derivation structure fields.
[relation] existing proved derivation rules and actual constructor
[status] proved
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere.
-/
theorem relativeDlogSpan_relation :
    letI := potentialAlgebra k q
    relativeDlogSpan k q (logarithmicDerivative k q) = 0 := by
  let : Algebra B L := potentialAlgebra k q
  let : Module B L := (potentialAlgebra k q).toModule
  have hw := relativeD_potential k q
  rw [potential,map_add,Derivation.leibniz,relativeD_constant,smul_zero,add_zero,
    relativeD_inverse] at hw
  change logarithmicDerivative k q • (inverseCoordinate k • d (coordinate k)) = _
  rw [smul_smul]
  have hc : logarithmicDerivative k q * inverseCoordinate k =
      1 - LaurentPolynomial.C q * inverseCoordinate k ^ 2 := by
    rw [logarithmicDerivative_formula, sub_mul, coordinate_mul_inverse]
    ring
  rw [hc,sub_smul,one_smul,mul_smul]
  simpa only [neg_smul,smul_neg,sub_eq_add_neg] using hw

/-- The actual Jacobian ideal is contained in the kernel of the specified span map.

[source] Stacks00RS
[locator] Lemma 10.131.7, relative differential transitivity sequence and proof.
[relation] derived explicit presentation verified here through derivation and quotient universal properties
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Quotient/Basic.lean, Submodule.liftQ; Mathlib/RingTheory/Ideal/Quotient/Defs.lean, Ideal.Quotient.mk_surjective and eq_zero_iff_mem.
[relation] actual quotient comparison and its representative formula
[status] proved
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere.
-/
theorem jacobianIdeal_le_ker :
    letI := potentialAlgebra k q
    jacobianIdeal k q ≤ LinearMap.ker (relativeDlogSpan k q) := by
  let : Algebra B L := potentialAlgebra k q
  rw [jacobianIdeal, Ideal.span, Submodule.span_singleton_le_iff_mem]
  exact relativeDlogSpan_relation k q

/-- The actual linear comparison from the Jacobian quotient to relative differentials.

[source] Stacks00RS
[locator] Lemma 10.131.7, relative differential transitivity sequence and proof.
[relation] derived explicit presentation verified here through derivation and quotient universal properties
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Quotient/Basic.lean, Submodule.liftQ; Mathlib/RingTheory/Ideal/Quotient/Defs.lean, Ideal.Quotient.mk_surjective and eq_zero_iff_mem.
[relation] actual quotient comparison and its representative formula
[status] definition
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere.
-/
def relativeJacobianComparison :
    letI := potentialAlgebra k q
    JacobianAlgebra k q →ₗ[L] RelativeDifferentials k q := by
  letI := potentialAlgebra k q
  exact (jacobianIdeal k q).liftQ (relativeDlogSpan k q) (jacobianIdeal_le_ker k q)

/-- The quotient comparison uses precisely the specified logarithmic span map on representatives.

[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Quotient/Basic.lean, Submodule.liftQ; Mathlib/RingTheory/Ideal/Quotient/Defs.lean, Ideal.Quotient.mk_surjective and eq_zero_iff_mem.
[relation] actual quotient comparison and its representative formula
[status] proved
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere.
-/
theorem relativeJacobianComparison_mk (a : L) :
    letI := potentialAlgebra k q
    relativeJacobianComparison k q (jacobianQuotientMap k q a) = relativeDlogSpan k q a := rfl

/-- The actual quotient comparison is surjective.

[source] Stacks00RX
[locator] Lemma 10.131.14, polynomial differential basis.
[relation] Laurent rank-one specialization; the implemented proof uses explicit Laurent induction
[source] Stacks00RT
[locator] Lemma 10.131.8(2), localization in the target algebra.
[relation] Laurent and prime-local differential interpretation
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Quotient/Basic.lean, Submodule.liftQ; Mathlib/RingTheory/Ideal/Quotient/Defs.lean, Ideal.Quotient.mk_surjective and eq_zero_iff_mem.
[relation] actual quotient comparison and its representative formula
[status] proved
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere.
-/
theorem relativeJacobianComparison_surjective :
    letI := potentialAlgebra k q
    Function.Surjective (relativeJacobianComparison k q) := by
  let : Algebra B L := potentialAlgebra k q
  intro x
  obtain ⟨a,ha⟩ := relativeDlogSpan_surjective k q x
  exact ⟨jacobianQuotientMap k q a, ha⟩

/-- The actual potential k[t]-algebra structure on the Jacobian quotient.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15.
[relation] proved algebraic rank-one consequence; arbitrary coefficient rings are an explicit generalization
[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Defs.lean, RingHom.toAlgebra and Algebra.toModule.
[relation] explicit potential and quotient algebra/module structures
[status] definition
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere.
-/
@[instance_reducible] def jacobianPotentialAlgebra : Algebra B (JacobianAlgebra k q) :=
  ((jacobianQuotientMap k q).comp (potentialHom k q)).toAlgebra

/-- The Euler derivation after quotient annihilates every polynomial in W.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15.
[relation] proved algebraic rank-one consequence; arbitrary coefficient rings are an explicit generalization
[source] CLS2011
[locator] Exercise 8.1.1(a), p.364, Euler action on a character.
[relation] rank-one Euler derivation specialized and passed to the actual quotient
[source] Mathlib401d
[locator] Mathlib/RingTheory/Derivation/Basic.lean, Derivation.map_algebraMap, leibniz, leibniz_of_mul_eq_one, map_aeval and Derivation structure fields.
[relation] existing proved derivation rules and actual constructor
[status] proved
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere.
-/
theorem quotientEuler_base (p : B) :
    jacobianQuotientMap k q (eulerDerivation k (potentialHom k q p)) = 0 := by
  change jacobianQuotientMap k q
    (eulerDerivation k (Polynomial.aeval (potential k q) p)) = 0
  rw [Derivation.map_aeval]
  change jacobianQuotientMap k q
    (Polynomial.aeval (potential k q) p.derivative * logarithmicDerivative k q) = 0
  rw [map_mul, quotient_logarithmicDerivative, mul_zero]

/-- The actual k[t]-derivation from the Laurent ring to its Jacobian quotient.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15.
[relation] proved algebraic rank-one consequence; arbitrary coefficient rings are an explicit generalization
[source] CLS2011
[locator] Exercise 8.1.1(a), p.364, Euler action on a character.
[relation] rank-one Euler derivation specialized and passed to the actual quotient
[source] Mathlib401d
[locator] Mathlib/RingTheory/Derivation/Basic.lean, Derivation.map_algebraMap, leibniz, leibniz_of_mul_eq_one, map_aeval and Derivation structure fields.
[relation] existing proved derivation rules and actual constructor
[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Defs.lean, RingHom.toAlgebra and Algebra.toModule.
[relation] explicit potential and quotient algebra/module structures
[status] definition
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere.
-/
def quotientEulerDerivation :
    letI := potentialAlgebra k q
    letI : Module B L := (potentialAlgebra k q).toModule
    letI := jacobianPotentialAlgebra k q
    Derivation B L (JacobianAlgebra k q) := by
  letI := potentialAlgebra k q
  letI : Module B L := (potentialAlgebra k q).toModule
  letI := jacobianPotentialAlgebra k q
  exact {
    toFun := fun a => jacobianQuotientMap k q (eulerDerivation k a)
    map_add' := fun a b => by rw [map_add,map_add]
    map_smul' := fun p a => by
      change jacobianQuotientMap k q (eulerDerivation k (potentialHom k q p * a)) =
        jacobianQuotientMap k q (potentialHom k q p) *
          jacobianQuotientMap k q (eulerDerivation k a)
      rw [Derivation.leibniz]
      change jacobianQuotientMap k q
        (potentialHom k q p * eulerDerivation k a + a * eulerDerivation k (potentialHom k q p)) = _
      rw [map_add,map_mul,map_mul,quotientEuler_base,mul_zero,add_zero]
    map_one_eq_zero' := by
      change jacobianQuotientMap k q (eulerDerivation k 1) = 0
      rw [Derivation.map_one_eq_zero,map_zero]
    leibniz' := fun a b => by
      change jacobianQuotientMap k q (eulerDerivation k (a * b)) =
        jacobianQuotientMap k q a * jacobianQuotientMap k q (eulerDerivation k b) +
        jacobianQuotientMap k q b * jacobianQuotientMap k q (eulerDerivation k a)
      rw [Derivation.leibniz]
      change jacobianQuotientMap k q
        (a * eulerDerivation k b + b * eulerDerivation k a) = _
      rw [map_add,map_mul,map_mul] }

/-- The actual reverse linear comparison induced by the quotient Euler derivation.

[source] Stacks00RS
[locator] Lemma 10.131.7, relative differential transitivity sequence and proof.
[relation] derived explicit presentation verified here through derivation and quotient universal properties
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D, span_range_derivation, Derivation.liftKaehlerDifferential and liftKaehlerDifferential_comp_D.
[relation] actual universal relative derivation and universal linear map
[status] definition
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere.
-/
def relativeEulerComparison :
    letI := potentialAlgebra k q
    RelativeDifferentials k q →ₗ[L] JacobianAlgebra k q := by
  letI := potentialAlgebra k q
  letI : Module B L := (potentialAlgebra k q).toModule
  letI := jacobianPotentialAlgebra k q
  exact (quotientEulerDerivation k q).liftKaehlerDifferential

/-- The reverse comparison has the prescribed Euler formula on each universal differential.

[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D, span_range_derivation, Derivation.liftKaehlerDifferential and liftKaehlerDifferential_comp_D.
[relation] actual universal relative derivation and universal linear map
[status] proved
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere.
-/
theorem relativeEulerComparison_D (a : L) :
    letI := potentialAlgebra k q
    relativeEulerComparison k q (d a) =
      jacobianQuotientMap k q (eulerDerivation k a) := by
  let : Algebra B L := potentialAlgebra k q
  let : Module B L := (potentialAlgebra k q).toModule
  let : Algebra B (JacobianAlgebra k q) := jacobianPotentialAlgebra k q
  exact Derivation.liftKaehlerDifferential_comp_D (quotientEulerDerivation k q) a

/-- The reverse comparison sends the actual relative dlog(z) to one.

[source] CLS2011
[locator] Exercise 8.1.1(a), p.364, Euler action on a character.
[relation] rank-one Euler derivation specialized and passed to the actual quotient
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D, span_range_derivation, Derivation.liftKaehlerDifferential and liftKaehlerDifferential_comp_D.
[relation] actual universal relative derivation and universal linear map
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Quotient/Basic.lean, Submodule.liftQ; Mathlib/RingTheory/Ideal/Quotient/Defs.lean, Ideal.Quotient.mk_surjective and eq_zero_iff_mem.
[relation] actual quotient comparison and its representative formula
[status] proved
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere.
-/
theorem relativeEulerComparison_dlog :
    letI := potentialAlgebra k q
    relativeEulerComparison k q (relativeDlog k q) = 1 := by
  let : Algebra B L := potentialAlgebra k q
  change relativeEulerComparison k q (inverseCoordinate k • d (coordinate k)) = 1
  rw [LinearMap.map_smul,relativeEulerComparison_D]
  have he : eulerDerivation k (coordinate k) = coordinate k := by
    simpa only [coordinate, Int.cast_one, one_smul] using eulerDerivation_T k 1
  rw [he]
  change jacobianQuotientMap k q (inverseCoordinate k) *
    jacobianQuotientMap k q (coordinate k) = 1
  rw [← map_mul,mul_comm,coordinate_mul_inverse,map_one]

/-- Composing the span map with the reverse comparison gives the actual quotient homomorphism.

[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D, span_range_derivation, Derivation.liftKaehlerDifferential and liftKaehlerDifferential_comp_D.
[relation] actual universal relative derivation and universal linear map
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Quotient/Basic.lean, Submodule.liftQ; Mathlib/RingTheory/Ideal/Quotient/Defs.lean, Ideal.Quotient.mk_surjective and eq_zero_iff_mem.
[relation] actual quotient comparison and its representative formula
[status] proved
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere.
-/
theorem relativeEulerComparison_span (a : L) :
    letI := potentialAlgebra k q
    relativeEulerComparison k q (relativeDlogSpan k q a) = jacobianQuotientMap k q a := by
  let : Algebra B L := potentialAlgebra k q
  change relativeEulerComparison k q (a • relativeDlog k q) = _
  rw [LinearMap.map_smul,relativeEulerComparison_dlog]
  change jacobianQuotientMap k q a * 1 = _
  exact mul_one _

/-- The kernel of the actual logarithmic span map is exactly the Jacobian ideal.

[source] Stacks00RS
[locator] Lemma 10.131.7, relative differential transitivity sequence and proof.
[relation] derived explicit presentation verified here through derivation and quotient universal properties
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D, span_range_derivation, Derivation.liftKaehlerDifferential and liftKaehlerDifferential_comp_D.
[relation] actual universal relative derivation and universal linear map
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Quotient/Basic.lean, Submodule.liftQ; Mathlib/RingTheory/Ideal/Quotient/Defs.lean, Ideal.Quotient.mk_surjective and eq_zero_iff_mem.
[relation] actual quotient comparison and its representative formula
[status] proved
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere.
-/
theorem relativeDlogSpan_kernel :
    letI := potentialAlgebra k q
    LinearMap.ker (relativeDlogSpan k q) = jacobianIdeal k q := by
  let : Algebra B L := potentialAlgebra k q
  apply le_antisymm
  · intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hh := congrArg (relativeEulerComparison k q) ha
    rw [relativeEulerComparison_span,map_zero] at hh
    exact hh
  · exact jacobianIdeal_le_ker k q

/-- The original relative differential presentation target is proved.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15.
[relation] proved algebraic rank-one consequence; arbitrary coefficient rings are an explicit generalization
[source] Stacks00RX
[locator] Lemma 10.131.14, polynomial differential basis.
[relation] Laurent rank-one specialization; the implemented proof uses explicit Laurent induction
[source] Stacks00RT
[locator] Lemma 10.131.8(2), localization in the target algebra.
[relation] Laurent and prime-local differential interpretation
[source] Stacks00RS
[locator] Lemma 10.131.7, relative differential transitivity sequence and proof.
[relation] derived explicit presentation verified here through derivation and quotient universal properties
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D, span_range_derivation, Derivation.liftKaehlerDifferential and liftKaehlerDifferential_comp_D.
[relation] actual universal relative derivation and universal linear map
[status] proved
[proves] Toric.ProjectiveLineLGDifferentialStatements.relativeDifferentialPresentationStatement
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere.
-/
theorem relativeDifferentialPresentation : relativeDifferentialPresentationStatement k q := by
  exact ⟨relativeDlogSpan_surjective k q, relativeDlogSpan_kernel k q⟩

/-- The specified quotient comparison is injective.

[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D, span_range_derivation, Derivation.liftKaehlerDifferential and liftKaehlerDifferential_comp_D.
[relation] actual universal relative derivation and universal linear map
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Quotient/Basic.lean, Submodule.liftQ; Mathlib/RingTheory/Ideal/Quotient/Defs.lean, Ideal.Quotient.mk_surjective and eq_zero_iff_mem.
[relation] actual quotient comparison and its representative formula
[status] proved
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere.
-/
theorem relativeJacobianComparison_injective :
    letI := potentialAlgebra k q
    Function.Injective (relativeJacobianComparison k q) := by
  let : Algebra B L := potentialAlgebra k q
  intro a b hab
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  have hh := congrArg (relativeEulerComparison k q) hab
  change relativeEulerComparison k q (relativeDlogSpan k q a) =
    relativeEulerComparison k q (relativeDlogSpan k q b) at hh
  simpa only [relativeEulerComparison_span, jacobianQuotientMap] using hh

/-- The actual specified linear equivalence from the Jacobian quotient to relative differentials.

[source] Stacks00RS
[locator] Lemma 10.131.7, relative differential transitivity sequence and proof.
[relation] derived explicit presentation verified here through derivation and quotient universal properties
[source] Mathlib401d
[locator] Mathlib/Algebra/Module/Submodule/Equiv.lean, LinearEquiv.ofBijective.
[relation] actual equivalence of the specified quotient comparison
[status] definition
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere. Both injectivity and surjectivity of the specified map are proved in this module; no presentation certificate is supplied as input.
-/
def relativeJacobianEquiv :
    letI := potentialAlgebra k q
    JacobianAlgebra k q ≃ₗ[L] RelativeDifferentials k q := by
  letI := potentialAlgebra k q
  exact LinearEquiv.ofBijective (relativeJacobianComparison k q)
    ⟨relativeJacobianComparison_injective k q, relativeJacobianComparison_surjective k q⟩

/-- The support of the actual relative differential module is the zero locus of the Jacobian ideal.

[source] Stacks00L2
[locator] Lemma 10.40.5, support of a finite module equals the zero locus of its annihilator.
[relation] applied to the actual cyclic Jacobian quotient after a proved module equivalence
[source] Mathlib401d
[locator] Mathlib/RingTheory/Support.lean, LinearEquiv.support_eq and Module.support_eq_zeroLocus; Mathlib/RingTheory/Ideal/Colon.lean, Ideal.annihilator_quotient; Mathlib/RingTheory/Finiteness/Basic.lean, Module.Finite.self and of_surjective.
[relation] existing module-support and cyclic-quotient theorems, with finiteness constructed explicitly
[status] proved
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere. This is a statement about actual prime-spectrum loci. No distinctness, reducedness, characteristic restriction, analytic critical-locus comparison or vanishing-cycle assertion is made.
-/
theorem relativeDifferentialSupport :
    letI := potentialAlgebra k q
    Module.support L (RelativeDifferentials k q) = PrimeSpectrum.zeroLocus (jacobianIdeal k q) := by
  let : Algebra B L := potentialAlgebra k q
  rw [← (relativeJacobianEquiv k q).support_eq]
  let : Module.Finite L L := Module.Finite.self L
  let : Module.Finite L (JacobianAlgebra k q) :=
    Module.Finite.of_surjective (jacobianIdeal k q).mkQ (Submodule.mkQ_surjective _)
  rw [Module.support_eq_zeroLocus,Ideal.annihilator_quotient]

/-- The original unramified-locus target is proved for the actual potential algebra.

[source] Stacks00UO
[locator] Lemma 10.148.3, formal unramifiedness iff the module of differentials is zero.
[relation] proved identification of the actual prime-local formally-unramified locus
[source] Stacks00RT
[locator] Lemma 10.131.8(2), localization in the target algebra.
[relation] Laurent and prime-local differential interpretation
[source] Stacks00L2
[locator] Lemma 10.40.5, support of a finite module equals the zero locus of its annihilator.
[relation] applied to the actual cyclic Jacobian quotient after a proved module equivalence
[source] Mathlib401d
[locator] Mathlib/RingTheory/Unramified/Locus.lean, Algebra.unramifiedLocus_eq_compl_support; Mathlib/RingTheory/Spectrum/Prime/Topology.lean, PrimeSpectrum.basicOpen_eq_zeroLocus_compl; Mathlib/RingTheory/Spectrum/Prime/Basic.lean, PrimeSpectrum.zeroLocus_span.
[relation] existing actual locus-to-support and principal-open comparisons
[status] proved
[proves] Toric.ProjectiveLineLGDifferentialStatements.unramifiedLocusStatement
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere. This is a statement about actual prime-spectrum loci. No distinctness, reducedness, characteristic restriction, analytic critical-locus comparison or vanishing-cycle assertion is made.
-/
theorem unramifiedLocus : unramifiedLocusStatement k q := by
  let : Algebra B L := potentialAlgebra k q
  change Algebra.unramifiedLocus B L = _
  rw [Algebra.unramifiedLocus_eq_compl_support,relativeDifferentialSupport]
  rw [jacobianIdeal,PrimeSpectrum.zeroLocus_span,PrimeSpectrum.basicOpen_eq_zeroLocus_compl]

/-- The actual quotient equivalence retains the prescribed forward formula.

[source] Mathlib401d
[locator] Mathlib/Algebra/Module/Submodule/Equiv.lean, LinearEquiv.ofBijective.
[relation] actual equivalence of the specified quotient comparison
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Quotient/Basic.lean, Submodule.liftQ; Mathlib/RingTheory/Ideal/Quotient/Defs.lean, Ideal.Quotient.mk_surjective and eq_zero_iff_mem.
[relation] actual quotient comparison and its representative formula
[status] proved
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere.
-/
theorem relativeJacobianEquiv_mk (a : L) :
    letI := potentialAlgebra k q
    relativeJacobianEquiv k q (jacobianQuotientMap k q a) = relativeDlogSpan k q a := rfl

/-- The inverse equivalence is the actual map induced by the quotient Euler derivation.

[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D, span_range_derivation, Derivation.liftKaehlerDifferential and liftKaehlerDifferential_comp_D.
[relation] actual universal relative derivation and universal linear map
[source] Mathlib401d
[locator] Mathlib/Algebra/Module/Submodule/Equiv.lean, LinearEquiv.ofBijective.
[relation] actual equivalence of the specified quotient comparison
[status] proved
[scope] All commutative coefficient rings and all q are allowed. The actual potentialAlgebra is selected wherever k[t] acts; its Algebra.toModule is explicit when an independent default Laurent module could interfere.
-/
theorem relativeJacobianEquiv_symm_apply (w : RelativeDifferentials k q) :
    letI := potentialAlgebra k q
    (relativeJacobianEquiv k q).symm w = relativeEulerComparison k q w := by
  let : Algebra B L := potentialAlgebra k q
  obtain ⟨a,rfl⟩ := relativeDlogSpan_surjective k q w
  rw [relativeEulerComparison_span]
  apply (relativeJacobianEquiv k q).symm_apply_eq.mpr
  rfl

end Toric.ProjectiveLineLGDifferentialProofs
