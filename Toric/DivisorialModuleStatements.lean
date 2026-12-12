module
public import Toric.LatticeTorusStatements
public import Toric.PolytopeSupportStatements
public import Toric.ConeMorphismStatements
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.PicardGroup

/-!
# Divisorial modules inside the Laurent algebra

The objects in this file are actual submodules of `k[M]`, with the actual
`k[sigma-dual intersect M]` action induced by the existing semigroup-algebra
inclusion. The affine tilde construction produces actual sheaves on the
existing `coneScheme`. A sheaf on the entire fan has not been glued here.

Source conventions follow Cox--Little--Schenck, *Toric Varieties* (2011),
Sections 4.2--4.3: the local vector satisfies `<m_sigma,u_rho> = -a_rho`,
so a local module generator is `chi(m_sigma)`, whereas a local equation
for the divisor itself is `chi(-m_sigma)`. Algebraic constructions below
work over a commutative base ring; the book's toric varieties are over C.
The official 2025-06-27 errata replace the Cartier/Q-Cartier hypotheses in
Section 9.1 on p.398 by Weil; the local weight formula (9.1.2) is used with
that correction.

Every declaration ending in `Statement` defines a proposition without
asserting its truth. The other definitions include the proofs required
to construct their stated algebraic objects and maps.
-/

@[expose] public noncomputable section

namespace Toric.DivisorialModuleStatements

open FanoMirrorStatements PolytopeSupportStatements ConeMorphismStatements

universe u
variable {k : Type u} [CommRing k] {n : ℕ}

/-- Finite Laurent sums satisfying all invariant-divisor inequalities.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190; Mathlib/Algebra/MonoidAlgebra/Module.lean, AddMonoidAlgebra.supported.
[relation] algebraic_implementation
[status] definition
[scope] Actual k-submodule of k[M], over an arbitrary commutative ring; identification with global sections on a glued fan scheme remains separate.
-/
def sectionModule {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) : Submodule k (AddMonoidAlgebra k (Lattice n)) :=
  AddMonoidAlgebra.supported k k (sectionExponents R a)

/-- Coefficients identify the actual submodule with finitely supported lattice sums.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190; Mathlib/Algebra/MonoidAlgebra/Module.lean, AddMonoidAlgebra.supportedEquivFinsupp.
[relation] algebraic_implementation
[status] definition
[scope] A constructed k-linear equivalence, including its inverse laws; it is not an assumed geometric global-section comparison.
-/
def sectionCoefficientEquiv {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) :
    sectionModule (k := k) R a ≃ₗ[k] (sectionExponents R a →₀ k) :=
  AddMonoidAlgebra.supportedEquivFinsupp _

/-- The monomial basis of the supported Laurent submodule.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190; Mathlib/LinearAlgebra/Finsupp/VectorSpace.lean, Finsupp.basisSingleOne; Module.Basis.map.
[relation] algebraic_implementation
[status] definition
[scope] Actual basis over a commutative ring, indexed by the prescribed lattice points; no finiteness or nonempty hypothesis is imposed.
-/
def sectionMonomialBasis {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) :
    Module.Basis (sectionExponents R a) k (sectionModule (k := k) R a) :=
  Finsupp.basisSingleOne.map (sectionCoefficientEquiv (k := k) R a).symm

/-- Translation by -m is a genuine equivalence of the exponent index sets.

[source] CLS2011
[locator] Proposition 4.1.2, p.171; equations (4.3.1)-(4.3.2), pp.189-190.
[relation] derived_algebraic_construction
[status] definition
[scope] The inverse is translation by +m; preservation of both integral inequality systems is checked in this definition.
-/
def principalExponentEquiv {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) (m : Lattice n) :
    sectionExponents R a ≃ sectionExponents R (a + principalCoefficients R m) where
  toFun x := ⟨x.val - m, by
    intro i
    have hx := x.property i
    change -(a i + pairing m (R.vector i)) ≤ pairing (x.val - m) (R.vector i)
    simp only [pairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    change -a i ≤ ∑ j, x.val j * R.vector i j at hx
    linarith⟩
  invFun x := ⟨x.val + m, by
    intro i
    have hx := x.property i
    change -(a i + pairing m (R.vector i)) ≤ pairing x.val (R.vector i) at hx
    change -a i ≤ pairing (x.val + m) (R.vector i)
    simp only [pairing, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    simp only [pairing] at hx
    linarith⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp

/-- Reindexing coefficients constructs the principal-divisor section equivalence.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.1.2, p.171, and Proposition 4.3.3, p.190; Mathlib/LinearAlgebra/Finsupp/LSum.lean, Finsupp.domLCongr.
[relation] derived_algebraic_construction
[status] definition
[scope] Actual k-linear equivalence induced by exponent translation; its identification with multiplication by chi(-m) is stated separately.
-/
def principalSectionEquiv {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) (m : Lattice n) :
    sectionModule (k := k) R a ≃ₗ[k]
      sectionModule (k := k) R (a + principalCoefficients R m) :=
  sectionCoefficientEquiv R a ≪≫ₗ
    Finsupp.domLCongr (principalExponentEquiv R a m) ≪≫ₗ
    (sectionCoefficientEquiv R (a + principalCoefficients R m)).symm

/-- The existing dual-cone semigroup algebra, with its actual ring operations.

[source] CLS2011; ToricBaseline20261106
[locator] CLS Theorem 1.2.18, pp.30-31, construction U_sigma = Spec C[sigma-dual intersect M]; Toric/DualGordan.lean, RationalPolyhedral.dualAffineSemigroup; Toric/Scheme.lean, coneScheme.
[relation] implementation_bridge
[status] definition
[scope] Defined for every actual cone; rational polyhedrality is needed only when comparing with the existing finite-type coneScheme.
-/
abbrev coneCoordinateAlgebra (k : Type u) [CommRing k] (C : Cone n) :=
  AddMonoidAlgebra k (latticePoints (dualCone C))

/-- Inclusion of the dual semigroup induces the actual coordinate algebra map.

[source] CLS2011; ToricBaseline20261106
[locator] CLS Theorem 1.2.18, pp.30-31, and Proposition 1.3.16, p.43; Toric/Semigroup.lean, algebraMapOf and algebraMapOf_injective.
[relation] implementation_bridge
[status] definition
[scope] An actual algebra homomorphism over an arbitrary commutative ring; its domain is not replaced by an abstract ring symbol.
-/
def coneCoordinateInclusion (C : Cone n) :
    coneCoordinateAlgebra k C →ₐ[k] AddMonoidAlgebra k (Lattice n) :=
  algebraMapOf (latticePoints (dualCone C)).subtype

/-- Scalar multiplication on Laurent polynomials through the actual inclusion.

[source] Mathlib401d; ToricBaseline20261106
[locator] Mathlib/Algebra/Algebra/Defs.lean, RingHom.toAlgebra; Toric/Semigroup.lean, algebraMapOf.
[relation] implementation_bridge
[status] definition
[scope] Constructs the Algebra structure from the specified inclusion, so the module action is ordinary Laurent multiplication by its image.
-/
instance coneLaurentAlgebra (C : Cone n) :
    Algebra (coneCoordinateAlgebra k C) (AddMonoidAlgebra k (Lattice n)) :=
  (coneCoordinateInclusion (k := k) C).toRingHom.toAlgebra

/-- Only the rays lying in the specified cone impose local section inequalities.

[source] CLS2011
[locator] Proposition 4.3.3, p.190; Section 9.1 local decomposition, pp.398-399, equation (9.1.2); official 2025-06-27 errata for p.398.
[relation] affine_specialization
[status] definition
[scope] A set of actual lattice exponents; no Cartier condition or local freeness is incorporated. It is defined for every C; the geometric chart interpretation requires C in the fan.
-/
def localSectionExponents {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) (C : Cone n) : Set (Lattice n) :=
  {m | ∀ i, realize (R.vector i) ∈ C → -a i ≤ pairing m (R.vector i)}

/-- The local inequality space as an actual k-submodule of the Laurent algebra.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190, and equation (9.1.2), p.399, with official errata for p.398; AddMonoidAlgebra.supported, Mathlib/Algebra/MonoidAlgebra/Module.lean.
[relation] algebraic_implementation
[status] definition
[scope] Defined over any commutative ring; the following definition adds the actual affine-coordinate-ring action.
-/
def localSectionSpace {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) (C : Cone n) :
    Submodule k (AddMonoidAlgebra k (Lattice n)) :=
  AddMonoidAlgebra.supported k k (localSectionExponents R a C)

/-- The local supported space is closed under the actual semigroup algebra action.

[source] CLS2011; Mathlib401d; ToricBaseline20261106
[locator] CLS Proposition 4.3.3, p.190, and equation (9.1.2), p.399, with official errata for p.398; AddMonoidAlgebra.support_coeff_single_mul_subset and induction_on; Toric/Cone.lean, mem_dualCone.
[relation] algebraic_implementation
[status] definition
[scope] All module closure obligations are proved here, over an arbitrary commutative ring and without assuming Cartier data or the desired local-freeness conclusion.
-/
def localSectionModule {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) (C : Cone n) :
    Submodule (coneCoordinateAlgebra k C) (AddMonoidAlgebra k (Lattice n)) where
  carrier := localSectionSpace (k := k) R a C
  zero_mem' := (localSectionSpace (k := k) R a C).zero_mem
  add_mem' := (localSectionSpace (k := k) R a C).add_mem
  smul_mem' := by
    intro q p hp
    change coneCoordinateInclusion C q * p ∈ localSectionSpace R a C
    induction q using AddMonoidAlgebra.induction_on with
    | of s =>
      change algebraMapOf (latticePoints (dualCone C)).subtype (chi s) * p ∈ _
      rw [algebraMapOf_chi]
      intro x hx i hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp
        (AddMonoidAlgebra.support_coeff_single_mul_subset p 1 (s : Lattice n) hx)
      have hv' := hp hv i hi
      have hs := s.property
      change realize (s : Lattice n) ∈ dualCone C at hs
      have hsreal := (mem_dualCone C _).mp hs (realize (R.vector i)) hi
      simp only [realize_apply] at hsreal
      have hsint : 0 ≤ pairing (s : Lattice n) (R.vector i) := by
        have hz : 0 ≤ ∑ j, R.vector i j * (s : Lattice n) j := by
          exact_mod_cast hsreal
        simpa [pairing, mul_comm] using hz
      change -a i ≤ pairing ((s : Lattice n) + v) (R.vector i)
      simp only [pairing, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      simp only [pairing] at hv' hsint
      linarith
    | add q r hq hr =>
      simpa only [map_add, add_mul] using
        (localSectionSpace (k := k) R a C).add_mem hq hr
    | smul c q hq =>
      simpa only [map_smul, smul_mul_assoc] using
        (localSectionSpace (k := k) R a C).smul_mem c hq

/-- The coordinate inclusions commute with the actual cone-inclusion algebra map.

[source] CLS2011; ToricBaseline20261106
[locator] CLS Proposition 1.3.16 and equation (1.3.4), p.43; Toric/Semigroup.lean, algebraMapOf_comp.
[relation] derived_construction_law
[status] proved
[scope] Establishes the equality used to check semilinearity of local restriction maps; the constructed faceAlgebraMap is reused from ConeMorphismStatements.
-/
theorem coneCoordinateInclusion_face {F C : Cone n} (hFC : F ≤ C) :
    (coneCoordinateInclusion (k := k) F).comp (faceAlgebraMap k hFC) =
      coneCoordinateInclusion (k := k) C := by
  change (algebraMapOf (dualSemigroup F).subtype).comp
      (algebraMapOf (faceInclusion hFC)) = algebraMapOf (dualSemigroup C).subtype
  rw [← algebraMapOf_comp]
  congr 1

/-- Restricting to a smaller cone preserves the Laurent polynomial and its sections.

[source] CLS2011
[locator] Proposition 1.3.16 and equation (1.3.4), p.43; Section 9.1, equations (9.1.1)-(9.1.2), pp.398-399.
[relation] affine_algebraic_implementation
[status] definition
[scope] An actual semilinear map over faceAlgebraMap, with its scalar law checked. Inclusion suffices algebraically; the geometric open restriction additionally uses the face hypothesis.
-/
def localRestrictionMap {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) {F C : Cone n} (hFC : F ≤ C) :
    localSectionModule (k := k) R a C →ₛₗ[(faceAlgebraMap k hFC).toRingHom]
      localSectionModule (k := k) R a F where
  toFun p := ⟨p.val, fun v hv i hi => p.property hv i (hFC hi)⟩
  map_add' _ _ := rfl
  map_smul' c p := by
    apply Subtype.ext
    change coneCoordinateInclusion C c * p.val =
      coneCoordinateInclusion F (faceAlgebraMap k hFC c) * p.val
    rw [← AlgHom.comp_apply, coneCoordinateInclusion_face]

/-- An admissible monomial is an actual element of the local module.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.3.3, p.190; AddMonoidAlgebra.supported_eq_span_single, Mathlib/Algebra/MonoidAlgebra/Module.lean.
[relation] algebraic_implementation
[status] definition
[scope] Constructs a subtype element using its verified support, without a nonzero-coefficient or field assumption.
-/
def localMonomialSection {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) (C : Cone n) (m : Lattice n)
    (hm : m ∈ localSectionExponents R a C) : localSectionModule (k := k) R a C :=
  ⟨chi m, by
    change chi m ∈ AddMonoidAlgebra.supported k k (localSectionExponents R a C)
    rw [AddMonoidAlgebra.supported_eq_span_single]
    exact Submodule.subset_span ⟨m, hm, rfl⟩⟩

/-- Multiplication by the proposed Cartier generator, as an actual module map.

[source] CLS2011; Mathlib401d
[locator] CLS Theorem 4.2.8(c), p.181, and Proposition 4.3.3, p.190; LinearMap.toSpanSingleton.
[relation] derived_algebraic_construction
[status] definition
[scope] The input is only the ray equation for m; bijectivity is not an input and is a separate target. The generator is chi(m), not the divisor's equation chi(-m).
-/
def cartierGeneratorMap {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) (C : Cone n) (m : Lattice n)
    (hm : m ∈ localEquationSet R a C) :
    coneCoordinateAlgebra k C →ₗ[coneCoordinateAlgebra k C]
      localSectionModule (k := k) R a C :=
  LinearMap.toSpanSingleton _ _
    (localMonomialSection R a C m (fun i hi => (hm i hi).symm.le))

/-- Multiplication by chi(-m) gives an actual affine-coordinate-module equivalence.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.1.2, p.171; Proposition 4.3.3, p.190; equation (9.1.2), p.399; AddMonoidAlgebra.support_coeff_single_mul_subset.
[relation] derived_algebraic_construction
[status] definition
[scope] Both support preservation and inverse laws are proved. The equivalence is linear over the actual k[sigma-dual intersect M], for any commutative k.
-/
def principalLocalModuleEquiv {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) (C : Cone n) (m : Lattice n) :
    localSectionModule (k := k) R a C ≃ₗ[coneCoordinateAlgebra k C]
      localSectionModule (k := k) R (a + principalCoefficients R m) C where
  toFun p := ⟨chi (-m) * p.val, by
    intro x hx i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp
      (AddMonoidAlgebra.support_coeff_single_mul_subset p.val 1 (-m) hx)
    have hv' := p.property hv i hi
    change -(a i + pairing m (R.vector i)) ≤ pairing (-m + v) (R.vector i)
    simp only [pairing, Pi.add_apply, Pi.neg_apply, add_mul, neg_mul,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    simp only [pairing] at hv'
    linarith⟩
  invFun p := ⟨chi m * p.val, by
    intro x hx i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp
      (AddMonoidAlgebra.support_coeff_single_mul_subset p.val 1 m hx)
    have hv' := p.property hv i hi
    change -(a i + pairing m (R.vector i)) ≤ pairing v (R.vector i) at hv'
    change -a i ≤ pairing (m + v) (R.vector i)
    simp only [pairing, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    simp only [pairing] at hv'
    linarith⟩
  left_inv p := by
    apply Subtype.ext
    change chi m * (chi (-m) * p.val) = p.val
    rw [← mul_assoc, ← chi_add]
    simp
  right_inv p := by
    apply Subtype.ext
    change chi (-m) * (chi m * p.val) = p.val
    rw [← mul_assoc, ← chi_add]
    simp
  map_add' p q := by
    apply Subtype.ext
    exact mul_add _ _ _
  map_smul' c p := by
    apply Subtype.ext
    change chi (-m) * (coneCoordinateInclusion C c * p.val) =
      coneCoordinateInclusion C c * (chi (-m) * p.val)
    ac_rfl

/-- The actual cone generated by the enumerated ray vectors which lie in C.

[source] CLS2011; ToricBaseline20261106
[locator] CLS Lemma 1.2.15 and the preceding ray-generator paragraph, p.29; Toric/Cone.lean, coneOf.
[relation] auxiliary_geometric_construction
[status] definition
[scope] The equality with C is deliberately not built into the object or the ray enumeration.
-/
def enumeratedRayHull {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (C : Cone n) : Cone n :=
  coneOf (fun i : {i : Fin R.count // realize (R.vector i) ∈ C} => R.vector i.val)

/-- The independent cone-generation condition needed for constructive local trivializations.

[source] CLS2011
[locator] Lemma 1.2.15, p.29.
[relation] auxiliary_geometric_condition
[status] definition
[scope] This asserts only a concrete equality of cones. It does not assume surjectivity of a module map, local freeness, invertibility, or any sheaf conclusion.
-/
def RaysGenerateCone {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (C : Cone n) : Prop := C = enumeratedRayHull R C

/-- Every cone of the actual fan has the prescribed ray-generated description.

[source] CLS2011
[locator] Lemma 1.2.15, p.29; Definition 3.1.2, p.106.
[relation] derived_fan_specialization
[status] statement
[scope] This separate polyhedral bridge remains unproved; the constructions below state its use explicitly instead of assuming their desired conclusions.
-/
def fanRaysGenerateConeStatement (fan : FiniteRationalFan n)
    (R : RayEnumeration fan) : Prop :=
  ∀ C ∈ fan.cones, RaysGenerateCone R C

/-- Under the independent ray-generation condition, local exponents are a semigroup translate.

[source] CLS2011; ToricBaseline20261106
[locator] CLS Theorem 4.2.8(c), p.181, and equation (9.1.2), p.399; Toric/Cone.lean, dualCone_coneOf.
[relation] derived_algebraic_construction
[status] definition
[scope] Constructs both inverse functions and proves the inequalities. The only extra geometric input is the explicitly displayed equality C = enumeratedRayHull R C.
-/
def cartierExponentEquivOfRayHull {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) (C : Cone n) (hgen : RaysGenerateCone R C)
    (m : Lattice n) (hm : m ∈ localEquationSet R a C) :
    latticePoints (dualCone C) ≃ localSectionExponents R a C where
  toFun s := ⟨m + s.val, by
    intro i hi
    have hs := s.property
    change realize (s : Lattice n) ∈ dualCone C at hs
    have hsreal := (mem_dualCone C _).mp hs (realize (R.vector i)) hi
    simp only [realize_apply] at hsreal
    have hsint : 0 ≤ pairing s.val (R.vector i) := by
      have hz : 0 ≤ ∑ j, R.vector i j * s.val j := by exact_mod_cast hsreal
      simpa [pairing, mul_comm] using hz
    have hm' := hm i hi
    change -a i ≤ pairing (m + s.val) (R.vector i)
    simp only [pairing, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    simp only [pairing] at hm' hsint
    linarith⟩
  invFun x := ⟨x.val - m, by
    change realize (x.val - m) ∈ dualCone C
    apply (congrArg dualCone (show C = enumeratedRayHull R C from hgen)).ge
    apply (dualCone_coneOf _ _).mpr
    intro i
    have hx := x.property i.val i.property
    have hm' := hm i.val i.property
    have hz : 0 ≤ ∑ j, R.vector i.val j * (x.val j - m j) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      simp only [pairing] at hx hm'
      simp_rw [mul_comm (R.vector i.val _)]
      linarith
    simp only [realize_apply, Pi.sub_apply]
    exact_mod_cast hz⟩
  left_inv s := by apply Subtype.ext; change m + s.val - m = s.val; abel
  right_inv x := by apply Subtype.ext; change m + (x.val - m) = x.val; abel

/-- The specified Cartier generator is an actual linear equivalence under ray generation.

[source] CLS2011; Mathlib401d; ToricBaseline20261106
[locator] CLS Theorem 4.2.8(c), p.181, and equation (9.1.2), p.399; Submodule.span_induction; Toric/Semigroup.lean, algebraMapOf_injective and chi_add.
[relation] derived_algebraic_construction
[status] definition
[scope] Bijectivity is proved here from the independent cone-generation condition and the local ray equations; it is not a supplied certificate or an assumed field.
-/
def cartierGeneratorEquivOfRayHull {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) (C : Cone n) (hgen : RaysGenerateCone R C)
    (m : Lattice n) (hm : m ∈ localEquationSet R a C) :
    coneCoordinateAlgebra k C ≃ₗ[coneCoordinateAlgebra k C]
      localSectionModule (k := k) R a C := by
  apply LinearEquiv.ofBijective (cartierGeneratorMap (k := k) R a C m hm)
  constructor
  · intro p q hpq
    have he := congrArg Subtype.val hpq
    change coneCoordinateInclusion C p * chi m = coneCoordinateInclusion C q * chi m at he
    have he' := congrArg (fun z => z * chi (k := k) (-m)) he
    apply algebraMapOf_injective (k := k)
      (latticePoints (dualCone C)).subtype Subtype.val_injective
    change coneCoordinateInclusion C p = coneCoordinateInclusion C q
    simpa only [mul_assoc, ← chi_add, add_neg_cancel, chi_zero, mul_one] using he'
  · rintro ⟨p, hp⟩
    change p ∈ AddMonoidAlgebra.supported k k (localSectionExponents R a C) at hp
    have hex : ∃ q : coneCoordinateAlgebra k C,
        coneCoordinateInclusion C q * chi m = p := by
      have hspan : p ∈ Submodule.span k
          ((fun v : Lattice n => AddMonoidAlgebra.single v (1 : k)) ''
            localSectionExponents R a C) := by
        simpa only [AddMonoidAlgebra.supported_eq_span_single] using hp
      clear hp
      induction hspan using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨v, hv, rfl⟩ := hz
        let s := (cartierExponentEquivOfRayHull R a C hgen m hm).symm ⟨v, hv⟩
        have hs : m + s.val = v :=
          congrArg Subtype.val ((cartierExponentEquivOfRayHull R a C hgen m hm).apply_symm_apply ⟨v, hv⟩)
        refine ⟨chi s, ?_⟩
        change algebraMapOf (latticePoints (dualCone C)).subtype (chi s) * chi m = chi v
        rw [algebraMapOf_chi, ← chi_add, add_comm]
        exact congrArg (chi (k := k)) hs
      | zero => exact ⟨0, by simp⟩
      | add p q hp hq hp' hq' =>
        obtain ⟨p', hp'⟩ := hp'
        obtain ⟨q', hq'⟩ := hq'
        exact ⟨p' + q', by rw [map_add, add_mul, hp', hq']⟩
      | smul c p hp hp' =>
        obtain ⟨q, hq⟩ := hp'
        exact ⟨c • q, by rw [map_smul, smul_mul_assoc, hq]⟩
    obtain ⟨q, hq⟩ := hex
    exact ⟨q, Subtype.ext hq⟩

/-- A one-element basis for the actual local module under the independent cone hypothesis.

[source] CLS2011; Mathlib401d
[locator] CLS Theorem 4.2.8(c), p.181, and Theorem 6.0.18, p.253; Mathlib/LinearAlgebra/Basis/Basic.lean, Module.Basis.singleton and Module.Basis.map.
[relation] derived_algebraic_construction
[status] definition
[scope] Actual rank-one basis, with its basis laws proved through the constructed linear equivalence; arbitrary commutative k is allowed.
-/
def cartierRankOneBasisOfRayHull {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) (C : Cone n) (hgen : RaysGenerateCone R C)
    (m : Lattice n) (hm : m ∈ localEquationSet R a C) :
    Module.Basis (Fin 1) (coneCoordinateAlgebra k C) (localSectionModule (k := k) R a C) :=
  (Module.Basis.singleton (Fin 1) (coneCoordinateAlgebra k C)).map
    (cartierGeneratorEquivOfRayHull R a C hgen m hm)

/-- An exponent annihilating the cone's rays gives a genuine unit of its coordinate ring.

[source] CLS2011; ToricBaseline20261106
[locator] CLS Theorem 4.2.8(1)-(2), p.181, and the unit criterion in Proposition 4.0.16(b), p.162; Toric/Semigroup.lean, chi_add.
[relation] derived_algebraic_construction
[status] definition
[scope] The ray-generation condition proves that both m and -m lie in the actual dual semigroup; the two inverse laws of the coordinate-ring unit are checked.
-/
def coneCharacterUnitOfRayHull {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (C : Cone n) (hgen : RaysGenerateCone R C) (m : Lattice n)
    (hm : ∀ i, realize (R.vector i) ∈ C → pairing m (R.vector i) = 0) :
    (coneCoordinateAlgebra k C)ˣ := by
  have hz : (0 : Lattice n) ∈ localEquationSet R 0 C := by
    intro i hi
    simp [pairing]
  let e := cartierExponentEquivOfRayHull R 0 C hgen 0 hz
  let s : latticePoints (dualCone C) := e.symm ⟨m, by
    intro i hi
    change 0 ≤ pairing m (R.vector i)
    rw [hm i hi]⟩
  let t : latticePoints (dualCone C) := e.symm ⟨-m, by
    intro i hi
    change 0 ≤ pairing (-m) (R.vector i)
    have hm' := hm i hi
    simp only [pairing, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
      show (∑ j, m j * R.vector i j) = 0 from hm', neg_zero]
    exact le_rfl⟩
  have hst : s + t = 0 := by
    apply Subtype.ext
    change (m - 0) + (-m - 0) = 0
    simp
  exact {
    val := chi s
    inv := chi t
    val_inv := by rw [← chi_add, hst, chi_zero]
    inv_val := by rw [← chi_add, add_comm, hst, chi_zero] }

/-- The constructed coordinate-ring unit has exactly the prescribed Laurent character.

[source] CLS2011; ToricBaseline20261106
[locator] CLS Theorem 4.2.8(1), p.181; Toric/Semigroup.lean, algebraMapOf_chi.
[relation] derived_construction_law
[status] proved
[scope] Checks the specified inclusion image and its sign; no density or geometric descent statement is used.
-/
theorem coneCoordinateInclusion_characterUnit {fan : FiniteRationalFan n}
    (R : RayEnumeration fan) (C : Cone n) (hgen : RaysGenerateCone R C)
    (m : Lattice n)
    (hm : ∀ i, realize (R.vector i) ∈ C → pairing m (R.vector i) = 0) :
    coneCoordinateInclusion (k := k) C
      ((coneCharacterUnitOfRayHull (k := k) R C hgen m hm) : coneCoordinateAlgebra k C) =
      chi m := by
  change algebraMapOf (latticePoints (dualCone C)).subtype (chi _) = chi m
  rw [algebraMapOf_chi]
  congr 1
  change m - 0 = m
  simp

/-- The actual transition unit chi(m_D-m_C) on the overlap cone.

[source] CLS2011
[locator] Theorem 4.2.8(2), p.181; Theorem 6.0.18, p.253, proof using g_ij=f_i/f_j with f_i=chi(-m_i).
[relation] derived_transition_construction
[status] definition
[scope] Constructed in k[(C intersect D)-dual intersect M], with its inverse. Only local ray equations and the explicit overlap ray-generation condition are used.
-/
def cartierTransitionUnitOfRayHull {fan : FiniteRationalFan n}
    {R : RayEnumeration fan} {a : DivisorCoefficients R}
    (data : LocalCartierData fan R a)
    (C D : {C : Cone n // C ∈ fan.cones})
    (hgen : RaysGenerateCone R (C.val ⊓ D.val)) :
    (coneCoordinateAlgebra k (C.val ⊓ D.val))ˣ :=
  coneCharacterUnitOfRayHull R _ hgen (data.linearPart D - data.linearPart C) (by
    intro i hi
    have hC := data.localEquation C i hi.1
    have hD := data.localEquation D i hi.2
    simp only [pairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    simp only [pairing] at hC hD
    linarith)

/-- The actual transition units satisfy the cocycle identity after restriction to the triple overlap.

[source] CLS2011; ToricBaseline20261106
[locator] CLS Theorem 6.0.18, p.253, transition functions g_ij=f_i/f_j; Proposition 1.3.16, p.43; Toric/Semigroup.lean, algebraMapOf_injective and chi_add.
[relation] derived_transition_law
[status] proved
[scope] Equality in the actual unit group of the triple-overlap coordinate ring. Explicit pairwise ray-generation conditions remain visible; no global scheme or sheaf has been assumed to descend.
-/
theorem cartierTransitionUnit_cocycle {fan : FiniteRationalFan n}
    {R : RayEnumeration fan} {a : DivisorCoefficients R}
    (data : LocalCartierData fan R a)
    (C D E : {C : Cone n // C ∈ fan.cones})
    (hCD : RaysGenerateCone R (C.val ⊓ D.val))
    (hDE : RaysGenerateCone R (D.val ⊓ E.val))
    (hCE : RaysGenerateCone R (C.val ⊓ E.val)) :
    Units.map ((faceAlgebraMap k
      (show (C.val ⊓ D.val) ⊓ E.val ≤ C.val ⊓ D.val from inf_le_left)) :
        coneCoordinateAlgebra k (C.val ⊓ D.val) →*
          coneCoordinateAlgebra k ((C.val ⊓ D.val) ⊓ E.val))
        (cartierTransitionUnitOfRayHull (k := k) data C D hCD) *
    Units.map ((faceAlgebraMap k
      (show (C.val ⊓ D.val) ⊓ E.val ≤ D.val ⊓ E.val from
        le_inf (inf_le_left.trans inf_le_right) inf_le_right)) :
        coneCoordinateAlgebra k (D.val ⊓ E.val) →*
          coneCoordinateAlgebra k ((C.val ⊓ D.val) ⊓ E.val))
        (cartierTransitionUnitOfRayHull (k := k) data D E hDE) =
    Units.map ((faceAlgebraMap k
      (show (C.val ⊓ D.val) ⊓ E.val ≤ C.val ⊓ E.val from
        le_inf (inf_le_left.trans inf_le_left) inf_le_right)) :
        coneCoordinateAlgebra k (C.val ⊓ E.val) →*
          coneCoordinateAlgebra k ((C.val ⊓ D.val) ⊓ E.val))
        (cartierTransitionUnitOfRayHull (k := k) data C E hCE) := by
  apply Units.ext
  have hinc : Function.Injective
      (coneCoordinateInclusion (k := k) ((C.val ⊓ D.val) ⊓ E.val)) :=
    algebraMapOf_injective
      (latticePoints (dualCone ((C.val ⊓ D.val) ⊓ E.val))).subtype Subtype.val_injective
  apply hinc
  simp only [Units.val_mul, Units.coe_map, AlgHom.coe_toMonoidHom, map_mul,
    ← AlgHom.comp_apply, coneCoordinateInclusion_face]
  simp only [cartierTransitionUnitOfRayHull, coneCoordinateInclusion_characterUnit]
  rw [← chi_add]
  congr 1
  abel

open CategoryTheory AlgebraicGeometry

/-- The actual tilde sheaf of the local divisorial module on the existing affine chart.

[source] CLS2011; Mathlib401d; ToricBaseline20261106
[locator] CLS Proposition 4.3.3, p.190, and equation (9.1.2), p.399; Mathlib/AlgebraicGeometry/Modules/Tilde.lean, AlgebraicGeometry.tilde; Toric/Scheme.lean, coneScheme.
[relation] affine_sheaf_implementation
[status] definition
[scope] A genuine sheaf of modules on coneScheme, defined over a commutative ring. Global gluing and identification with the sheaf of an actual geometric divisor are separate tasks.
-/
def localDivisorialSheaf {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) {C : Cone n} (hC : RationalPolyhedral C) :
    (coneScheme k hC).Modules :=
  tilde (ModuleCat.of (coneCoordinateAlgebra k C) (localSectionModule (k := k) R a C))

/-- Quasi-coherence follows from the already proved affine tilde construction.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Modules/Tilde.lean, the instance (tilde M).IsQuasicoherent in section IsQuasicoherent.
[relation] exact_api_specialization
[status] proved
[scope] This proves quasi-coherence for the actual affine sheaf, without any Cartier, smoothness, or global-fan hypothesis.
-/
instance localDivisorialSheafQuasicoherent {fan : FiniteRationalFan n}
    (R : RayEnumeration fan) (a : DivisorCoefficients R)
    {C : Cone n} (hC : RationalPolyhedral C) :
    (localDivisorialSheaf (k := k) R a hC).IsQuasicoherent :=
  inferInstanceAs ((tilde (R := CommRingCat.of (coneCoordinateAlgebra k C))
    (ModuleCat.of (coneCoordinateAlgebra k C)
      (localSectionModule (k := k) R a C))).IsQuasicoherent)

/-- The actual structure sheaf regarded as a module over itself on the same chart.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Modules/Tilde.lean, tildeSelf; SheafOfModules.unit.
[relation] exact_api_specialization
[status] definition
[scope] A real sheaf-of-modules object on coneScheme, not an abstract symbol for a rank-one object.
-/
def localStructureModuleSheaf {C : Cone n} (hC : RationalPolyhedral C) :
    (coneScheme k hC).Modules :=
  SheafOfModules.unit (coneScheme k hC).ringCatSheaf

/-- Sheafification of the specified local generator map.

[source] CLS2011; Mathlib401d
[locator] CLS Theorem 4.2.8, p.181, and Theorem 6.0.18, p.253; Mathlib/AlgebraicGeometry/Modules/Tilde.lean, tilde.map and tildeSelf.
[relation] derived_affine_sheaf_map
[status] definition
[scope] This is an actual morphism from the structure module to the actual tilde sheaf; its being an isomorphism is not assumed.
-/
def cartierGeneratorSheafMap {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) {C : Cone n} (hC : RationalPolyhedral C)
    (m : Lattice n) (hm : m ∈ localEquationSet R a C) :
    localStructureModuleSheaf (k := k) hC ⟶ localDivisorialSheaf (k := k) R a hC :=
  (tildeSelf (R := CommRingCat.of (coneCoordinateAlgebra k C))).inv ≫
    tilde.map (ModuleCat.ofHom (cartierGeneratorMap (k := k) R a C m hm))

/-- Under explicit ray generation, the Cartier generator constructs a real affine sheaf trivialization.

[source] CLS2011; Mathlib401d
[locator] CLS Theorem 4.2.8, p.181, and Theorem 6.0.18, p.253; Mathlib/AlgebraicGeometry/Modules/Tilde.lean, tildeSelf and tilde.functor.
[relation] derived_affine_sheaf_construction
[status] definition
[scope] Actual isomorphism in (coneScheme k hC).Modules, constructed from the proved local module equivalence under an independent cone-generation condition.
-/
def cartierSheafIsoOfRayHull {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) {C : Cone n} (hC : RationalPolyhedral C)
    (hgen : RaysGenerateCone R C) (m : Lattice n)
    (hm : m ∈ localEquationSet R a C) :
    localStructureModuleSheaf (k := k) hC ≅ localDivisorialSheaf (k := k) R a hC :=
  (tildeSelf (R := CommRingCat.of (coneCoordinateAlgebra k C))).symm ≪≫
    (tilde.functor (CommRingCat.of (coneCoordinateAlgebra k C))).mapIso
      (cartierGeneratorEquivOfRayHull (k := k) R a C hgen m hm).toModuleIso

/-- The actual module-to-global-sections comparison supplied by the affine tilde API.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Modules/Tilde.lean, AlgebraicGeometry.tilde.isoTop and tilde.toTildeΓNatIso.
[relation] exact_api_specialization
[status] definition
[scope] A constructed isomorphism for this affine tilde sheaf; no comparison to sections on an unconstructed fan scheme is asserted.
-/
def localModuleSectionsIso {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) {C : Cone n} (hC : RationalPolyhedral C) :
    ModuleCat.of (coneCoordinateAlgebra k C) (localSectionModule (k := k) R a C) ≅
      moduleSpecΓFunctor.obj (localDivisorialSheaf (k := k) R a hC) :=
  (tilde.toTildeΓNatIso (R := CommRingCat.of (coneCoordinateAlgebra k C))).app
    (ModuleCat.of (coneCoordinateAlgebra k C) (localSectionModule (k := k) R a C))

/-- The actual affine sheaf isomorphism induced by multiplication by a character.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.1.2, p.171, and Proposition 4.3.3, p.190; tilde.functor.mapIso and LinearEquiv.toModuleIso.
[relation] derived_affine_sheaf_construction
[status] definition
[scope] Actual sheaf isomorphism on one coneScheme; globally compatible restriction maps and global gluing are not implicit inputs.
-/
def principalLocalSheafIso {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) {C : Cone n} (hC : RationalPolyhedral C)
    (m : Lattice n) :
    localDivisorialSheaf (k := k) R a hC ≅
      localDivisorialSheaf (k := k) R (a + principalCoefficients R m) hC :=
  (tilde.functor (CommRingCat.of (coneCoordinateAlgebra k C))).mapIso
    (principalLocalModuleEquiv (k := k) R a C m).toModuleIso

/-- The constructed global section equivalence has the prescribed multiplication formula.

[source] CLS2011; Mathlib401d
[locator] CLS Proposition 4.1.2 and Proposition 4.3.3; AddMonoidAlgebra.mapDomainLinearEquiv_single and single_mul_single.
[relation] derived_coordinate_identity
[status] statement
[scope] Equality of the specified underlying Laurent polynomials, rather than the mere existence of some linear equivalence.
-/
def principalSectionFormulaStatement {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) (m : Lattice n) : Prop :=
  ∀ p : sectionModule (k := k) R a,
    (principalSectionEquiv R a m p).val = chi (-m) * p.val

/-- The coefficient description of the global module uses exactly the real polyhedron's lattice points.

[source] CLS2011
[locator] Equation (4.3.2) and Proposition 4.3.3, p.190.
[relation] derived_coordinate_bridge
[status] statement
[scope] Equality of two actual Laurent submodules; it makes no geometric global-section claim.
-/
def sectionModulePolyhedronStatement {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) : Prop :=
  sectionModule (k := k) R a =
    AddMonoidAlgebra.supported k k {m : Lattice n | realize m ∈ coefficientPolyhedron R a}

/-- Global inequalities amount to the intersection of all the local inequality spaces.

[source] CLS2011
[locator] Proposition 4.3.3, p.190; Section 9.1, pp.398-399, local weight decomposition and equation (9.1.2).
[relation] derived_algebraic_identity
[status] statement
[scope] An intersection of specified k-submodules inside k[M], not a substitute for proving sheaf descent on a fan scheme.
-/
def sectionModuleLocalIntersectionStatement (fan : FiniteRationalFan n)
    (R : RayEnumeration fan) (a : DivisorCoefficients R) : Prop :=
  sectionModule (k := k) R a =
    ⨅ C : {C : Cone n // C ∈ fan.cones}, localSectionSpace (k := k) R a C.val

/-- Over a complete fan, the actual supported Laurent module is finite over k.

[source] CLS2011
[locator] Proposition 4.3.8(b), p.193, and Proposition 4.3.3, p.190.
[relation] derived_generalization
[status] statement
[scope] Finite generation over any commutative ring follows from finiteness of the lattice points; k need not be a field and the polyhedron may be empty.
-/
def completeSectionModuleFiniteStatement (fan : FiniteRationalFan n)
    (R : RayEnumeration fan) (a : DivisorCoefficients R) : Prop :=
  IsComplete fan → Module.Finite k (sectionModule (k := k) R a)

/-- Cartier local equations translate the dual semigroup into the local exponent set.

[source] CLS2011
[locator] Theorem 4.2.8(c), p.181; Proposition 4.3.3, p.190; equation (9.1.2), p.399.
[relation] derived_affine_corollary
[status] statement
[scope] Requires that C is an actual cone of the enumerated fan; completeness and smoothness are not required.
-/
def cartierLocalExponentsStatement {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) (C : Cone n) (m : Lattice n) : Prop :=
  C ∈ fan.cones → m ∈ localEquationSet R a C →
    localSectionExponents R a C =
      (fun s : Lattice n => m + s) '' (latticePoints (dualCone C) : Set (Lattice n))

/-- The specified generator map is bijective, rather than an arbitrary chosen isomorphism.

[source] CLS2011
[locator] Theorem 4.2.8(c), p.181, and Proposition 4.3.3, p.190; derived local module formula.
[relation] derived_affine_corollary
[status] statement
[scope] The map and both module structures were constructed independently. No local-freeness conclusion is assumed as data.
-/
def cartierGeneratorBijectiveStatement {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) (C : Cone n) (m : Lattice n)
    (hm : m ∈ localEquationSet R a C) : Prop :=
  C ∈ fan.cones → Function.Bijective (cartierGeneratorMap (k := k) R a C m hm)

/-- Local Cartier data imply an invertible module in Mathlib's actual tensor-dual sense.

[source] CLS2011; Mathlib401d
[locator] CLS Theorem 4.2.8, p.181, and Theorem 6.0.18, p.253; Mathlib/RingTheory/PicardGroup.lean, Module.Invertible.
[relation] derived_affine_algebraic_corollary
[status] statement
[scope] Module.Invertible means the canonical dual-tensor evaluation is bijective. This is a claim about the constructed affine module, not an unconstructed global invertible sheaf.
-/
def cartierLocalModuleInvertibleStatement {fan : FiniteRationalFan n}
    (R : RayEnumeration fan) (a : DivisorCoefficients R)
    (_data : LocalCartierData fan R a) : Prop :=
  ∀ C : {C : Cone n // C ∈ fan.cones},
    Module.Invertible (coneCoordinateAlgebra k C.val)
      (localSectionModule (k := k) R a C.val)

/-- The local Cartier module is free of rank one over its actual affine coordinate ring.

[source] CLS2011; Mathlib401d
[locator] CLS Theorem 4.2.8, p.181, and Theorem 6.0.18, p.253; Mathlib/RingTheory/PicardGroup.lean, Module.Invertible.free_iff_linearEquiv and rank_eq_one.
[relation] derived_affine_algebraic_corollary
[status] statement
[scope] Nontrivial k is explicit for the rank-one assertion. No field, completeness, or smoothness hypothesis is used.
-/
def cartierLocalModuleRankOneStatement [Nontrivial k] {fan : FiniteRationalFan n}
    (R : RayEnumeration fan) (a : DivisorCoefficients R)
    (_data : LocalCartierData fan R a) : Prop :=
  ∀ C : {C : Cone n // C ∈ fan.cones},
    Module.Free (coneCoordinateAlgebra k C.val) (localSectionModule (k := k) R a C.val) ∧
      Module.rank (coneCoordinateAlgebra k C.val)
        (localSectionModule (k := k) R a C.val) = 1

/-- The specified sheaf map is an actual local trivialization on every cone chart.

[source] CLS2011; Mathlib401d
[locator] CLS Theorem 4.2.8, p.181, and Theorem 6.0.18, p.253; Mathlib/AlgebraicGeometry/Modules/Tilde.lean, tilde.functor.
[relation] derived_affine_sheaf_corollary
[status] statement
[scope] IsIso refers to the constructed morphism in the real category (coneScheme k hC).Modules; it does not assert a global fan line bundle has been glued.
-/
def cartierGeneratorSheafIsoStatement {fan : FiniteRationalFan n}
    (R : RayEnumeration fan) (a : DivisorCoefficients R)
    (data : LocalCartierData fan R a) : Prop :=
  ∀ C : {C : Cone n // C ∈ fan.cones},
    IsIso (cartierGeneratorSheafMap (k := k) R a (fan.rational C.val C.property)
      (data.linearPart C) (data.localEquation C))

end Toric.DivisorialModuleStatements
