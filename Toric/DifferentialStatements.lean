module
public import Toric.OrbitConeStatements
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Affine toric differentials, logarithmic forms, and residue maps

Every object below is constructed from the existing monoid algebras, Mathlib
Kahler differentials, exterior powers, quotient modules, and affine tilde
sheaves. The Euler derivations have their Leibniz laws proved; the torus
localization comparison is an actual equivalence obtained from the existing
conductor-localization theorem. Declarations ending in `Statement` are
unproved propositions about these specified objects.

Primary source: Cox--Little--Schenck, Toric Varieties (2011), equations
(8.1.1)--(8.1.4), pp.358--359, Theorem 8.1.1, p.359, Exercises 8.1.1--8.1.2,
p.364, and Proposition 8.2.1, p.366. All coefficient-ring extensions are
marked explicitly: the source works over C, whereas these algebraic
constructions work over arbitrary commutative rings.

Boundary of this module: affine tilde sheaves are actual objects, but a
global fan differential sheaf has not been glued. Ordinary Kahler forms on
a singular chart are not designated reflexive Zariski forms or the canonical
sheaf. No pole order of a rational differential and no canonical-divisor
formula is claimed; those need a further actual order construction.
-/

@[expose] public noncomputable section
open scoped TensorProduct
open Toric

namespace Toric.DifferentialStatements

/-- The coefficientwise Euler operator attached to an integral additive weight.

[source] CLS2011
[locator] Exercise 8.1.1(a), p.364, the Euler rule partial_u(chi^m)=<m,u>chi^m.
[relation] derived_weight_operator_and_ring_generalization
[source] Mathlib401d
[locator] Mathlib/Algebra/MonoidAlgebra/Module.lean, AddMonoidAlgebra.coeffLinearEquiv; Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean, Finsupp.linearCombination.
[relation] existing_definition_reuse
[status] definition
[scope] An actual k-linear endomorphism for any additive commutative monoid and any commutative coefficient ring. Its Leibniz law is proved in weightDerivation, rather than assumed here.
-/
def weightOperator (k : Type*) [CommRing k] {M : Type*} [AddCommMonoid M]
    (w : M →+ ℤ) : AddMonoidAlgebra k M →ₗ[k] AddMonoidAlgebra k M :=
  (Finsupp.linearCombination k (fun u : M => (w u : k) • chi (k := k) u)).comp
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

/-- The constructed Euler operator on an actual monomial with coefficient.

[source] CLS2011
[locator] Exercise 8.1.1(a), p.364.
[relation] auxiliary_coefficient_formula
[status] proved
[scope] A supporting formula obtained by unfolding the coefficient linear equivalence and linear combination; it does not establish the differential-basis target.
-/
@[simp] theorem weightOperator_single (k : Type*) [CommRing k]
    {M : Type*} [AddCommMonoid M] (w : M →+ ℤ) (u : M) (a : k) :
    weightOperator k w (AddMonoidAlgebra.single u a) =
      AddMonoidAlgebra.single u (a * (w u : k)) := by
  simp [weightOperator, chi]

/-- The Euler operator as a genuine derivation, with its product rule checked.

[source] CLS2011
[locator] Exercise 8.1.1(a), p.364.
[relation] derivation_implementation_and_ring_generalization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Derivation/Basic.lean, Derivation; Mathlib/Algebra/MonoidAlgebra/Defs.lean, AddMonoidAlgebra.induction_linear.
[relation] existing_definition_reuse
[status] definition
[scope] The constructor proves the unit and Leibniz laws by monoid-algebra induction. Neither a derivation nor a product-rule certificate is supplied as input.
-/
def weightDerivation (k : Type*) [CommRing k] {M : Type*} [AddCommMonoid M]
    (w : M →+ ℤ) : Derivation k (AddMonoidAlgebra k M) (AddMonoidAlgebra k M) where
  toLinearMap := weightOperator k w
  map_one_eq_zero' := by
    change weightOperator k w (AddMonoidAlgebra.single 0 1) = 0
    simp
  leibniz' a b := by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a₁ a₂ ha₁ ha₂ =>
      simp only [add_mul, map_add, ha₁, ha₂, add_smul, smul_add]
      abel
    | single u a =>
      induction b using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add b₁ b₂ hb₁ hb₂ =>
        simp only [mul_add, map_add, hb₁, hb₂, add_smul, smul_add]
        abel
      | single v b =>
        simp only [smul_eq_mul, AddMonoidAlgebra.single_mul_single,
          weightOperator_single, map_add, Int.cast_add]
        rw [add_comm v u, ← AddMonoidAlgebra.single_add]
        congr 1
        ring

/-- The actual map from Kahler differentials to the free coordinate module.

[source] CLS2011
[locator] Equation (8.1.1), p.358; equation (8.1.3), pp.358-359; Exercise 8.1.2(a), p.364.
[relation] coordinate_implementation_and_ring_generalization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, Derivation.liftKaehlerDifferential.
[relation] existing_definition_reuse
[status] definition
[scope] For a prescribed exponent map M -> Z^n, each coordinate is obtained by the universal property from the constructed Euler derivation. The map is defined without assuming it injective or bijective.
-/
def eulerComparison (k : Type*) [CommRing k] {M : Type*} [AddCommMonoid M]
    {n : ℕ} (v : M →+ Lattice n) :
    KaehlerDifferential k (AddMonoidAlgebra k M) →ₗ[AddMonoidAlgebra k M]
      (Fin n → AddMonoidAlgebra k M) :=
  LinearMap.pi (fun j => (weightDerivation k ((Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) j).comp v)).liftKaehlerDifferential)

/-- The Euler comparison sends d chi^u to its actual coordinate exponent vector.

[source] CLS2011
[locator] Equation (8.1.3), pp.358-359; Exercise 8.1.2(a), p.364.
[relation] auxiliary_generator_formula
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, Derivation.liftKaehlerDifferential_comp_D.
[relation] existing_theorem_reuse
[status] proved
[scope] This generator formula follows from the universal derivation lift and the already checked Euler rule. It is a supporting construction law.
-/
@[simp] theorem eulerComparison_D_chi (k : Type*) [CommRing k]
    {M : Type*} [AddCommMonoid M] {n : ℕ} (v : M →+ Lattice n) (u : M) (j : Fin n) :
    eulerComparison k v (KaehlerDifferential.D k _ (chi u)) j =
      (v u j : k) • chi (k := k) u := by
  simp [eulerComparison, Derivation.liftKaehlerDifferential_comp_D, weightDerivation,
    weightOperator, chi]

/-- The actual group algebra of the full character lattice.

[source] CLS2011
[locator] Section 8.1, The Torus, immediately before equation (8.1.1), p.358.
[relation] coordinate_algebra_implementation
[status] definition
[scope] Coordinates fix the character lattice to Z^n; arbitrary commutative coefficient rings are permitted.
-/
abbrev LaurentAlgebra (k : Type*) [CommRing k] (n : ℕ) :=
  AddMonoidAlgebra k (Lattice n)

/-- The universal Kahler differential module of the Laurent algebra.

[source] CLS2011
[locator] Section 8.1, The Torus, equation (8.1.1), p.358.
[relation] differential_module_implementation
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.
[relation] existing_definition_reuse
[status] definition
[scope] This is Mathlib KahlerDifferential, defined from the diagonal ideal modulo its square; it is not an abstract vector space declared to have the desired basis.
-/
abbrev LaurentDifferentials (k : Type*) [CommRing k] (n : ℕ) :=
  KaehlerDifferential k (LaurentAlgebra k n)

/-- The regular logarithmic differential chi^(-u) d chi^u on the torus.

[source] CLS2011
[locator] Equation (8.1.1) and its following paragraph, p.358; Exercise 8.1.1(c), p.364.
[relation] definition_implementation_and_ring_generalization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.D.
[relation] existing_definition_reuse
[status] definition
[scope] The inverse character is the actual Laurent monomial of exponent -u. This is a regular torus differential; no extension to the boundary or order of pole is asserted.
-/
def dlogCharacter (k : Type*) [CommRing k] {n : ℕ} (u : Lattice n) :
    LaurentDifferentials k n :=
  chi (k := k) (-u) • KaehlerDifferential.D k (LaurentAlgebra k n) (chi u)

/-- Logarithmic differentiation as an actual additive map from the lattice.

[source] CLS2011
[locator] Equation (8.1.1) and its logarithmic interpretation, p.358.
[relation] derived_additive_construction
[source] ToricBaseline20261106
[locator] Toric/Semigroup.lean, Toric.chi_add and Toric.chi_zero.
[relation] existing_theorem_reuse
[status] definition
[scope] The zero and addition laws are proved from the derivation product rule and chi^(u+v)=chi^u chi^v. The map remains meaningful in positive characteristic; injectivity over Z is not asserted.
-/
def dlogLatticeMap (k : Type*) [CommRing k] (n : ℕ) :
    Lattice n →+ LaurentDifferentials k n where
  toFun := dlogCharacter k
  map_zero' := by simp [dlogCharacter]
  map_add' u v := by
    simp only [dlogCharacter]
    rw [chi_add u v, Derivation.leibniz]
    simp only [smul_add, smul_smul, ← chi_add]
    rw [show -(u + v) + u = -v by abel, show -(u + v) + v = -u by abel]
    exact add_comm _ _

/-- The specified linear combination map for the coordinate logarithmic forms.

[source] CLS2011
[locator] Exercise 8.1.1(c), p.364; equation (8.1.1), p.358.
[relation] basis_candidate_implementation
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean, Fintype.linearCombination.
[relation] existing_definition_reuse
[status] definition
[scope] The source is the actual free rank-n Laurent module, and the image of its j-th coordinate is dlog chi^(e_j). Bijectivity is a separate unproved target.
-/
def dlogSpanMap (k : Type*) [CommRing k] (n : ℕ) :
    (Fin n → LaurentAlgebra k n) →ₗ[LaurentAlgebra k n] LaurentDifferentials k n :=
  Fintype.linearCombination (LaurentAlgebra k n)
    (fun j => dlogCharacter k (Toric.LatticeTorusStatements.coordinateVector j))

/-- An actual exterior product of prescribed logarithmic characters.

[source] CLS2011
[locator] Proposition 8.2.1, p.366; equation (8.1.1), p.358.
[relation] exterior_form_construction
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/ExteriorPower/Basic.lean, exteriorPower.ιMulti.
[relation] existing_definition_reuse
[status] definition
[scope] The form is constructed in the q-th exterior power of the actual Laurent differential module, including q=0; alternating or determinant identities are not inserted as data.
-/
def wedgeLogForm (k : Type*) [CommRing k] {n q : ℕ} (u : Fin q → Lattice n) :
    ⋀[LaurentAlgebra k n]^q (LaurentDifferentials k n) :=
  exteriorPower.ιMulti (LaurentAlgebra k n) q (fun j => dlogCharacter k (u j))

/-- The coordinate logarithmic top form on the torus.

[source] CLS2011
[locator] Equation (8.1.1), p.358; Exercise 8.1.1(c), p.364; Exercise 8.2.3, p.378, the displayed form on the torus of P^n.
[relation] derived_torus_top_form
[status] definition
[scope] The chosen ordering is Fin n. The book exercise on P^n motivates this formula, but this definition is only a torus form for the full lattice; no general-fan pole formula is claimed.
-/
def logVolumeForm (k : Type*) [CommRing k] (n : ℕ) :
    ⋀[LaurentAlgebra k n]^n (LaurentDifferentials k n) :=
  wedgeLogForm k Toric.LatticeTorusStatements.coordinateVector

/-- Multiplication by the specified logarithmic top form.

[source] CLS2011
[locator] Exercise 8.1.1(c), p.364; Proposition 8.2.1, p.366.
[relation] derived_top_exterior_construction
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Span/Basic.lean, LinearMap.toSpanSingleton.
[relation] existing_definition_reuse
[status] definition
[scope] An actual linear map from the Laurent algebra to its top differential exterior power. Its being an isomorphism is recorded separately, without assuming a chosen volume basis.
-/
def logVolumeSpanMap (k : Type*) [CommRing k] (n : ℕ) :
    LaurentAlgebra k n →ₗ[LaurentAlgebra k n]
      ⋀[LaurentAlgebra k n]^n (LaurentDifferentials k n) :=
  LinearMap.toSpanSingleton _ _ (logVolumeForm k n)

/-- The functorial map on actual Kahler differentials induced by an algebra map.

[source] CLS2011
[locator] Exercise 8.1.2(b), p.364, compatibility of local differential maps.
[relation] local_functorial_implementation
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.map; Mathlib/Algebra/Algebra/Tower.lean, IsScalarTower.of_algHom.
[relation] existing_definition_reuse
[status] definition
[scope] The scalar action is explicitly the action induced by the supplied algebra homomorphism. Restriction to k gives a stable linear-map signature; no arbitrary algebra structure on the target is used.
-/
def differentialMap {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) :
    KaehlerDifferential k A →ₗ[k] KaehlerDifferential k B := by
  letI : Algebra A B := φ.toRingHom.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algHom φ
  exact (KaehlerDifferential.map k k A B).restrictScalars k

/-- The specified tensor base-change comparison for Kahler differentials.

[source] CLS2011
[locator] Exercise 8.1.2(b), p.364; Proposition 1.3.16, p.43.
[relation] affine_comparison_implementation
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.mapBaseChange.
[relation] existing_definition_reuse
[status] definition
[scope] Constructed for every algebra homomorphism, with its induced algebra structure exposed in the result type. It need not be invertible for a general homomorphism.
-/
def differentialBaseChange {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) :
    letI : Algebra A B := φ.toRingHom.toAlgebra
    B ⊗[A] KaehlerDifferential k A →ₗ[B] KaehlerDifferential k B := by
  letI : Algebra A B := φ.toRingHom.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algHom φ
  exact KaehlerDifferential.mapBaseChange k A B

/-- The actual differential-localization equivalence from a generating affine semigroup.

[source] CLS2011
[locator] Section 8.1, The Torus, equation (8.1.1), p.358; Proposition 1.3.16, p.43.
[relation] derived_localization_bridge
[source] ToricBaseline20261106
[locator] Toric/Localization.lean, Toric.exists_conductor_direction and Toric.localization_away_character.
[relation] existing_theorem_reuse
[source] Mathlib401d
[locator] Mathlib/RingTheory/Etale/Kaehler.lean, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale; Algebra.FormallyEtale.of_isLocalization.
[relation] existing_equivalence_reuse
[status] definition
[scope] Input is the primitive group-generation condition GeneratesLattice. An existing conductor is chosen, the actual monomial embedding is proved a localization, and the pinned formally-etale differential theorem constructs the inverse. No differential-isomorphism hypothesis is an input.
-/
def torusDifferentialEquiv (k : Type*) [CommRing k] {n : ℕ}
    (S : AffineSemigroup n) (hS : GeneratesLattice S.toAddSubmonoid) :
    letI : Algebra (S.Algebra k) (LaurentAlgebra k n) :=
      (algebraMapOf (k := k) S.toAddSubmonoid.subtype).toRingHom.toAlgebra
    LaurentAlgebra k n ⊗[S.Algebra k] KaehlerDifferential k (S.Algebra k) ≃ₗ[LaurentAlgebra k n]
      LaurentDifferentials k n := by
  letI : Algebra (S.Algebra k) (LaurentAlgebra k n) :=
    (algebraMapOf (k := k) S.toAddSubmonoid.subtype).toRingHom.toAlgebra
  letI : IsScalarTower k (S.Algebra k) (LaurentAlgebra k n) :=
    IsScalarTower.of_algHom (algebraMapOf (k := k) S.toAddSubmonoid.subtype)
  let a := Classical.choose (exists_conductor_direction S hS)
  have ha := Classical.choose_spec (exists_conductor_direction S hS)
  haveI := localization_away_character (k := k) S a ha
  haveI := Algebra.FormallyEtale.of_isLocalization
    (Rₘ := LaurentAlgebra k n) (Submonoid.powers (chi (k := k) a))
  exact KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (S.Algebra k) (LaurentAlgebra k n)

open ConeMorphismStatements ConeFaceStatements OrbitConeStatements

/-- The actual integral-dual-semigroup algebra of an affine cone chart.

[source] CLS2011
[locator] Section 1.3, notation S_sigma=sigma-dual intersect M, p.35; equation (8.1.3), pp.358-359.
[relation] coordinate_algebra_implementation
[status] definition
[scope] This is the existing cone-coordinate algebra, with no scheme smoothness or normality built into its type.
-/
abbrev coneAlgebra (k : Type*) [CommRing k] {n : ℕ} (C : Cone n) :=
  AddMonoidAlgebra k (dualSemigroup C)

/-- The actual relative Kahler differential module of a cone algebra.

[source] CLS2011
[locator] Equation (8.1.3), pp.358-359; Exercise 8.1.2(a), p.364.
[relation] differential_module_implementation
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.
[relation] existing_definition_reuse
[status] definition
[scope] Ordinary Kahler differentials are used, including on singular charts. They are not silently identified with reflexive Zariski differentials.
-/
abbrev coneDifferentials (k : Type*) [CommRing k] {n : ℕ} (C : Cone n) :=
  KaehlerDifferential k (coneAlgebra k C)

/-- The actual affine Euler comparison for a dual cone semigroup.

[source] CLS2011
[locator] Equation (8.1.3), pp.358-359; Exercise 8.1.2(a), p.364.
[relation] coordinate_implementation_and_ring_generalization
[status] definition
[scope] Uses the actual exponent inclusion into Z^n. Injectivity is deliberately restricted to the smooth residue-sequence target, since ordinary Kahler differentials can have torsion on singular charts.
-/
def coneEulerComparison (k : Type*) [CommRing k] {n : ℕ} (C : Cone n) :
    coneDifferentials k C →ₗ[coneAlgebra k C] (Fin n → coneAlgebra k C) :=
  eulerComparison k (dualSemigroup C).subtype

/-- The actual primitive lattice generators of one-dimensional faces of the cone.

[source] CLS2011
[locator] Paragraph following equation (1.2.2), p.29; Section 8.1, equation (8.1.2), p.358.
[relation] ray_index_implementation
[status] definition
[scope] The index type is cut out by the existing primitive-vector and actual face predicates. Under the smooth-cone hypothesis it is finite; no unrelated list of proposed boundary components is supplied.
-/
abbrev PrimitiveConeRays {n : ℕ} (C : Cone n) :=
  {v : Lattice n // PrimitiveLatticeVector v ∧ IsRayFace (rayOf v) C}

/-- The actual monomial quotient used as a boundary residue module.

[source] CLS2011
[locator] Equation (8.1.4), p.359; Lemma 3.2.5, pp.118-119; Theorem 3.2.6(d), pp.119-121.
[relation] quotient_implementation_and_ring_generalization
[status] definition
[scope] Defined for every lattice vector. Its geometric residue interpretation is used only when that vector is the primitive generator of a cone face; the ideal is generated by characters outside the ray annihilator.
-/
abbrev rayResidueModule (k : Type*) [CommRing k] {n : ℕ} (C : Cone n)
    (v : Lattice n) :=
  coneAlgebra k C ⧸ orbitMonomialIdeal k C (rayOf v)

/-- The coordinate pairing followed by the actual monomial quotient.

[source] CLS2011
[locator] Equation (8.1.2), p.358; equation (8.1.4), p.359.
[relation] coordinate_residue_implementation
[status] definition
[scope] The formula is beta_v(a)=sum_j v_j a_j modulo the specified ideal. This is a map from the free logarithmic coordinate module, not a preassigned valuation or differential order.
-/
def rayResidueMap (k : Type*) [CommRing k] {n : ℕ} (C : Cone n) (v : Lattice n) :
    (Fin n → coneAlgebra k C) →ₗ[coneAlgebra k C] rayResidueModule k C v :=
  ∑ j : Fin n, (LinearMap.proj j).smulRight (v j : rayResidueModule k C v)

/-- The simultaneous residue map over all actual primitive cone rays.

[source] CLS2011
[locator] Equation (8.1.2), p.358; Theorem 8.1.1, p.359.
[relation] finite_affine_residue_implementation
[status] definition
[scope] The target is the dependent product of the constructed quotient modules. For a smooth rational cone the ray set is finite, so this is the finite direct sum occurring in the source exact sequence.
-/
def coneResidueMap (k : Type*) [CommRing k] {n : ℕ} (C : Cone n) :
    (Fin n → coneAlgebra k C) →ₗ[coneAlgebra k C]
      (∀ v : PrimitiveConeRays C, rayResidueModule k C v.val) :=
  LinearMap.pi (fun v => rayResidueMap k C v.val)

/-- The full affine residue exact sequence for a smooth lattice cone.

[source] CLS2011
[locator] Theorem 8.1.1 and its affine-chart proof, p.359; equations (8.1.2)-(8.1.4), pp.358-359.
[relation] affine_module_reformulation_and_ring_generalization
[status] statement
[scope] Requires the actual integral-basis-subset condition SmoothLatticeCone. The target asserts injectivity, equality of the specified image and kernel, and surjectivity for the actual Euler and residue maps. Valid over arbitrary commutative k because the smooth ray matrix is unimodular; no statement for singular cones or reflexive forms is included.
-/
def smoothResidueSequenceStatement (k : Type*) [CommRing k] {n : ℕ} (C : Cone n) : Prop :=
  SmoothLatticeCone C →
    Function.Injective (coneEulerComparison k C) ∧
    LinearMap.range (coneEulerComparison k C) = LinearMap.ker (coneResidueMap k C) ∧
    Function.Surjective (coneResidueMap k C)

open AlgebraicGeometry CategoryTheory
universe u

/-- The actual tilde sheaf of the affine Kahler differential module.

[source] CLS2011
[locator] Exercise 8.1.2(a)-(b), p.364; equation (8.1.3), pp.358-359.
[relation] affine_sheaf_implementation
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Modules/Tilde.lean, AlgebraicGeometry.tilde.
[relation] existing_definition_reuse
[status] definition
[scope] An actual sheaf of O-modules on the existing coneScheme, constructed by Mathlib tilde. This file does not construct a global fan differential sheaf or identify it with a separate general relative-differentials functor.
-/
def coneDifferentialSheaf (k : Type u) [CommRing k] {n : ℕ} {C : Cone n}
    (hC : RationalPolyhedral C) : (coneScheme k hC).Modules :=
  tilde (ModuleCat.of (coneAlgebra k C) (coneDifferentials k C))

/-- The actual sheaf morphism obtained from the affine Euler comparison.

[source] CLS2011
[locator] Equation (8.1.3), pp.358-359; Exercise 8.1.2(b), p.364.
[relation] affine_sheaf_map_implementation
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Modules/Tilde.lean, AlgebraicGeometry.tilde.map.
[relation] existing_definition_reuse
[status] definition
[scope] Functorially applies tilde to the prescribed module homomorphism. Global gluing and the identification of the target with a chosen global logarithmic sheaf remain separate tasks.
-/
def coneEulerSheafMap (k : Type u) [CommRing k] {n : ℕ} {C : Cone n}
    (hC : RationalPolyhedral C) :
    coneDifferentialSheaf k hC ⟶
      tilde (ModuleCat.of (coneAlgebra k C) (Fin n → coneAlgebra k C)) :=
  tilde.map (ModuleCat.ofHom (coneEulerComparison k C))

/-- The tilde sheaf of an actual exterior power of the affine differential module.

[source] CLS2011
[locator] Proposition 8.2.1, p.366; Section 8.2, canonical sheaf discussion, pp.365-366.
[relation] exterior_module_sheaf_implementation
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/ExteriorPower/Basic.lean, exteriorPower.ιMulti; Mathlib/AlgebraicGeometry/Modules/Tilde.lean, AlgebraicGeometry.tilde.
[relation] existing_definition_reuse
[status] definition
[scope] This is tilde of exterior power of ordinary Kahler differentials. On a singular chart it is not designated the canonical sheaf; the reflexive extension and canonical-order constructions are absent.
-/
def coneExteriorDifferentialSheaf (k : Type u) [CommRing k] {n : ℕ} {C : Cone n}
    (hC : RationalPolyhedral C) (q : ℕ) : (coneScheme k hC).Modules :=
  tilde (ModuleCat.of (coneAlgebra k C)
    (⋀[coneAlgebra k C]^q (coneDifferentials k C)))

/-- The specified Euler and logarithmic-span maps are mutual inverses.

[source] CLS2011
[locator] Equation (8.1.1) and the following logarithmic paragraph, p.358; Exercise 8.1.1(c), p.364.
[relation] coordinate_basis_reformulation_and_ring_generalization
[status] statement
[scope] Uses the two actual maps, not the existence of an unspecified module isomorphism. The coordinate version of M tensor_Z k[M] is the free module Fin n -> k[M]. The source complex-coefficient formula is generalized to any commutative ring.
-/
def laurentDifferentialBasisStatement (k : Type*) [CommRing k] (n : ℕ) : Prop :=
  Function.LeftInverse (eulerComparison k (AddMonoidHom.id (Lattice n))) (dlogSpanMap k n) ∧
    Function.RightInverse (eulerComparison k (AddMonoidHom.id (Lattice n))) (dlogSpanMap k n)

/-- Integral changes of character coordinates act on the top form by their determinant.

[source] CLS2011
[locator] Equation (8.1.1), p.358; Proposition 8.2.1, p.366.
[relation] derived_alternating_determinant_formula
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/ExteriorPower/Basic.lean, exteriorPower.ιMulti; Mathlib/LinearAlgebra/ExteriorPower/Basis.lean, Module.Basis.exteriorPower.
[relation] exterior_power_foundations
[status] statement
[scope] The determinant is taken over the actual Laurent algebra after the canonical integer cast. No invertibility assumption is needed for the equality; unimodular changes give the expected orientation unit.
-/
def logVolumeDeterminantStatement (k : Type*) [CommRing k] {n : ℕ}
    (v : Fin n → Lattice n) : Prop :=
  wedgeLogForm k v = (Matrix.det (fun i j => (v i j : LaurentAlgebra k n))) • logVolumeForm k n

/-- The actual tensor comparison attached to the prescribed face-algebra map.

[source] CLS2011
[locator] Proposition 1.3.16, p.43; Exercise 8.1.2(b), p.364.
[relation] face_differential_implementation
[source] Mathlib401d
[locator] Mathlib/RingTheory/Kaehler/Basic.lean, KaehlerDifferential.mapBaseChange.
[relation] existing_definition_reuse
[status] definition
[scope] Defined for every cone inclusion. Its tensor-product action is explicitly induced by faceAlgebraMap, so the later localization target concerns that exact map.
-/
def faceDifferentialBaseChange (k : Type*) [CommRing k] {n : ℕ} {F C : Cone n}
    (hFC : F ≤ C) :
    letI : Algebra (coneAlgebra k C) (coneAlgebra k F) := (faceAlgebraMap k hFC).toRingHom.toAlgebra
    coneAlgebra k F ⊗[coneAlgebra k C] coneDifferentials k C →ₗ[coneAlgebra k F]
      coneDifferentials k F :=
  differentialBaseChange (faceAlgebraMap k hFC)

/-- Differentials base-change isomorphically along an actual rational face chart.

[source] CLS2011
[locator] Proposition 1.3.16, p.43; Exercise 8.1.2(b), p.364.
[relation] derived_face_localization_and_ring_generalization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Etale/Kaehler.lean, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale and KaehlerDifferential.isLocalizedModule_map.
[relation] existing_localization_theorems
[status] statement
[scope] The primitive input is RationalPolyhedral C together with F.IsFaceOf C, not a supplied localization or differential-isomorphism proof. The algebra structure is fixed by the actual face inclusion; the integral exposed-face bridge remains an earlier target.
-/
def faceDifferentialLocalizationStatement (k : Type*) [CommRing k] {n : ℕ}
    {F C : Cone n} (hFC : F.IsFaceOf C) : Prop :=
  RationalPolyhedral C → Function.Bijective (faceDifferentialBaseChange k hFC.le)

/-- The explicit coordinate formula for differentiating an arbitrary Laurent character.

[source] CLS2011
[locator] Equation (8.1.1), p.358; Exercise 8.1.1(c), p.364.
[relation] coordinate_differential_formula_and_ring_generalization
[status] statement
[scope] All integer coefficients are cast into the actual Laurent algebra, so the formula retains its precise meaning in positive characteristic. The equality is in universal Kahler differentials.
-/
def laurentMonomialDifferentialStatement (k : Type*) [CommRing k] (n : ℕ) : Prop :=
  ∀ u : Lattice n,
    KaehlerDifferential.D k (LaurentAlgebra k n) (chi u) =
      ∑ j : Fin n, ((u j : LaurentAlgebra k n) * chi (k := k) u) •
        dlogCharacter k (LatticeTorusStatements.coordinateVector j)

/-- Logarithmic characters commute with the actual differential pullback.

[source] CLS2011
[locator] Equation (8.1.1), p.358; equation (1.1.1), p.11.
[relation] derived_functorial_logarithmic_formula
[status] statement
[scope] Here f is a map of character lattices and algebraMapOf f is the covariant ring map; the corresponding torus morphism has the opposite direction. The target concerns the actual universal-differential map.
-/
def dlogNaturalityStatement (k : Type*) [CommRing k] {m n : ℕ}
    (f : Lattice m →+ Lattice n) : Prop :=
  ∀ u : Lattice m,
    differentialMap (algebraMapOf (k := k) f) (dlogCharacter k u) = dlogCharacter k (f u)

/-- The actual Euler maps agree under the prescribed affine-chart restriction.

[source] CLS2011
[locator] Equation (8.1.3), pp.358-359; Exercise 8.1.2(b), p.364.
[relation] local_gluing_compatibility_and_ring_generalization
[status] statement
[scope] The equality is coordinatewise for every differential and every cone inclusion. No rationality is needed for this algebraic compatibility; rational faces are needed separately for geometric gluing.
-/
def faceEulerNaturalityStatement (k : Type*) [CommRing k] {n : ℕ}
    {F C : Cone n} (hFC : F ≤ C) : Prop :=
  ∀ (ω : coneDifferentials k C) (j : Fin n),
    coneEulerComparison k F (differentialMap (faceAlgebraMap k hFC) ω) j =
      faceAlgebraMap k hFC (coneEulerComparison k C ω j)

/-- The specified logarithmic top form freely generates the torus top differential module.

[source] CLS2011
[locator] Equation (8.1.1), p.358; Exercise 8.1.1(c), p.364; Proposition 8.2.1, p.366.
[relation] derived_top_exterior_basis
[status] statement
[scope] Bijectivity refers to multiplication by logVolumeForm itself. This is a torus trivialization only; it does not assert any pole divisor, boundary order, or canonical sheaf comparison on a fan.
-/
def logVolumeBasisStatement (k : Type*) [CommRing k] (n : ℕ) : Prop :=
  Function.Bijective (logVolumeSpanMap k n)

/-- The kernel of the actual Euler comparison is exactly monomial torsion.

[source] CLS2011
[locator] Equation (8.1.1), p.358; equation (8.1.3), pp.358-359.
[relation] derived_localization_kernel_formula
[source] ToricBaseline20261106
[locator] Toric/Localization.lean, Toric.localization_away_character and Toric.exists_conductor_direction.
[relation] existing_theorem_reuse
[source] Mathlib401d
[locator] Mathlib/Algebra/Module/LocalizedModule/Basic.lean, IsLocalizedModule.eq_zero_iff; Mathlib/RingTheory/Etale/Kaehler.lean, KaehlerDifferential.isLocalizedModule_map.
[relation] existing_localization_kernel_theorems
[status] statement
[scope] For an affine semigroup generating the full lattice, torus localization and the torus differential basis identify the kernel. The annihilator is required to be an actual monomial, not an unspecified zero divisor; arbitrary commutative coefficients are allowed because the monomial embedding is coefficientwise injective.
-/
def semigroupDifferentialTorsionStatement (k : Type*) [CommRing k] {n : ℕ}
    (S : AffineSemigroup n) : Prop :=
  GeneratesLattice S.toAddSubmonoid →
    ∀ ω : KaehlerDifferential k (S.Algebra k),
      eulerComparison k S.toAddSubmonoid.subtype ω = 0 ↔
        ∃ u : S, chi (k := k) u • ω = 0

/-- The constructed affine differential sheaf is quasicoherent.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Modules/Tilde.lean, the IsQuasicoherent instance for AlgebraicGeometry.tilde, following presentationTilde.
[relation] existing_instance_specialization
[status] proved
[scope] This is the existing tilde-quasicoherence instance applied to the actual module. It does not prove local freeness, smoothness, or a global canonical-sheaf identification.
-/
instance coneDifferentialSheaf_isQuasicoherent (k : Type u) [CommRing k]
    {n : ℕ} {C : Cone n} (hC : RationalPolyhedral C) :
    (coneDifferentialSheaf k hC).IsQuasicoherent :=
  inferInstanceAs ((tilde (R := CommRingCat.of (coneAlgebra k C))
    (ModuleCat.of (coneAlgebra k C) (coneDifferentials k C))).IsQuasicoherent)

end Toric.DifferentialStatements
