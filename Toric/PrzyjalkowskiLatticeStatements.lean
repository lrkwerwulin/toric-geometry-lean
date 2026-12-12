module
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Integral lattices and actual discriminant forms
The rational ambient space, integral submodules, their duals and quotient groups
are actual mathlib objects. A quadratic map on a quotient takes its exact descent
statement as an argument. No classification theorem is an axiom. Fact 5.32 of
the review is used with the primitive-sublattice hypothesis in Nikulin 1.6.1.
-/
@[expose] public noncomputable section
namespace Toric.PrzyjalkowskiLatticeStatements
open LinearMap (BilinForm)
universe u v
variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable {W : Type v} [AddCommGroup W] [Module ℚ W]
/-- A finitely generated integral submodule spanning the rational ambient space.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def IsFullLattice (L : Submodule ℤ V) : Prop :=
  L.FG ∧ Submodule.span ℚ (L : Set V) = ⊤

/-- Integer-valued bilinear pairing.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def IsIntegralLattice (B : BilinForm ℚ V) (L : Submodule ℤ V) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, ∃ z : ℤ, B x y = z

/-- An integral lattice with every norm in twice the integers.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def IsEvenLattice (B : BilinForm ℚ V) (L : Submodule ℤ V) : Prop :=
  IsIntegralLattice B L ∧ ∀ x ∈ L, ∃ z : ℤ, B x x = 2 * z

/-- The actual dual integral submodule.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] No fullness, integrality or nondegeneracy is needed to form this submodule.
-/
def dualLattice (B : BilinForm ℚ V) (L : Submodule ℤ V) : Submodule ℤ V :=
  B.dualSubmodule L

/-- The preimage of L in its dual.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] This is L intersect L-dual without assuming the inclusion. Integrality yields L <= L-dual in a separate target.
-/
def latticeInsideDual (B : BilinForm ℚ V) (L : Submodule ℤ V) :
    Submodule ℤ (dualLattice B L) :=
  L.comap (dualLattice B L).subtype

/-- Actual quotient group, not an assigned finite abelian group.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
abbrev DiscriminantGroup (B : BilinForm ℚ V) (L : Submodule ℤ V) :=
  (dualLattice B L) ⧸ latticeInsideDual B L

/-- The quotient projection.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def discriminantClass (B : BilinForm ℚ V) (L : Submodule ℤ V)
    (x : dualLattice B L) : DiscriminantGroup B L :=
  Submodule.Quotient.mk x

/-- The subgroup 2Z in Q.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def evenIntegers : AddSubgroup ℚ := AddSubgroup.zmultiples (2 : ℚ)

/-- The actual additive quotient Q/2Z.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
abbrev DiscriminantValue := ℚ ⧸ evenIntegers

/-- The candidate discriminant value of a representative.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def normClass (B : BilinForm ℚ V) (L : Submodule ℤ V)
    (x : dualLattice B L) : DiscriminantValue :=
  QuotientAddGroup.mk (B x.val x.val)

/-- Exact quotient descent obligation.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] This obligation is asserted under symmetry and evenness by evenDiscriminantDescentStatement; it is never assumed globally.
-/
def discriminantDescentStatement (B : BilinForm ℚ V) (L : Submodule ℤ V) : Prop :=
  ∀ x y : dualLattice B L, discriminantClass B L x = discriminantClass B L y →
    normClass B L x = normClass B L y

/-- Quadratic value on the quotient with explicit descent proof.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def discriminantQuadraticForm (B : BilinForm ℚ V) (L : Submodule ℤ V)
    (h : discriminantDescentStatement B L) : DiscriminantGroup B L → DiscriminantValue :=
  Quotient.lift (normClass B L) (fun x y hxy => h x y (Quotient.sound hxy))

/-- Saturation of L inside M, the primitive embedding condition.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def IsPrimitiveIn (L M : Submodule ℤ V) : Prop :=
  L ≤ M ∧ ∀ (z : ℤ), z ≠ 0 → ∀ x ∈ M, z • x ∈ L → x ∈ L

/-- Unimodularity expressed as equality with the actual dual.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def IsUnimodular (B : BilinForm ℚ V) (L : Submodule ℤ V) : Prop :=
  L = dualLattice B L

/-- Gram matrix of a genuine integral basis.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def latticeGram {r : ℕ} (B : BilinForm ℚ V) (L : Submodule ℤ V)
    (b : Module.Basis (Fin r) ℤ L) : Matrix (Fin r) (Fin r) ℚ :=
  fun i j => B (b i).val (b j).val

/-- Signed Gram determinant; absolute value occurs only in group-order targets.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def latticeDeterminant {r : ℕ} (B : BilinForm ℚ V) (L : Submodule ℤ V)
    (b : Module.Basis (Fin r) ℤ L) : ℚ :=
  Matrix.det (latticeGram B L b)

/-- Real quadratic form obtained from the actual rational Gram matrix.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def realGramForm {r : ℕ} (B : BilinForm ℚ V) (L : Submodule ℤ V)
    (b : Module.Basis (Fin r) ℤ L) : QuadraticForm ℝ (Fin r → ℝ) :=
  Matrix.toQuadraticForm' (fun i j => (latticeGram B L b i j : ℝ))

/-- Positive and negative inertia indices, defined by maximal definite subspaces.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def latticeSignature {r : ℕ} (B : BilinForm ℚ V) (L : Submodule ℤ V)
    (b : Module.Basis (Fin r) ℤ L) : ℕ × ℕ :=
  (sigPos (realGramForm B L b), sigNeg (realGramForm B L b))

/-- Indefiniteness as positivity of both inertia indices.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def IsIndefinite {r : ℕ} (B : BilinForm ℚ V) (L : Submodule ℤ V)
    (b : Module.Basis (Fin r) ℤ L) : Prop :=
  0 < (latticeSignature B L b).1 ∧ 0 < (latticeSignature B L b).2

/-- Least number of generators of an abelian group.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] The sInf default on empty sets is harmless only after finite generation is established; attainment is a separate target.
-/
def generatorNumber (A : Type*) [AddCommGroup A] : ℕ :=
  sInf {r : ℕ | ∃ g : Fin r → A, Submodule.span ℤ (Set.range g) = ⊤}

/-- Isometry using an actual integral linear equivalence.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def LatticeIsometric (B : BilinForm ℚ V) (C : BilinForm ℚ W)
    (L : Submodule ℤ V) (M : Submodule ℤ W) : Prop :=
  ∃ e : L ≃ₗ[ℤ] M, ∀ x y : L, C (e x).val (e y).val = B x.val y.val

/-- Isomorphism of actual discriminant groups preserving the quadratic value.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def DiscriminantIsometric (B : BilinForm ℚ V) (C : BilinForm ℚ W)
    (L : Submodule ℤ V) (M : Submodule ℤ W)
    (hL : discriminantDescentStatement B L) (hM : discriminantDescentStatement C M) : Prop :=
  ∃ e : DiscriminantGroup B L ≃+ DiscriminantGroup C M,
    ∀ x, discriminantQuadraticForm C M hM (e x) = discriminantQuadraticForm B L hL x

/-- Intermediate even integral overlattice.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def IsEvenOverlattice (B : BilinForm ℚ V) (L M : Submodule ℤ V) : Prop :=
  L ≤ M ∧ M ≤ dualLattice B L ∧ IsEvenLattice B M

/-- Quadratic isotropy of a subgroup.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def IsIsotropicDiscriminantSubgroup (B : BilinForm ℚ V) (L : Submodule ℤ V)
    (h : discriminantDescentStatement B L) (G : AddSubgroup (DiscriminantGroup B L)) : Prop :=
  ∀ x ∈ G, discriminantQuadraticForm B L h x = 0

/-- Actual subgroup generated by residue classes of the intermediate lattice.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def overlatticeResidue (B : BilinForm ℚ V) (L M : Submodule ℤ V) :
    AddSubgroup (DiscriminantGroup B L) :=
  AddSubgroup.closure {a | ∃ x : dualLattice B L, x.val ∈ M ∧ discriminantClass B L x = a}

/-- Integral intersection with a rational subspace; automatically a primitive intersection.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def latticeInSubspace (L : Submodule ℤ V) (P : Submodule ℚ V) : Submodule ℤ P :=
  L.comap (P.subtype.restrictScalars ℤ)

/-- The actual restriction of the ambient pairing.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] definition; actual object or predicate.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def restrictedForm (B : BilinForm ℚ V) (P : Submodule ℚ V) : BilinForm ℚ P :=
  B.compl₁₂ P.subtype P.subtype

/-- Integrality is precisely inclusion in the dual.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def integralDualInclusionStatement (B : BilinForm ℚ V) (L : Submodule ℤ V) : Prop :=
  IsIntegralLattice B L ↔ L ≤ dualLattice B L

/-- Evenness and symmetry imply representative independence.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def evenDiscriminantDescentStatement (B : BilinForm ℚ V) (L : Submodule ℤ V)
    (_hB : B.IsSymm) (_hL : IsEvenLattice B L) : Prop :=
  discriminantDescentStatement B L

/-- Evaluation of the quotient construction on a representative.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def discriminantValueRepresentativeStatement (B : BilinForm ℚ V) (L : Submodule ℤ V)
    (h : discriminantDescentStatement B L) (x : dualLattice B L) : Prop :=
  discriminantQuadraticForm B L h (discriminantClass B L x) = normClass B L x

/-- Independence from the descent proof.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def discriminantProofIndependenceStatement (B : BilinForm ℚ V) (L : Submodule ℤ V)
    (h h' : discriminantDescentStatement B L) : Prop :=
  discriminantQuadraticForm B L h = discriminantQuadraticForm B L h'

/-- The dual of a full nondegenerate lattice is full.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def dualFullLatticeStatement [FiniteDimensional ℚ V] (B : BilinForm ℚ V)
    (_hB : B.Nondegenerate) (L : Submodule ℤ V) (_hL : IsFullLattice L) : Prop :=
  IsFullLattice (dualLattice B L)

/-- Double duality for full lattices.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def doubleDualStatement [FiniteDimensional ℚ V] (B : BilinForm ℚ V)
    (_hB : B.Nondegenerate) (_hS : B.IsSymm) (L : Submodule ℤ V)
    (_hL : IsFullLattice L) : Prop :=
  dualLattice B (dualLattice B L) = L

/-- Finiteness required for the discriminant group terminology.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def discriminantFiniteStatement [FiniteDimensional ℚ V] (B : BilinForm ℚ V)
    (_hB : B.Nondegenerate) (L : Submodule ℤ V)
    (_hL : IsFullLattice L) (_hI : IsIntegralLattice B L) : Prop :=
  Finite (DiscriminantGroup B L)

/-- The rational Gram matrix has integral entries.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def gramIntegralStatement {r : ℕ} (B : BilinForm ℚ V) (L : Submodule ℤ V)
    (_hI : IsIntegralLattice B L) (b : Module.Basis (Fin r) ℤ L) : Prop :=
  ∀ i j, ∃ z : ℤ, latticeGram B L b i j = z

/-- Nondegeneracy of a full Gram matrix.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def determinantNonzeroStatement [FiniteDimensional ℚ V] {r : ℕ}
    (B : BilinForm ℚ V) (_hB : B.Nondegenerate) (L : Submodule ℤ V)
    (_hL : IsFullLattice L) (b : Module.Basis (Fin r) ℤ L) : Prop :=
  latticeDeterminant B L b ≠ 0

/-- Signed determinant is unchanged by integral unimodular basis change.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def determinantBasisIndependentStatement {r s : ℕ}
    (B : BilinForm ℚ V) (L : Submodule ℤ V)
    (b : Module.Basis (Fin r) ℤ L) (c : Module.Basis (Fin s) ℤ L) : Prop :=
  latticeDeterminant B L b = latticeDeterminant B L c

/-- Real inertia is independent of the integral basis.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def signatureBasisIndependentStatement {r s : ℕ}
    (B : BilinForm ℚ V) (L : Submodule ℤ V)
    (b : Module.Basis (Fin r) ℤ L) (c : Module.Basis (Fin s) ℤ L) : Prop :=
  latticeSignature B L b = latticeSignature B L c

/-- Actual quotient order equals the absolute determinant.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def discriminantCardinalityStatement [FiniteDimensional ℚ V] {r : ℕ}
    (B : BilinForm ℚ V) (_hB : B.Nondegenerate) (L : Submodule ℤ V)
    (_hL : IsFullLattice L) (_hI : IsIntegralLattice B L)
    (b : Module.Basis (Fin r) ℤ L) : Prop :=
  (Nat.card (DiscriminantGroup B L) : ℚ) = |latticeDeterminant B L b|

/-- Attainment of the generator-number infimum for finite abelian groups.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def generatorNumberAttainedStatement (A : Type*) [AddCommGroup A] [Finite A] : Prop :=
  ∃ g : Fin (generatorNumber A) → A, Submodule.span ℤ (Set.range g) = ⊤

/-- Minimality of the actual generator number.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def generatorNumberMinimalStatement (A : Type*) [AddCommGroup A] [Finite A]
    (r : ℕ) (g : Fin r → A) (_hg : Submodule.span ℤ (Set.range g) = ⊤) : Prop :=
  generatorNumber A ≤ r

/-- Trivial discriminant group detects unimodularity.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Section 5.4.1, Facts 5.29-5.32; Nikulin Sections 1.1-1.4.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def unimodularDiscriminantStatement [FiniteDimensional ℚ V]
    (B : BilinForm ℚ V) (_hB : B.Nondegenerate) (L : Submodule ℤ V)
    (_hL : IsFullLattice L) (_hI : IsIntegralLattice B L) : Prop :=
  IsUnimodular B L ↔ Subsingleton (DiscriminantGroup B L)

/-- Index-squared determinant identity.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Fact 5.30; Nikulin Section 1.1.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite index is explicit; determinants retain their signs.
-/
def indexDeterminantStatement {r s : ℕ} (B : BilinForm ℚ V)
    (L M : Submodule ℤ V) (_hLM : L ≤ M)
    (b : Module.Basis (Fin r) ℤ L) (c : Module.Basis (Fin s) ℤ M)
    (_hfin : Finite (M ⧸ L.comap M.subtype)) : Prop :=
  (Nat.card (M ⧸ L.comap M.subtype) : ℚ)^2 * latticeDeterminant B M c =
    latticeDeterminant B L b

/-- The residue of an even overlattice is isotropic.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Fact 5.31; Nikulin Proposition 1.4.1.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-rank rational ambient space is required in the individual finiteness targets.
-/
def overlatticeIsotropicStatement (B : BilinForm ℚ V) (_hS : B.IsSymm)
    (L M : Submodule ℤ V) (h : discriminantDescentStatement B L)
    (_hM : IsEvenOverlattice B L M) : Prop :=
  IsIsotropicDiscriminantSubgroup B L h (overlatticeResidue B L M)

/-- Actual bijection between even overlattices and isotropic subgroups.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Fact 5.31; Nikulin Proposition 1.4.1.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] The equivalence is a target, not a supplied classification oracle.
-/
def overlatticeClassificationStatement [FiniteDimensional ℚ V]
    (B : BilinForm ℚ V) (_hB : B.Nondegenerate) (_hS : B.IsSymm)
    (L : Submodule ℤ V) (_hL : IsFullLattice L) (_hE : IsEvenLattice B L)
    (h : discriminantDescentStatement B L) : Prop :=
  ∃ e : {M : Submodule ℤ V // IsEvenOverlattice B L M} ≃
      {G : AddSubgroup (DiscriminantGroup B L) // IsIsotropicDiscriminantSubgroup B L h G},
    ∀ M, (e M).val = overlatticeResidue B L M.val

/-- The review's sufficient stable-range uniqueness criterion.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Fact 5.29; Nikulin Theorem 1.13.2 and Corollary 1.13.3.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Strict rank bound follows the review; this is not the sharpest boundary case in Nikulin.
-/
def indefiniteUniquenessStatement [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
    {r s : ℕ} (B : BilinForm ℚ V) (C : BilinForm ℚ W)
    (_hB : B.Nondegenerate) (_hC : C.Nondegenerate) (_hBS : B.IsSymm) (_hCS : C.IsSymm)
    (L : Submodule ℤ V) (M : Submodule ℤ W)
    (_hL : IsFullLattice L) (_hM : IsFullLattice M)
    (_hLE : IsEvenLattice B L) (_hME : IsEvenLattice C M)
    (b : Module.Basis (Fin r) ℤ L) (c : Module.Basis (Fin s) ℤ M)
    (h : discriminantDescentStatement B L) (h' : discriminantDescentStatement C M)
    (_hind : IsIndefinite B L b) (_hsig : latticeSignature B L b = latticeSignature C M c)
    (_hlen : generatorNumber (DiscriminantGroup B L) + 2 < r)
    (_hd : DiscriminantIsometric B C L M h h') : Prop :=
  LatticeIsometric B C L M

/-- Anti-isometry for primitive orthogonal complements in an even unimodular lattice.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Fact 5.32 with the missing primitivity restored; Nikulin Proposition 1.6.1.
[relation] actual_lattice_construction_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Uses L intersect a rational subspace, hence a primitive sublattice. The unqualified claim for arbitrary sublattices is false.
-/
def primitiveOrthogonalDiscriminantStatement [FiniteDimensional ℚ V]
    (B : BilinForm ℚ V) (_hB : B.Nondegenerate) (_hS : B.IsSymm)
    (L : Submodule ℤ V) (_hL : IsFullLattice L) (_hE : IsEvenLattice B L)
    (_hU : IsUnimodular B L) (P : Submodule ℚ V)
    (_hP : (restrictedForm B P).Nondegenerate)
    (hP : discriminantDescentStatement (restrictedForm B P) (latticeInSubspace L P))
    (hQ : discriminantDescentStatement (restrictedForm B (B.orthogonal P))
      (latticeInSubspace L (B.orthogonal P))) : Prop :=
  ∃ e : DiscriminantGroup (restrictedForm B P) (latticeInSubspace L P) ≃+
      DiscriminantGroup (restrictedForm B (B.orthogonal P))
        (latticeInSubspace L (B.orthogonal P)),
    ∀ x, discriminantQuadraticForm (restrictedForm B (B.orthogonal P))
      (latticeInSubspace L (B.orthogonal P)) hQ (e x) =
        -discriminantQuadraticForm (restrictedForm B P) (latticeInSubspace L P) hP x

/-- Orthogonal subgroup for the polar form of the actual discriminant quadratic form.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Fact 5.31; Nikulin Proposition 1.4.1 and its discriminant-form construction.
[relation] actual_orthogonal_quotient_and_descended_form
[status] definition; actual group, function or predicate.
[scope] The generated subgroup is constructed unconditionally. The exact membership criterion below is proved only under the specified even symmetric lattice hypotheses.
-/
def discriminantOrthogonal (B : BilinForm ℚ V) (L : Submodule ℤ V)
    (h : discriminantDescentStatement B L) (G : AddSubgroup (DiscriminantGroup B L)) :
    AddSubgroup (DiscriminantGroup B L) :=
  AddSubgroup.closure {x | ∀ g ∈ G,
    discriminantQuadraticForm B L h (x+g) =
      discriminantQuadraticForm B L h x + discriminantQuadraticForm B L h g}

/-- The subgroup construction has exactly the intended polar-orthogonality membership.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Fact 5.31; Nikulin Proposition 1.4.1 and its discriminant-form construction.
[relation] actual_orthogonal_quotient_and_descended_form
[status] statement; target proposition, no proof supplied.
[scope] Actual quotient groups and actual discriminant values; descent is an explicit named obligation.
-/
def discriminantOrthogonalMembershipStatement (B : BilinForm ℚ V)
    (_hS : B.IsSymm) (L : Submodule ℤ V) (_hE : IsEvenLattice B L)
    (h : discriminantDescentStatement B L) (G : AddSubgroup (DiscriminantGroup B L))
    (x : DiscriminantGroup B L) : Prop :=
  x ∈ discriminantOrthogonal B L h G ↔ ∀ g ∈ G,
    discriminantQuadraticForm B L h (x+g) =
      discriminantQuadraticForm B L h x + discriminantQuadraticForm B L h g

/-- An isotropic subgroup lies in its actual polar orthogonal.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Fact 5.31; Nikulin Proposition 1.4.1 and its discriminant-form construction.
[relation] actual_orthogonal_quotient_and_descended_form
[status] statement; target proposition, no proof supplied.
[scope] Actual quotient groups and actual discriminant values; descent is an explicit named obligation.
-/
def isotropicSubgroupOrthogonalInclusionStatement (B : BilinForm ℚ V)
    (_hS : B.IsSymm) (L : Submodule ℤ V) (_hE : IsEvenLattice B L)
    (h : discriminantDescentStatement B L) (G : AddSubgroup (DiscriminantGroup B L))
    (_hG : IsIsotropicDiscriminantSubgroup B L h G) : Prop :=
  G ≤ discriminantOrthogonal B L h G

/-- The actual quotient G-perp/(G intersect G-perp).

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Fact 5.31; Nikulin Proposition 1.4.1 and its discriminant-form construction.
[relation] actual_orthogonal_quotient_and_descended_form
[status] definition; actual group, function or predicate.
[scope] Under the isotropic inclusion target this is literally G-perp/G; no quotient of unrelated finite abelian groups is substituted.
-/
abbrev IsotropicDiscriminantQuotient (B : BilinForm ℚ V) (L : Submodule ℤ V)
    (h : discriminantDescentStatement B L) (G : AddSubgroup (DiscriminantGroup B L)) :=
  (discriminantOrthogonal B L h G) ⧸ G.comap (discriminantOrthogonal B L h G).subtype

/-- The actual orthogonal-quotient projection.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Fact 5.31; Nikulin Proposition 1.4.1 and its discriminant-form construction.
[relation] actual_orthogonal_quotient_and_descended_form
[status] definition; actual group, function or predicate.
[scope] Actual quotient groups and actual discriminant values; descent is an explicit named obligation.
-/
def isotropicDiscriminantClass (B : BilinForm ℚ V) (L : Submodule ℤ V)
    (h : discriminantDescentStatement B L) (G : AddSubgroup (DiscriminantGroup B L))
    (x : discriminantOrthogonal B L h G) : IsotropicDiscriminantQuotient B L h G :=
  QuotientAddGroup.mk x

/-- Exact descent condition for the quadratic value on G-perp/G.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Fact 5.31; Nikulin Proposition 1.4.1 and its discriminant-form construction.
[relation] actual_orthogonal_quotient_and_descended_form
[status] statement; target proposition, no proof supplied.
[scope] Actual quotient groups and actual discriminant values; descent is an explicit named obligation.
-/
def isotropicQuotientDescentStatement (B : BilinForm ℚ V) (L : Submodule ℤ V)
    (h : discriminantDescentStatement B L) (G : AddSubgroup (DiscriminantGroup B L)) : Prop :=
  ∀ x y : discriminantOrthogonal B L h G,
    isotropicDiscriminantClass B L h G x = isotropicDiscriminantClass B L h G y →
      discriminantQuadraticForm B L h x.val = discriminantQuadraticForm B L h y.val

/-- The genuinely descended discriminant value on the orthogonal quotient.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Fact 5.31; Nikulin Proposition 1.4.1 and its discriminant-form construction.
[relation] actual_orthogonal_quotient_and_descended_form
[status] definition; actual group, function or predicate.
[scope] Actual quotient groups and actual discriminant values; descent is an explicit named obligation.
-/
def isotropicQuotientForm (B : BilinForm ℚ V) (L : Submodule ℤ V)
    (h : discriminantDescentStatement B L) (G : AddSubgroup (DiscriminantGroup B L))
    (hG : isotropicQuotientDescentStatement B L h G) :
    IsotropicDiscriminantQuotient B L h G → DiscriminantValue :=
  Quotient.lift (fun x : discriminantOrthogonal B L h G =>
    discriminantQuadraticForm B L h x.val) (fun x y hxy => hG x y (Quotient.sound hxy))

/-- Isotropy provides exactly the required quadratic descent.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Fact 5.31; Nikulin Proposition 1.4.1 and its discriminant-form construction.
[relation] actual_orthogonal_quotient_and_descended_form
[status] statement; target proposition, no proof supplied.
[scope] Actual quotient groups and actual discriminant values; descent is an explicit named obligation.
-/
def isotropicDescentExistsStatement (B : BilinForm ℚ V) (_hS : B.IsSymm)
    (L : Submodule ℤ V) (_hE : IsEvenLattice B L)
    (h : discriminantDescentStatement B L) (G : AddSubgroup (DiscriminantGroup B L))
    (_hG : IsIsotropicDiscriminantSubgroup B L h G) : Prop :=
  isotropicQuotientDescentStatement B L h G

/-- Full discriminant-form comparison D(M) = G-perp/G with equality of quadratic values.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Fact 5.31; Nikulin Proposition 1.4.1 and its discriminant-form construction.
[relation] actual_orthogonal_quotient_and_descended_form
[status] statement; target proposition, no proof supplied.
[scope] The actual ambient and intermediate lattices determine every group and form. Only the specific descent proofs needed to construct the quotient forms occur as inputs; the isomorphism is the target.
-/
def overlatticeDiscriminantQuotientStatement [FiniteDimensional ℚ V]
    (B : BilinForm ℚ V) (_hB : B.Nondegenerate) (_hS : B.IsSymm)
    (L M : Submodule ℤ V) (_hL : IsFullLattice L) (_hE : IsEvenLattice B L)
    (_hM : IsEvenOverlattice B L M)
    (hL : discriminantDescentStatement B L) (hM : discriminantDescentStatement B M)
    (hG : isotropicQuotientDescentStatement B L hL (overlatticeResidue B L M)) : Prop :=
  ∃ e : DiscriminantGroup B M ≃+
      IsotropicDiscriminantQuotient B L hL (overlatticeResidue B L M),
    ∀ x, discriminantQuadraticForm B M hM x =
      isotropicQuotientForm B L hL (overlatticeResidue B L M) hG (e x)

/-- Intersection with a rational subspace is primitive in the ambient lattice.

[source] Przyjalkowski2018v2; Nikulin1980; Mathlib401d
[locator] Fact 5.31; Nikulin Proposition 1.4.1 and its discriminant-form construction.
[relation] actual_orthogonal_quotient_and_descended_form
[status] statement; target proposition, no proof supplied.
[scope] This supplies the precise primitivity mechanism used in the corrected Fact 5.32 formulation.
-/
def primitiveIntersectionStatement (L : Submodule ℤ V) (P : Submodule ℚ V) : Prop :=
  IsPrimitiveIn (L ⊓ P.restrictScalars ℤ) L

end Toric.PrzyjalkowskiLatticeStatements
