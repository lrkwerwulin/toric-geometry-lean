module
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Monodromy weight filtration: actual subspaces and induced quotient maps
This module constructs the finite kernel-image formula and actual associated
graded spaces. Relative cohomology and its geometric monodromy are not fabricated:
the final number is explicitly the linear-algebra part of Definition 6.9, and
is indexed as h^(p,n-q). No statement target is an axiom or a proved theorem.
-/
@[expose] public noncomputable section
namespace Toric.PrzyjalkowskiMonodromyStatements
open scoped BigOperators
universe u
variable {K : Type*} [Field K]
variable {V : Type u} [AddCommGroup V] [Module K V]
/-- Integer-indexed family of actual subspaces.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] definition; actual subspace, quotient, map or predicate.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
abbrev SubspaceFamily (K : Type*) [Field K] (V : Type u) [AddCommGroup V] [Module K V] :=
  ℤ → Submodule K V

/-- Increasing, separated and exhaustive bounded filtration.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] definition; actual subspace, quotient, map or predicate.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def IsFiniteIncreasing (W : SubspaceFamily K V) : Prop :=
  Monotone W ∧ (∃ a : ℤ, ∀ i ≤ a, W i = ⊥) ∧ (∃ b : ℤ, ∀ i ≥ b, W i = ⊤)

/-- The previous step viewed inside the current step.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] definition; actual subspace, quotient, map or predicate.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def previousStep (W : SubspaceFamily K V) (i : ℤ) : Submodule K (W i) :=
  (W (i-1)).comap (W i).subtype

/-- Actual associated graded quotient.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] definition; actual subspace, quotient, map or predicate.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
abbrev WeightGraded (W : SubspaceFamily K V) (i : ℤ) :=
  (W i) ⧸ previousStep W i

/-- The associated graded quotient projection.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] definition; actual subspace, quotient, map or predicate.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def gradedClass (W : SubspaceFamily K V) (i : ℤ) (x : W i) : WeightGraded W i :=
  Submodule.Quotient.mk x

/-- A concrete linear map sends one actual filtration step into another.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] definition; actual subspace, quotient, map or predicate.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def MapsStep (N : Module.End K V) (W : SubspaceFamily K V) (i j : ℤ) : Prop :=
  ∀ x ∈ W i, N x ∈ W j

/-- Actual induced power of N on quotient spaces with both descent hypotheses.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] definition; actual subspace, quotient, map or predicate.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def gradedPowerMap (N : Module.End K V) (W : SubspaceFamily K V) (ell : ℕ)
    (i j : ℤ) (hstep : MapsStep (N^ell) W i j)
    (hprevious : MapsStep (N^ell) W (i-1) (j-1)) :
    WeightGraded W i →ₗ[K] WeightGraded W j :=
  (previousStep W i).mapQ (previousStep W j) ((N^ell).restrict hstep)
    (fun x hx => hprevious x.val hx)

/-- The actual centered monodromy filtration axioms.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] definition; actual subspace, quotient, map or predicate.
[scope] Bijection is imposed on the induced N^ell map, not an unrelated isomorphism between abstract vector spaces.
-/
def IsMonodromyWeightFiltration (N : Module.End K V) (m : ℤ)
    (W : SubspaceFamily K V) : Prop :=
  IsFiniteIncreasing W ∧ (∀ i, MapsStep N W i (i-2)) ∧
    ∀ ell : ℕ, ∃ hstep : MapsStep (N^ell) W (m+ell) (m-ell),
      ∃ hprevious : MapsStep (N^ell) W (m+ell-1) (m-ell-1),
        Function.Bijective (gradedPowerMap N W ell (m+ell) (m-ell) hstep hprevious)

/-- Finite kernel-image construction of the weight filtration.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] definition; actual subspace, quotient, map or predicate.
[scope] Valid as a monodromy filtration when r>0 and N^r=0; these are separate explicit hypotheses in the comparison targets.
-/
def kernelImageWeightPiece (N : Module.End K V) (r : ℕ) (m i : ℤ) : Submodule K V :=
  ⨆ a : Fin r, ⨆ b : Fin r,
    if (a.val : ℤ) - (b.val : ℤ) ≤ i-m then
      LinearMap.ker (N^(a.val+1)) ⊓ LinearMap.range (N^b.val) else ⊥

/-- Dimension of the actual quotient, not a supplied numerical sequence.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] definition; actual subspace, quotient, map or predicate.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def gradedDimension (W : SubspaceFamily K V) (i : ℤ) : ℕ :=
  Module.finrank K (WeightGraded W i)

/-- Translation of filtration indices.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] definition; actual subspace, quotient, map or predicate.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def weightShift (W : SubspaceFamily K V) (d : ℤ) : SubspaceFamily K V :=
  fun i => W (i-d)

/-- Finite logarithm of a unipotent operator.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] definition; actual subspace, quotient, map or predicate.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def finiteMonodromyLog {H : Type u} [AddCommGroup H] [Module ℚ H]
    (T : Module.End ℚ H) (r : ℕ) : Module.End ℚ H :=
  ∑ j ∈ Finset.range r, ((-1 : ℚ)^j / (j+1 : ℕ)) • (T-1)^(j+1)

/-- Finite exponential of a nilpotent operator.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] definition; actual subspace, quotient, map or predicate.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def finiteMonodromyExp {H : Type u} [AddCommGroup H] [Module ℚ H]
    (N : Module.End ℚ H) (r : ℕ) : Module.End ℚ H :=
  ∑ j ∈ Finset.range r, (1 / (Nat.factorial j : ℚ)) • N^j

/-- The maximal nilpotency condition from Fano type.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Definition 6.8.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] definition; actual subspace, quotient, map or predicate.
[scope] This is the linear operator condition; n-a.natAbs is natural subtraction guarded by a.natAbs<=n.
-/
def HasFanoNilpotency (N : Module.End K V) (n : ℕ) (a : ℤ) : Prop :=
  a.natAbs ≤ n ∧ N^(n-a.natAbs) ≠ 0 ∧ N^(n-a.natAbs+1) = 0

/-- Linear-algebra expression for h^(p,n-q), with the paper's two branches.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Definition 6.9.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] definition; actual subspace, quotient, map or predicate.
[scope] H is an explicitly supplied graded rational vector space. This does not define geometric H(Y,Y_b), nor assert its finite dimensionality or the existence of monodromy.
-/
def hodgeNumberFromMonodromy (H : ℤ → Type u) [∀ a, AddCommGroup (H a)]
    [∀ a, Module ℚ (H a)] (N : ∀ a, Module.End ℚ (H a))
    (n : ℕ) (p q : ℤ) : ℕ :=
  let a := p-q
  let r := n-a.natAbs+1
  let m := (n : ℤ)-a.natAbs
  let k := if 0 ≤ a then 2*((n : ℤ)-p) else 2*((n : ℤ)-q)
  gradedDimension (kernelImageWeightPiece (N ((n : ℤ)+a)) r m) k

/-- The quotient map is induced by N^ell on representatives.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def gradedMapRepresentativeStatement (N : Module.End K V) (W : SubspaceFamily K V)
    (ell : ℕ) (i j : ℤ) (hs : MapsStep (N^ell) W i j)
    (hp : MapsStep (N^ell) W (i-1) (j-1)) (x : W i) : Prop :=
  gradedPowerMap N W ell i j hs hp (gradedClass W i x) =
    gradedClass W j ⟨(N^ell) x.val, hs x.val x.property⟩

/-- Independence of the quotient map from descent proofs.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def gradedMapProofIndependenceStatement (N : Module.End K V)
    (W : SubspaceFamily K V) (ell : ℕ) (i j : ℤ)
    (hs hs' : MapsStep (N^ell) W i j)
    (hp hp' : MapsStep (N^ell) W (i-1) (j-1)) : Prop :=
  gradedPowerMap N W ell i j hs hp = gradedPowerMap N W ell i j hs' hp'

/-- Monotonicity of the explicit finite formula.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def kernelImageMonotoneStatement (N : Module.End K V) (r : ℕ) (m : ℤ) : Prop :=
  Monotone (kernelImageWeightPiece N r m)

/-- Separatedness and exhaustiveness with a genuine positive nilpotency cutoff.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def kernelImageBoundedStatement (N : Module.End K V) (r : ℕ)
    (_hr : 0 < r) (_hN : N^r = 0) (m : ℤ) : Prop :=
  IsFiniteIncreasing (kernelImageWeightPiece N r m)

/-- N lowers the constructed filtration by two.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def kernelImageLowersTwoStatement (N : Module.End K V) (r : ℕ)
    (_hr : 0 < r) (_hN : N^r = 0) (m i : ℤ) : Prop :=
  MapsStep N (kernelImageWeightPiece N r m) i (i-2)

/-- Existence with a fully specified finite construction.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def kernelImageMonodromyStatement [FiniteDimensional K V]
    (N : Module.End K V) (r : ℕ) (_hr : 0 < r) (_hN : N^r = 0) (m : ℤ) : Prop :=
  IsMonodromyWeightFiltration N m (kernelImageWeightPiece N r m)

/-- Existence without choosing a Jordan basis.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def monodromyWeightExistsStatement [FiniteDimensional K V]
    (N : Module.End K V) (_hN : IsNilpotent N) (m : ℤ) : Prop :=
  ∃ W : SubspaceFamily K V, IsMonodromyWeightFiltration N m W

/-- Uniqueness of the actual subspace filtration.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def monodromyWeightUniqueStatement [FiniteDimensional K V]
    (N : Module.End K V) (_hN : IsNilpotent N) (m : ℤ)
    (W W' : SubspaceFamily K V) (_hW : IsMonodromyWeightFiltration N m W)
    (_hW' : IsMonodromyWeightFiltration N m W') : Prop := W = W'

/-- Independence from the sufficiently large nilpotency cutoff.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def kernelImageCutoffIndependentStatement [FiniteDimensional K V]
    (N : Module.End K V) (r s : ℕ) (_hr : 0 < r) (_hs : 0 < s)
    (_hNr : N^r = 0) (_hNs : N^s = 0) (m : ℤ) : Prop :=
  kernelImageWeightPiece N r m = kernelImageWeightPiece N s m

/-- Dependence on the chosen center is a shift.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def monodromyWeightShiftStatement (N : Module.End K V) (m d : ℤ)
    (W : SubspaceFamily K V) (_hW : IsMonodromyWeightFiltration N m W) : Prop :=
  IsMonodromyWeightFiltration N (m+d) (weightShift W d)

/-- Symmetry follows from the specified induced power isomorphisms.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def gradedDimensionSymmetryStatement [FiniteDimensional K V]
    (N : Module.End K V) (m : ℤ) (W : SubspaceFamily K V)
    (_hW : IsMonodromyWeightFiltration N m W) (ell : ℕ) : Prop :=
  gradedDimension W (m+ell) = gradedDimension W (m-ell)

/-- Every map commuting with N preserves the canonical filtration.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def weightFiltrationFunctorialStatement [FiniteDimensional K V]
    (N : Module.End K V) (m : ℤ) (W : SubspaceFamily K V)
    (_hW : IsMonodromyWeightFiltration N m W) (F : Module.End K V)
    (_hc : F.comp N = N.comp F) (i : ℤ) : Prop :=
  MapsStep F W i i

/-- The finite logarithm stabilizes once unipotence kills the tail.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def finiteLogCutoffIndependentStatement {H : Type u} [AddCommGroup H] [Module ℚ H]
    (T : Module.End ℚ H) (r s : ℕ) (_hr : (T-1)^r = 0) (_hs : (T-1)^s = 0) : Prop :=
  finiteMonodromyLog T r = finiteMonodromyLog T s

/-- Nilpotence of the finite logarithm.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def finiteLogNilpotentStatement {H : Type u} [AddCommGroup H] [Module ℚ H]
    (T : Module.End ℚ H) (r : ℕ) (_hr : 0 < r) (_hT : (T-1)^r = 0) : Prop :=
  (finiteMonodromyLog T r)^r = 0

/-- Exponential recovers the unipotent transformation.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def finiteExpLogStatement {H : Type u} [AddCommGroup H] [Module ℚ H]
    (T : Module.End ℚ H) (r : ℕ) (_hr : 0 < r) (_hT : (T-1)^r = 0) : Prop :=
  finiteMonodromyExp (finiteMonodromyLog T r) r = T

/-- Logarithm recovers the nilpotent endomorphism.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Section 6.1.2, preceding Definition 6.8 and Definition 6.9; Scholze Section 9, pp.307-308.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Finite-dimensional linear algebra only; geometric relative cohomology and geometric monodromy are separate constructions.
-/
def finiteLogExpStatement {H : Type u} [AddCommGroup H] [Module ℚ H]
    (N : Module.End ℚ H) (r : ℕ) (_hr : 0 < r) (_hN : N^r = 0) : Prop :=
  finiteMonodromyLog (finiteMonodromyExp N r) r = N

/-- The nonvanishing power condition excludes the zero cohomology group.

[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Definition 6.9, explicit consequence.
[relation] explicit_linear_algebra_construction_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] This flags the strength of the literal maximal-nilpotency convention rather than silently accepting zero groups.
-/
def fanoNilpotencyNontrivialStatement (N : Module.End K V) (n : ℕ) (a : ℤ)
    (_h : HasFanoNilpotency N n a) : Prop :=
  Nontrivial V

end Toric.PrzyjalkowskiMonodromyStatements
