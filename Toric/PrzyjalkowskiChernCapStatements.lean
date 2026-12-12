module
public import Toric.PrzyjalkowskiChernChowStatements
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Actual first-Chern cap action on scheme cycles and Chow classes

Each point is replaced by the actual reduced induced scheme structure on its
closure, obtained from the actual vanishing ideal sheaf. The given line bundle
is pulled back to that scheme, represented by a genuine Cartier divisor, and
its divisor cycle is pushed forward. Extending this prescribed component
cycle by integer linearity gives the cap action on cycles. Its exact grading
and rational-equivalence descent theorems are stated; supplying those proofs
gives the actual Chow homomorphism and its iterates.

The component data contains only proofs about these fixed constructions.
It contains no substitute cycle, arbitrary linear operator or assigned number.
We restrict to quasi-compact finite-type complex schemes so that the cycle
sum is finite. No Deligne--Mumford stack Chow theory or VFC is asserted.
-/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace Toric.PrzyjalkowskiChernCapStatements
open PrzyjalkowskiChowStatements PrzyjalkowskiLineBundleStatements
open PrzyjalkowskiPsiClassStatements PrzyjalkowskiStableMapStatements
open PrzyjalkowskiStableMapFamilyStatements PrzyjalkowskiChernChowStatements
open CartierDivisorStatements CartierSheafStatements CartierWeilStatements
open PrincipalDivisorStatements

/-- The actual radical ideal sheaf defining the closure of a point.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Mathlib Scheme.IdealSheafData.vanishingIdeal; Stacks reduced induced closed subscheme
[relation] actual_chern_cap_construction
[status] definition
[scope] Actual scheme-theoretic cap action; stack descent, virtual cycles and Gromov--Witten invariants are separate dependencies.
-/
def pointClosureIdeal (X : Scheme.{0}) (x : X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure ({x} : Set X), isClosed_closure⟩

/-- The actual reduced closed scheme supported on the closure of a point.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks Definitions 42.25.1 (02SO) and 42.24.1; AxiomStacks ChernComponent/ClassRule
[relation] actual_chern_cap_construction
[status] definition
[scope] Actual scheme-theoretic cap action; stack descent, virtual cycles and Gromov--Witten invariants are separate dependencies.
-/
def pointClosureScheme (X : Scheme.{0}) (x : X) : Scheme.{0} :=
  (pointClosureIdeal X x).subscheme

/-- The actual closed immersion from the point closure.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks Definitions 42.25.1 (02SO) and 42.24.1; AxiomStacks ChernComponent/ClassRule
[relation] actual_chern_cap_construction
[status] definition
[scope] Actual scheme-theoretic cap action; stack descent, virtual cycles and Gromov--Witten invariants are separate dependencies.
-/
def pointClosureInclusion (X : Scheme.{0}) (x : X) : pointClosureScheme X x ⟶ X :=
  (pointClosureIdeal X x).subschemeι

/-- The prescribed inclusion is a closed immersion.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks Definitions 42.25.1 (02SO) and 42.24.1; AxiomStacks ChernComponent/ClassRule
[relation] actual_chern_cap_construction
[status] proved construction
[scope] Actual scheme-theoretic cap action; stack descent, virtual cycles and Gromov--Witten invariants are separate dependencies.
-/
instance pointClosureClosedImmersion (X : Scheme.{0}) (x : X) :
    IsClosedImmersion (pointClosureInclusion X x) :=
  inferInstanceAs (IsClosedImmersion (pointClosureIdeal X x).subschemeι)

/-- The constructed point closure is an integral locally Noetherian scheme.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks Definitions 42.25.1 (02SO) and 42.24.1; AxiomStacks ChernComponent/ClassRule
[relation] actual_chern_cap_construction
[status] statement; proposition defined, no proof supplied.
[scope] Actual scheme-theoretic cap action; stack descent, virtual cycles and Gromov--Witten invariants are separate dependencies.
-/
def pointClosureGeometryStatement (X : Scheme.{0}) [IsLocallyNoetherian X] (x : X) : Prop :=
  IsIntegral (pointClosureScheme X x) ∧ IsLocallyNoetherian (pointClosureScheme X x)

/-- The constructed point closure has the prescribed underlying closed set.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks Definitions 42.25.1 (02SO) and 42.24.1; AxiomStacks ChernComponent/ClassRule
[relation] actual_chern_cap_construction
[status] statement; proposition defined, no proof supplied.
[scope] Actual scheme-theoretic cap action; stack descent, virtual cycles and Gromov--Witten invariants are separate dependencies.
-/
def pointClosureSupportStatement (X : Scheme.{0}) (x : X) : Prop :=
  Set.range (pointClosureInclusion X x) = closure ({x} : Set X)

/-- The exact geometric proof obligations for the component-cycle construction.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks Definitions 42.25.1 (02SO) and 42.24.1; AxiomStacks ChernComponent/ClassRule
[relation] actual_chern_cap_construction
[status] definition
[scope] Every field is a fixed geometric proposition about the computed reduced closure, pullback sheaf and actual orders. No cycle-valued or number-valued field occurs.
-/
structure ChernComponentData (X : Scheme.{0}) (L : LineBundle X) : Prop where
  integral : ∀ x, IsIntegral (pointClosureScheme X x)
  noetherian : ∀ x, IsLocallyNoetherian (pointClosureScheme X x)
  pullback_rank : ∀ x, lineBundlePullbackRankOneStatement (pointClosureInclusion X x) L
  representation : ∀ x, letI := integral x
    lineBundleCartierRepresentationStatement (pointClosureScheme X x)
      (lineBundlePullback (pointClosureInclusion X x) L (pullback_rank x))
  local_finite : ∀ x, letI := integral x; letI := noetherian x
    ∀ f : (pointClosureScheme X x).functionFieldˣ, LocallyFiniteSupport (orderFunction f)

/-- The component construction is available for every actual line bundle.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks Definitions 42.25.1 (02SO) and 42.24.1; AxiomStacks ChernComponent/ClassRule
[relation] actual_chern_cap_construction
[status] statement; proposition defined, no proof supplied.
[scope] Actual scheme-theoretic cap action; stack descent, virtual cycles and Gromov--Witten invariants are separate dependencies.
-/
def chernComponentDataExistsStatement (X : Scheme.{0}) [IsLocallyNoetherian X]
    (L : LineBundle X) : Prop := ChernComponentData X L

/-- The actual first-Chern component cycle pushed into the ambient scheme.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks Definitions 42.25.1 (02SO) and 42.24.1; AxiomStacks ChernComponent/ClassRule
[relation] actual_chern_cap_construction
[status] definition
[scope] The computed divisor represents the actual restricted line bundle; its actual orders determine the pushed cycle.
-/
def firstChernComponentCycle (X : Scheme.{0}) (L : LineBundle X)
    (D : ChernComponentData X L) (x : X) : AlgebraicCycle X ℤ :=
  letI := D.integral x
  letI := D.noetherian x
  let Lx := lineBundlePullback (pointClosureInclusion X x) L (D.pullback_rank x)
  let E := lineBundleCartierRepresentative (pointClosureScheme X x) Lx (D.representation x)
  cyclePushforward (pointClosureInclusion X x)
    (cartierCycle (pointClosureScheme X x) E
      (cartierCoefficient_locallyFinite_of_principal (pointClosureScheme X x) (D.local_finite x) E))

/-- Quasi-compactness turns an actual cycle into its finite coefficient function.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks Definitions 42.25.1 (02SO) and 42.24.1; AxiomStacks ChernComponent/ClassRule
[relation] actual_chern_cap_construction
[status] proved construction
[scope] The Finsupp support is the finite support of the actual cycle, not a selected truncation.
-/
def cycleToFinsupp (X : Scheme.{0}) [CompactSpace X] : AlgebraicCycle X ℤ →+ (X →₀ ℤ) := by
  classical
  exact {
    toFun := fun z => ⟨z.finite_support.toFinset, z, by intro x; simp⟩
    map_zero' := by ext x; rfl
    map_add' := by intro a b; ext x; rfl }

/-- The actual additive extension of the prescribed component-cycle construction.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks Definitions 42.25.1 (02SO) and 42.24.1; AxiomStacks ChernComponent/ClassRule
[relation] actual_chern_cap_construction
[status] definition
[scope] Every component coefficient is extended by integer linearity; no operator is accepted as input.
-/
def firstChernCycleHom (X : Scheme.{0}) [CompactSpace X] (L : LineBundle X)
    (D : ChernComponentData X L) : AlgebraicCycle X ℤ →+ AlgebraicCycle X ℤ :=
  (Finsupp.liftAddHom (fun x => zmultiplesHom (AlgebraicCycle X ℤ)
    (firstChernComponentCycle X L D x))).comp (cycleToFinsupp X)

/-- Capping lowers dimension by one for the actual constructed cycle.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks Definitions 42.25.1 (02SO) and 42.24.1; AxiomStacks ChernComponent/ClassRule
[relation] actual_chern_cap_construction
[status] statement; proposition defined, no proof supplied.
[scope] Interpreted for schemes of finite type over C. This is the exact membership assertion needed by the next construction.
-/
def firstChernCapDimensionStatement (X : Scheme.{0}) [CompactSpace X]
    (L : LineBundle X) (D : ChernComponentData X L) (k : ℕ) : Prop :=
  ∀ z : CycleGroup X (k + 1), firstChernCycleHom X L D z ∈ cyclesOfDimension X k

/-- The actual dimension-graded first-Chern action on cycles.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks Definitions 42.25.1 (02SO) and 42.24.1; AxiomStacks ChernComponent/ClassRule
[relation] actual_chern_cap_construction
[status] definition
[scope] Actual scheme-theoretic cap action; stack descent, virtual cycles and Gromov--Witten invariants are separate dependencies.
-/
def firstChernGradedCycleHom (X : Scheme.{0}) [CompactSpace X]
    (L : LineBundle X) (D : ChernComponentData X L) (k : ℕ)
    (hDim : firstChernCapDimensionStatement X L D k) : CycleGroup X (k + 1) →+ CycleGroup X k where
  toFun z := ⟨firstChernCycleHom X L D z, hDim z⟩
  map_zero' := Subtype.ext (map_zero (firstChernCycleHom X L D))
  map_add' z w := Subtype.ext (map_add (firstChernCycleHom X L D) (z : AlgebraicCycle X ℤ) (w : AlgebraicCycle X ℤ))

/-- The actual Chow class of the computed Chern cap cycle.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks Definitions 42.25.1 (02SO) and 42.24.1; AxiomStacks ChernComponent/ClassRule
[relation] actual_chern_cap_construction
[status] definition
[scope] Actual scheme-theoretic cap action; stack descent, virtual cycles and Gromov--Witten invariants are separate dependencies.
-/
def firstChernCapOnCycles (X : Scheme.{0}) [CompactSpace X]
    (L : LineBundle X) (D : ChernComponentData X L) (k : ℕ)
    (hDim : firstChernCapDimensionStatement X L D k) : CycleGroup X (k + 1) →+ ChowGroup X k :=
  (cycleClass X k).comp (firstChernGradedCycleHom X L D k hDim)

/-- The actual cap construction kills rational relations in the source.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks Lemma 42.28.2 (02TG), capping with c1 factors through rational equivalence
[relation] actual_chern_cap_construction
[status] statement; proposition defined, no proof supplied.
[scope] Actual scheme-theoretic cap action; stack descent, virtual cycles and Gromov--Witten invariants are separate dependencies.
-/
def firstChernCapDescentStatement (X : Scheme.{0}) [CompactSpace X]
    (L : LineBundle X) (D : ChernComponentData X L) (k : ℕ)
    (hDim : firstChernCapDimensionStatement X L D k) : Prop :=
  rationalRelations X (k + 1) ≤ (firstChernCapOnCycles X L D k hDim).ker

/-- The actual first-Chern cap homomorphism on the constructed Chow groups.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks Definitions 42.25.1 (02SO) and 42.24.1; AxiomStacks ChernComponent/ClassRule
[relation] actual_chern_cap_construction
[status] definition
[scope] Quotient descent of the fixed geometric cap construction; the only extra input is its exact kernel-containment theorem.
-/
def firstChernCapChow (X : Scheme.{0}) [CompactSpace X]
    (L : LineBundle X) (D : ChernComponentData X L) (k : ℕ)
    (hDim : firstChernCapDimensionStatement X L D k)
    (hDesc : firstChernCapDescentStatement X L D k hDim) : ChowGroup X (k + 1) →+ ChowGroup X k :=
  QuotientAddGroup.lift (rationalRelations X (k + 1))
    (firstChernCapOnCycles X L D k hDim) hDesc

/-- Every actual cycle evaluates to its prescribed cap cycle class.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks Definitions 42.25.1 (02SO) and 42.24.1; AxiomStacks ChernComponent/ClassRule
[relation] actual_chern_cap_construction
[status] statement; proposition defined, no proof supplied.
[scope] Actual scheme-theoretic cap action; stack descent, virtual cycles and Gromov--Witten invariants are separate dependencies.
-/
def firstChernCapChowEvaluationStatement (X : Scheme.{0}) [CompactSpace X]
    (L : LineBundle X) (D : ChernComponentData X L) (k : ℕ)
    (hDim : firstChernCapDimensionStatement X L D k)
    (hDesc : firstChernCapDescentStatement X L D k hDim) (z : CycleGroup X (k + 1)) : Prop :=
  firstChernCapChow X L D k hDim hDesc (cycleClass X (k + 1) z) =
    firstChernCapOnCycles X L D k hDim z

/-- The dimension and rational-equivalence theorems hold over the complex field.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks Definitions 42.25.1 (02SO) and 42.24.1; AxiomStacks ChernComponent/ClassRule
[relation] actual_chern_cap_construction
[status] statement; proposition defined, no proof supplied.
[scope] Actual scheme-theoretic cap action; stack descent, virtual cycles and Gromov--Witten invariants are separate dependencies.
-/
def firstChernCapWellDefinedStatement (X : Scheme.{0}) [CompactSpace X]
    (s : X ⟶ complexBase) [LocallyOfFiniteType s]
    (L : LineBundle X) (D : ChernComponentData X L) (k : ℕ) : Prop :=
  ∃ hDim : firstChernCapDimensionStatement X L D k,
    firstChernCapDescentStatement X L D k hDim

/-- Actual iterates of the constructed first-Chern cap homomorphism.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks Definitions 42.25.1 (02SO) and 42.24.1; AxiomStacks ChernComponent/ClassRule
[relation] actual_chern_cap_construction
[status] definition
[scope] This is composition of the actual quotient homomorphisms. It is not a formal symbol psi^a or an assumed class operator.
-/
def firstChernCapPower (X : Scheme.{0}) [CompactSpace X]
    (L : LineBundle X) (D : ChernComponentData X L)
    (hDim : ∀ k, firstChernCapDimensionStatement X L D k)
    (hDesc : ∀ k, firstChernCapDescentStatement X L D k (hDim k)) :
    (a k : ℕ) → ChowGroup X (k + a) →+ ChowGroup X k
  | 0, k => AddMonoidHom.id _
  | a + 1, k => (firstChernCapPower X L D hDim hDesc a k).comp
      (firstChernCapChow X L D (k + a) (hDim (k + a)) (hDesc (k + a)))

/-- The actual iterated cotangent-line action on a test-family Chow group.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks Definitions 42.25.1 (02SO) and 42.24.1; AxiomStacks ChernComponent/ClassRule
[relation] actual_chern_cap_construction
[status] definition
[scope] An actual psi^a cap operation on the scheme test base. Moduli-stack Chow descent and virtual integration are not asserted.
-/
def familyPsiCapPower {Y : Scheme.{0}} {sY : Y ⟶ complexBase} {n : ℕ}
    (F : MarkedMapFamily sY n) [CompactSpace F.base] (i : Fin n)
    (h : IsLocallyRankOne F.base (familyCotangentSheaf F i))
    (D : ChernComponentData F.base (familyPsiLineBundle F i h))
    (hDim : ∀ k, firstChernCapDimensionStatement F.base (familyPsiLineBundle F i h) D k)
    (hDesc : ∀ k, firstChernCapDescentStatement F.base (familyPsiLineBundle F i h) D k (hDim k))
    (a k : ℕ) : ChowGroup F.base (k + a) →+ ChowGroup F.base k :=
  firstChernCapPower F.base (familyPsiLineBundle F i h) D hDim hDesc a k

/-- The top cotangent-line intersection number on a proper actual test-family base.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks Definitions 42.25.1 (02SO) and 42.24.1; AxiomStacks ChernComponent/ClassRule
[relation] actual_chern_cap_construction
[status] definition
[scope] This integrates a constructed ordinary Chern cap class against an actual scheme fundamental cycle. It is explicitly not a Gromov--Witten number.
-/
def familyPsiTopIntersectionNumber {Y : Scheme.{0}} {sY : Y ⟶ complexBase} {n : ℕ}
    (F : MarkedMapFamily sY n) [NoetherianSpace F.base]
    [IsProper F.baseStructure] (i : Fin n)
    (h : IsLocallyRankOne F.base (familyCotangentSheaf F i))
    (D : ChernComponentData F.base (familyPsiLineBundle F i h))
    (a : ℕ) (hFund : fundamentalCycle F.base ∈ cyclesOfDimension F.base a)
    (hDegree : degreeDescendsStatement F.baseStructure)
    (hDim : ∀ k, firstChernCapDimensionStatement F.base (familyPsiLineBundle F i h) D k)
    (hDesc : ∀ k, firstChernCapDescentStatement F.base (familyPsiLineBundle F i h) D k (hDim k)) : ℤ :=
  chowZeroDegree F.baseStructure hDegree
    (familyPsiCapPower F i h D hDim hDesc a 0
      (by simpa only [Nat.zero_add] using fundamentalChowClass F.base a hFund))

/-- Isomorphic actual line bundles induce the same constructed Chow operation.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks 42.25 and 42.28 (02TG), intersecting with invertible sheaves and commuting Chern operations
[relation] actual_chern_cap_construction
[status] statement; proposition defined, no proof supplied.
[scope] Actual scheme-level Chern cap operators and Chow classes. No stack virtual intersection is asserted.
-/
def firstChernCapIsoInvariantStatement (X : Scheme.{0}) [CompactSpace X]
    (s : X ⟶ complexBase) [LocallyOfFiniteType s]
    (L M : LineBundle X) (DL : ChernComponentData X L) (DM : ChernComponentData X M)
    (k : ℕ) (hL : firstChernCapDimensionStatement X L DL k)
    (hM : firstChernCapDimensionStatement X M DM k)
    (dL : firstChernCapDescentStatement X L DL k hL)
    (dM : firstChernCapDescentStatement X M DM k hM)
    (_e : Nonempty (L.sheaf ≅ M.sheaf)) : Prop :=
  firstChernCapChow X L DL k hL dL = firstChernCapChow X M DM k hM dM

/-- The two actual first-Chern cap operations commute on the Chow quotient.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks 42.25 and 42.28 (02TG), intersecting with invertible sheaves and commuting Chern operations
[relation] actual_chern_cap_construction
[status] statement; proposition defined, no proof supplied.
[scope] Actual scheme-level Chern cap operators and Chow classes. No stack virtual intersection is asserted.
-/
def firstChernCapCommuteStatement (X : Scheme.{0}) [CompactSpace X]
    (s : X ⟶ complexBase) [LocallyOfFiniteType s]
    (L M : LineBundle X) (DL : ChernComponentData X L) (DM : ChernComponentData X M)
    (hL : ∀ k, firstChernCapDimensionStatement X L DL k)
    (hM : ∀ k, firstChernCapDimensionStatement X M DM k)
    (dL : ∀ k, firstChernCapDescentStatement X L DL k (hL k))
    (dM : ∀ k, firstChernCapDescentStatement X M DM k (hM k)) (k : ℕ) : Prop :=
  (firstChernCapChow X L DL k (hL k) (dL k)).comp
    (firstChernCapChow X M DM (k + 1) (hM (k + 1)) (dM (k + 1))) =
  (firstChernCapChow X M DM k (hM k) (dM k)).comp
    (firstChernCapChow X L DL (k + 1) (hL (k + 1)) (dL (k + 1)))

/-- The actual mixed cap operation for a finite list of line bundles.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks 42.25 and 42.28 (02TG), intersecting with invertible sheaves and commuting Chern operations
[relation] actual_chern_cap_construction
[status] definition
[scope] Every step is a computed divisor cap operator; repeated indices give genuine iterated powers.
-/
def mixedFirstChernCap (X : Scheme.{0}) [CompactSpace X] {r : ℕ}
    (L : Fin r → LineBundle X) (D : ∀ i, ChernComponentData X (L i))
    (hDim : ∀ i k, firstChernCapDimensionStatement X (L i) (D i) k)
    (hDesc : ∀ i k, firstChernCapDescentStatement X (L i) (D i) k (hDim i k)) :
    (indices : List (Fin r)) → (k : ℕ) → ChowGroup X (k + indices.length) →+ ChowGroup X k
  | [], _ => AddMonoidHom.id _
  | i :: rest, k => (mixedFirstChernCap X L D hDim hDesc rest k).comp
      (firstChernCapChow X (L i) (D i) (k + rest.length)
        (hDim i (k + rest.length)) (hDesc i (k + rest.length)))

/-- Permuting the sequence does not change the actual mixed cap operation.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks 42.25 and 42.28 (02TG), intersecting with invertible sheaves and commuting Chern operations
[relation] actual_chern_cap_construction
[status] statement; proposition defined, no proof supplied.
[scope] Heterogeneous equality transports only the equal list lengths in the source Chow grading. Both homomorphisms are explicitly constructed.
-/
def mixedFirstChernCapPermutationStatement (X : Scheme.{0}) [CompactSpace X] {r : ℕ}
    (s : X ⟶ complexBase) [LocallyOfFiniteType s]
    (L : Fin r → LineBundle X) (D : ∀ i, ChernComponentData X (L i))
    (hDim : ∀ i k, firstChernCapDimensionStatement X (L i) (D i) k)
    (hDesc : ∀ i k, firstChernCapDescentStatement X (L i) (D i) k (hDim i k))
    (indices indices' : List (Fin r)) (_h : indices.Perm indices') (k : ℕ) : Prop :=
  HEq (mixedFirstChernCap X L D hDim hDesc indices k)
    (mixedFirstChernCap X L D hDim hDesc indices' k)

/-- The actual mixed psi operation for markings of a scheme family.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks 42.25 and 42.28 (02TG), intersecting with invertible sheaves and commuting Chern operations
[relation] actual_chern_cap_construction
[status] definition
[scope] A product of actual test-family cotangent Chern cap operations; no formal psi symbols or independent class assignments occur.
-/
def familyMixedPsiCap {Y : Scheme.{0}} {sY : Y ⟶ complexBase} {n : ℕ}
    (F : MarkedMapFamily sY n) [CompactSpace F.base]
    (h : ∀ i, IsLocallyRankOne F.base (familyCotangentSheaf F i))
    (D : ∀ i, ChernComponentData F.base (familyPsiLineBundle F i (h i)))
    (hDim : ∀ i k, firstChernCapDimensionStatement F.base (familyPsiLineBundle F i (h i)) (D i) k)
    (hDesc : ∀ i k, firstChernCapDescentStatement F.base (familyPsiLineBundle F i (h i)) (D i) k (hDim i k))
    (indices : List (Fin n)) (k : ℕ) :
    ChowGroup F.base (k + indices.length) →+ ChowGroup F.base k :=
  mixedFirstChernCap F.base (fun i => familyPsiLineBundle F i (h i)) D hDim hDesc indices k

/-- The ordinary mixed cotangent intersection number on a proper test-family base.
[source] Stacks02SO; Stacks02SI; Stacks02TG; AxiomStacksF56a316; Mathlib401d
[locator] Stacks 42.25 and 42.28 (02TG), intersecting with invertible sheaves and commuting Chern operations
[relation] actual_chern_cap_construction
[status] definition
[scope] An ordinary scheme-theoretic degree of the specified Chern cap of the actual fundamental cycle. It is not a stable-map virtual integral or Gromov--Witten number.
-/
def familyMixedPsiIntersectionNumber {Y : Scheme.{0}} {sY : Y ⟶ complexBase} {n : ℕ}
    (F : MarkedMapFamily sY n) [NoetherianSpace F.base] [IsProper F.baseStructure]
    (h : ∀ i, IsLocallyRankOne F.base (familyCotangentSheaf F i))
    (D : ∀ i, ChernComponentData F.base (familyPsiLineBundle F i (h i)))
    (hDim : ∀ i k, firstChernCapDimensionStatement F.base (familyPsiLineBundle F i (h i)) (D i) k)
    (hDesc : ∀ i k, firstChernCapDescentStatement F.base (familyPsiLineBundle F i (h i)) (D i) k (hDim i k))
    (indices : List (Fin n))
    (hFund : fundamentalCycle F.base ∈ cyclesOfDimension F.base indices.length)
    (hDegree : degreeDescendsStatement F.baseStructure) : ℤ :=
  chowZeroDegree F.baseStructure hDegree
    (familyMixedPsiCap F h D hDim hDesc indices 0
      (by simpa only [Nat.zero_add] using fundamentalChowClass F.base indices.length hFund))

end Toric.PrzyjalkowskiChernCapStatements
