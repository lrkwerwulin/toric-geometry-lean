module
public import Toric.PrzyjalkowskiStableMapStatements
public import Toric.PrzyjalkowskiChowStatements

/-!
# The actual algebraic curve cycle of a stable map

The cycle is f_*[C], where [C] uses lengths of the actual generic local rings
and f_* is the actual residue-degree-weighted pushforward. The construction
retains exact finiteness, properness and pure-dimension proof obligations.
The resulting curve class belongs to the actual scheme Chow group CH_1(X).
It is not silently identified with the paper's beta in singular H_2(X,Z).
That identification needs an analytification and cycle-class comparison.
-/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace Toric.PrzyjalkowskiStableMapCycleStatements
open PrzyjalkowskiStableMapStatements PrzyjalkowskiChowStatements

variable {X : Scheme.{0}} {sX : X ⟶ complexBase} {n : ℕ}

/-- The source of an actual prestable complex map is Noetherian.
[source] Przyjalkowski2018v2; FultonPandharipande1997; Stacks02QU; Mathlib401d
[locator] Definition 2.1; proper finite-type curves over a field
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] This exact theorem supplies finiteness of the actual source's irreducible components.
-/
def stableMapSourceNoetherianStatement (M : PrestableMap sX n) : Prop :=
  NoetherianSpace M.curve

/-- A map from a proper curve to a separated complex target is proper.
[source] Przyjalkowski2018v2; FultonPandharipande1997; Stacks02R4; Mathlib401d
[locator] Definition 2.1; graph factorization for a separated target
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] The actual map to the target is the morphism used in cycle pushforward.
-/
def stableMapProperStatement [IsSeparated sX] (M : PrestableMap sX n) : Prop :=
  IsProper M.map

/-- The actual source fundamental cycle of a prestable map.
[source] Przyjalkowski2018v2; Stacks02QU; Mathlib401d
[locator] Definition 2.1; Stacks Definition 42.9.2
[relation] actual_geometric_construction
[status] definition
[scope] Multiplicities come from actual generic stalk lengths; no formal degree labels are supplied.
-/
def stableMapSourceCycle (M : PrestableMap sX n) [NoetherianSpace M.curve] :
    AlgebraicCycle M.curve ℤ := fundamentalCycle M.curve

/-- The actual pushforward cycle f_*[C].
[source] Przyjalkowski2018v2; Stacks02QU; Stacks02R4; Mathlib401d
[locator] Definition 2.1; Stacks Definitions 42.9.2 and 42.12.1
[relation] actual_geometric_construction
[status] definition
[scope] The complete source scheme and target morphism determine every coefficient.
-/
def stableMapImageCycle (M : PrestableMap sX n) [NoetherianSpace M.curve]
    [IsProper M.map] : AlgebraicCycle X ℤ :=
  cyclePushforward M.map (stableMapSourceCycle M)

/-- The actual source cycle is pure of dimension one.
[source] Przyjalkowski2018v2; FultonPandharipande1997; Stacks02QU; Mathlib401d
[locator] Definition 2.1; reduced nodal connected source curve
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Reducible nodal trees are allowed; the assertion does not impose integrality.
-/
def stableMapSourceDimensionStatement (M : PrestableMap sX n) [NoetherianSpace M.curve] : Prop :=
  stableMapSourceCycle M ∈ cyclesOfDimension M.curve 1

/-- The image of the actual curve cycle is a one-cycle on the target.
[source] Przyjalkowski2018v2; Stacks02R4; Mathlib401d
[locator] Definition 2.1; dimension-graded proper pushforward
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Contracted components contribute zero, as specified by the actual pushforward definition.
-/
def stableMapImageDimensionStatement (M : PrestableMap sX n) [NoetherianSpace M.curve]
    [IsProper M.map] : Prop :=
  stableMapImageCycle M ∈ cyclesOfDimension X 1

/-- Exactly the proofs required by the computed actual curve cycle.
[source] Przyjalkowski2018v2; Stacks02QU; Stacks02R4; Mathlib401d
[locator] Definition 2.1; finiteness, properness and dimension of f_*[C]
[relation] well_definedness_dependency
[status] definition
[scope] This record contains only properties of prescribed schemes and a prescribed cycle. It contains no arbitrary cycle, curve-class value or numerical invariant.
-/
structure StableMapCycleData (M : PrestableMap sX n) where
  noetherian : NoetherianSpace M.curve
  proper : IsProper M.map
  pure_dimension : letI := noetherian; letI := proper; stableMapImageDimensionStatement M

/-- The exact cycle-construction hypotheses hold for a separated finite-type complex target.
[source] Przyjalkowski2018v2; FultonPandharipande1997; Stacks02R4; Mathlib401d
[locator] Definition 2.1; existence of the actual algebraic pushforward curve class
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] The witness supplies only proofs about the fixed actual source and map.
-/
def stableMapCycleDataExistsStatement [IsSeparated sX] [LocallyOfFiniteType sX]
    (M : PrestableMap sX n) : Prop := Nonempty (StableMapCycleData M)

/-- The actual algebraic curve class of a prestable map.
[source] Przyjalkowski2018v2; Stacks02RW; Mathlib401d
[locator] Definition 2.1; f_*[C] in CH_1(X)
[relation] actual_geometric_construction
[status] definition
[scope] This is explicitly an algebraic Chow class. Comparison with beta in singular homology is an additional theorem and construction.
-/
def stableMapChowClass (M : PrestableMap sX n) (h : StableMapCycleData M) : ChowGroup X 1 :=
  letI := h.noetherian
  letI := h.proper
  cycleClass X 1 ⟨stableMapImageCycle M, h.pure_dimension⟩

/-- Isomorphic actual stable maps have the same computed algebraic curve class.
[source] Przyjalkowski2018v2; FultonPandharipande1997; Stacks02R4; Mathlib401d
[locator] Definition 2.1; invariance of proper pushforward under source isomorphism
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Equality of constructed Chow classes, with both actual source isomorphism and map-commuting condition retained.
-/
def stableMapChowClassIsoInvariantStatement (M N : PrestableMap sX n)
    (hM : StableMapCycleData M) (hN : StableMapCycleData N) (_e : StableMapIso M N) : Prop :=
  stableMapChowClass M hM = stableMapChowClass N hN

/-- The degree condition with respect to an actual algebraic one-cycle class.
[source] Przyjalkowski2018v2; Stacks02RW; Mathlib401d
[locator] Algebraic-cycle analogue of Definition 2.1's fixed-beta condition
[relation] explicit_algebraic_comparison_model
[status] definition
[scope] This predicate does not redefine the paper's homological beta: it is the separately named Chow-class version.
-/
def HasAlgebraicCurveClass (M : PrestableMap sX n) (β : ChowGroup X 1) : Prop :=
  ∃ h : StableMapCycleData M, stableMapChowClass M h = β

/-- Actual stable complex geometric points with a fixed computed Chow curve class.
[source] Przyjalkowski2018v2; FultonPandharipande1997; Stacks02RW; Mathlib401d
[locator] Algebraic-cycle fixed-class subcollection of Definition 2.1
[relation] explicit_algebraic_comparison_model
[status] definition
[scope] A subtype of actual point objects; no relative component, moduli stack, coarse space or virtual class is asserted.
-/
abbrev StablePointsOfChowClass (sX : X ⟶ complexBase) (n : ℕ) (β : ChowGroup X 1) :=
  {M : StableMap sX n // HasAlgebraicCurveClass M.val β}

end Toric.PrzyjalkowskiStableMapCycleStatements
