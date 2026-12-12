module
public import Toric.PrzyjalkowskiHodgeStatements
public import Toric.PrzyjalkowskiModelStatements
public import Mathlib.Topology.NoetherianSpace

/-!
# Actual fibre component counts and the numerical conclusion of Conjecture 6.52

Every component is a maximal irreducible closed subset of the scheme-theoretic
fibre. Finiteness proofs are explicit, so an infinite cardinality is never
silently interpreted as zero. The comparison proposition below is the actual
numerical conclusion for a specified pair of schemes. It is not the complete
mirror conjecture until the independently missing canonical GW period identifies
which pairs are Landau--Ginzburg mirrors. In particular no arbitrary numerical
period or supplied predicate is declared to certify that mirror premise.
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Toric.PrzyjalkowskiFiberComponentsStatements
open PrzyjalkowskiGeometryStatements PrzyjalkowskiHodgeStatements

/-- Finiteness of the actual irreducible-component sets of all complex fibres.
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Discussion preceding Conjecture 6.52; irreducibleComponents
[relation] actual_geometric_component_count
[status] definition
[scope] Uses the full scheme-theoretic fibre, including singular or nonreduced fibres, and its underlying irreducible components.
-/
def FibresHaveFiniteComponents {Y : Scheme.{0}} (w : Y ⟶ affineLine ℂ) : Prop :=
  ∀ c : ℂ, (irreducibleComponents (rationalFiber w c)).Finite

/-- Number of actual irreducible components, with a finiteness proof.
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Discussion preceding Conjecture 6.52
[relation] actual_geometric_component_count
[status] definition
[scope] The finite set is constructed from the component set. No independently supplied component number is used.
-/
def fiberComponentCount {Y : Scheme.{0}} (w : Y ⟶ affineLine ℂ)
    (h : FibresHaveFiniteComponents w) (c : ℂ) : ℕ :=
  (h c).toFinset.card

/-- The set of parameters whose actual fibre has more than one component.
[source] Przyjalkowski2018v2
[locator] Discussion preceding Conjecture 6.52
[relation] actual_geometric_component_count
[status] definition
[scope] Only reducible fibres contribute; an empty fibre is not counted as reducible.
-/
def reducibleFiberParameters {Y : Scheme.{0}} (w : Y ⟶ affineLine ℂ)
    (h : FibresHaveFiniteComponents w) : Set ℂ :=
  {c | 1 < fiberComponentCount w h c}

/-- The actual sum of component excess over finitely many reducible fibres.
[source] Przyjalkowski2018v2
[locator] Conjecture 6.52, definition of k_Y in the preceding paragraph
[relation] definition_translation
[status] definition
[scope] Both kinds of finiteness are explicit proof inputs. This is a finite sum of actual component counts, not an arbitrary natural number or a default-zero infinite sum.
-/
def totalFiberComponentExcess {Y : Scheme.{0}} (w : Y ⟶ affineLine ℂ)
    (h : FibresHaveFiniteComponents w) (hf : (reducibleFiberParameters w h).Finite) : ℕ :=
  ∑ c ∈ hf.toFinset, (fiberComponentCount w h c - 1)

/-- Proper morphisms have finite component sets in their complex fibres.
[source] Stacks01W0; Mathlib401d
[locator] Proper morphisms are of finite type; NoetherianSpace.finite_irreducibleComponents
[relation] well_definedness_dependency
[status] statement
[scope] Properness is relative to the affine line; the total space need not be proper over C.
-/
def properFibresFiniteComponentsStatement {Y : Scheme.{0}} (w : Y ⟶ affineLine ℂ)
    (_hw : IsProper w) : Prop := FibresHaveFiniteComponents w

/-- A finite exceptional set containing all non-irreducible fibres bounds the reducible set.
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Discussion preceding Conjecture 6.52; finiteness of exceptional fibres
[relation] well_definedness_dependency
[status] statement
[scope] The finite exceptional set and actual irreducibility hypotheses are explicit. Generic irreducibility is not presumed for every Laurent polynomial.
-/
def reducibleParametersFiniteStatement {Y : Scheme.{0}} (w : Y ⟶ affineLine ℂ)
    (h : FibresHaveFiniteComponents w) (S : Finset ℂ)
    (_hS : ∀ c ∉ S, IrreducibleSpace (rationalFiber w c)) : Prop :=
  (reducibleFiberParameters w h).Finite

/-- The definition agrees with total components minus total reducible fibres.
[source] Przyjalkowski2018v2
[locator] Conjecture 6.52, definition of k_Y
[relation] well_definedness_dependency
[status] statement
[scope] Each summand comes from a reducible fibre, so natural-number subtraction agrees with the intended nonnegative difference.
-/
def fiberExcessDifferenceStatement {Y : Scheme.{0}} (w : Y ⟶ affineLine ℂ)
    (h : FibresHaveFiniteComponents w) (hf : (reducibleFiberParameters w h).Finite) : Prop :=
  totalFiberComponentExcess w h hf =
    (∑ c ∈ hf.toFinset, fiberComponentCount w h c) - hf.toFinset.card

/-- Proof choices do not alter the actual component excess.
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Conjecture 6.52; proof irrelevance and finite-set extensionality
[relation] well_definedness_dependency
[status] statement
[scope] No mathematical choice of components or enumeration occurs in this definition.
-/
def fiberExcessProofIndependenceStatement {Y : Scheme.{0}} (w : Y ⟶ affineLine ℂ)
    (h h' : FibresHaveFiniteComponents w)
    (hf : (reducibleFiberParameters w h).Finite)
    (hf' : (reducibleFiberParameters w h').Finite) : Prop :=
  totalFiberComponentExcess w h hf = totalFiberComponentExcess w h' hf'

/-- The numerical equation appearing as the conclusion of Conjecture 6.52.
[source] Przyjalkowski2018v2
[locator] Conjecture 6.52; Theorem 7.34 asserts it for complete intersections
[relation] conclusion_of_paper_statement
[status] statement
[scope] This is the precise equation for a specified pair, not a universal assertion for arbitrary pairs. The full conjecture still needs the canonical quantum-period/mirror premise. Finite-dimensional ordinary cohomology is included explicitly.
-/
def hodgeFiberComponentEqualityStatement {X Y : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of ℂ)) (w : Y ⟶ affineLine ℂ)
    (n : ℕ) (_hn : 3 ≤ n) (h : FibresHaveFiniteComponents w)
    (hf : (reducibleFiberParameters w h).Finite) : Prop :=
  FiniteDimensional ℂ (ordinaryHodgeSpace sX 1 (n-1)) ∧
    ordinaryHodgeNumber sX 1 (n-1) = totalFiberComponentExcess w h hf

/-- The threefold numerical specialization uses actual H^2(X,Omega_X^1).
[source] Przyjalkowski2018v2
[locator] Theorem 6.51 and the consequence following Conjecture 6.52
[relation] conclusion_of_paper_statement
[status] statement
[scope] Only the numerical conclusion is encoded here. This does not claim to construct the Fano/mirror identification required by Theorem 6.51.
-/
def threefoldHodgeFiberComponentEqualityStatement {X Y : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of ℂ)) (w : Y ⟶ affineLine ℂ)
    (h : FibresHaveFiniteComponents w)
    (hf : (reducibleFiberParameters w h).Finite) : Prop :=
  hodgeFiberComponentEqualityStatement sX w 3 (by decide) h hf

end Toric.PrzyjalkowskiFiberComponentsStatements
