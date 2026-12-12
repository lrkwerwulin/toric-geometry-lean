module
public import Toric.PrzyjalkowskiLogarithmicFormsStatements
public import Toric.PrzyjalkowskiSheafCohomologyStatements
public import Toric.PrzyjalkowskiK3Statements
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Actual sheaf-cohomological f-Hodge numbers and ordinary Hodge numbers
Definition 6.6 is computed from the actual globally constructed f-adapted
logarithmic sheaf and the actual derived global sections functor. Its rational
potential is the coordinate of the original P1-valued morphism at the generic
point, with the named lift theorem explicit. No cohomology vector space or
Hodge number is supplied as unconstrained data.
-/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Toric.PrzyjalkowskiHodgeStatements
open GlobalDifferentialStatements PrzyjalkowskiSheafCohomologyStatements
open PrzyjalkowskiTameStatements PrzyjalkowskiLogarithmicFormsStatements
open ProjectiveLineCoordinateStatements PrzyjalkowskiK3Statements
variable {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
/-- Actual H^p(Z,Omega^q(log D,f)) retaining its complex scalar structure.

[source] Przyjalkowski2018v2; KKP2017; AxiomStacksF56a316; Mathlib401d
[locator] Definition 6.6; KKP Definition 3.1; actual right-derived global sections.
[relation] actual_derived_sheaf_cohomology_implementation
[status] definition; actual vector space or numerical invariant.
[scope] Actual sheaves, scheme structural map and cohomology modules are used.
-/
abbrev fHodgeSpace (C : TameCompactification n h₀)
    {h₁ : chartPolynomialBijectiveStatement 1}
    (h : tameRationalPotentialLiftStatement C h₁) (p q : ℕ) : ModuleCat ℂ :=
  sheafCohomology C.structureMap (tameAdaptedLogFormsSheaf C h q) p

/-- The f-Hodge number is the dimension of the actual derived cohomology.

[source] Przyjalkowski2018v2; KKP2017; AxiomStacksF56a316; Mathlib401d
[locator] Definition 6.6; KKP Definition 3.1; actual right-derived global sections.
[relation] actual_derived_sheaf_cohomology_implementation
[status] definition; actual vector space or numerical invariant.
[scope] Actual sheaves, scheme structural map and cohomology modules are used.
-/
def fHodgeNumber (C : TameCompactification n h₀)
    {h₁ : chartPolynomialBijectiveStatement 1}
    (h : tameRationalPotentialLiftStatement C h₁) (p q : ℕ) : ℕ :=
  Module.finrank ℂ (fHodgeSpace C h p q)

/-- Extension to integral indices by the usual negative-degree zero convention.

[source] Przyjalkowski2018v2; KKP2017; AxiomStacksF56a316; Mathlib401d
[locator] Definition 6.6; KKP Definition 3.1; actual right-derived global sections.
[relation] actual_derived_sheaf_cohomology_implementation
[status] definition; actual vector space or numerical invariant.
[scope] Actual sheaves, scheme structural map and cohomology modules are used.
-/
def integerFHodgeNumber (C : TameCompactification n h₀)
    {h₁ : chartPolynomialBijectiveStatement 1}
    (h : tameRationalPotentialLiftStatement C h₁) (p q : ℤ) : ℕ :=
  if 0 ≤ p ∧ 0 ≤ q then fHodgeNumber C h p.toNat q.toNat else 0

/-- Ordinary Hodge convention: actual H^q(X,Omega^p_X) over C.

[source] Przyjalkowski2018v2; KKP2017; AxiomStacksF56a316; Mathlib401d
[locator] Section 6.1.4, ordinary Hodge numbers; coherent sheaf cohomology.
[relation] actual_derived_sheaf_cohomology_implementation
[status] definition; actual vector space or numerical invariant.
[scope] The conventional Hodge interpretation requires smooth proper hypotheses; the functor can be formed without them.
-/
abbrev ordinaryHodgeSpace {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of ℂ))
    (p q : ℕ) : ModuleCat ℂ :=
  sheafCohomology s (relativeFormsSheaf s p) q

/-- Ordinary Hodge number from the actual differential sheaf cohomology.

[source] Przyjalkowski2018v2; KKP2017; AxiomStacksF56a316; Mathlib401d
[locator] Definition 6.6; KKP Definition 3.1; actual right-derived global sections.
[relation] actual_derived_sheaf_cohomology_implementation
[status] definition; actual vector space or numerical invariant.
[scope] Actual sheaves, scheme structural map and cohomology modules are used.
-/
def ordinaryHodgeNumber {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of ℂ))
    (p q : ℕ) : ℕ := Module.finrank ℂ (ordinaryHodgeSpace s p q)

/-- Finite presentation needed for proper cohomological finiteness.

[source] Przyjalkowski2018v2; KKP2017; AxiomStacksF56a316; Mathlib401d
[locator] KKP Lemma 2.12(a), local freeness of f-adapted forms of finite rank.
[relation] actual_derived_sheaf_cohomology_implementation
[status] statement; target proposition, no proof supplied.
[scope] This is a substantive target about the constructed sheaf, not an input certificate.
-/
def tameAdaptedFinitePresentationStatement (C : TameCompactification n h₀)
    {h₁ : chartPolynomialBijectiveStatement 1}
    (h : tameRationalPotentialLiftStatement C h₁) (q : ℕ) : Prop :=
  (tameAdaptedLogFormsSheaf C h q).IsFinitePresentation

/-- Finite dimensionality ensuring finrank has its intended meaning.

[source] Przyjalkowski2018v2; KKP2017; Stacks02O3
[locator] Definition 6.6; KKP Lemma 2.12(a); Stacks Lemma 30.19.2.
[relation] actual_derived_sheaf_cohomology_implementation
[status] statement; target proposition, no proof supplied.
[scope] Actual sheaves, scheme structural map and cohomology modules are used.
-/
def fHodgeFiniteStatement (C : TameCompactification n h₀)
    {h₁ : chartPolynomialBijectiveStatement 1}
    (h : tameRationalPotentialLiftStatement C h₁) (p q : ℕ) : Prop :=
  FiniteDimensional ℂ (fHodgeSpace C h p q)

/-- Independence from the proof of the exact rational-lift obligation.

[source] Przyjalkowski2018v2; KKP2017; AxiomStacksF56a316; Mathlib401d
[locator] Definition 6.6; KKP Definition 3.1; actual right-derived global sections.
[relation] actual_derived_sheaf_cohomology_implementation
[status] statement; target proposition, no proof supplied.
[scope] Actual sheaves, scheme structural map and cohomology modules are used.
-/
def fHodgeLiftProofIndependenceStatement (C : TameCompactification n h₀)
    {h₁ : chartPolynomialBijectiveStatement 1}
    (h h' : tameRationalPotentialLiftStatement C h₁) (p q : ℕ) : Prop :=
  fHodgeNumber C h p q = fHodgeNumber C h' p q

/-- Independence from the proof of the chosen standard coordinate chart.

[source] Przyjalkowski2018v2; KKP2017; AxiomStacksF56a316; Mathlib401d
[locator] Definition 6.6; KKP Definition 3.1; actual right-derived global sections.
[relation] actual_derived_sheaf_cohomology_implementation
[status] statement; target proposition, no proof supplied.
[scope] Actual sheaves, scheme structural map and cohomology modules are used.
-/
def fHodgeChartProofIndependenceStatement (C : TameCompactification n h₀)
    {h₁ h₁' : chartPolynomialBijectiveStatement 1}
    (h : tameRationalPotentialLiftStatement C h₁)
    (h' : tameRationalPotentialLiftStatement C h₁') (p q : ℕ) : Prop :=
  fHodgeNumber C h p q = fHodgeNumber C h' p q

/-- Any identified sheaf realization yields the same number.

[source] Przyjalkowski2018v2; KKP2017; AxiomStacksF56a316; Mathlib401d
[locator] Definition 6.6; KKP Definition 3.1; actual right-derived global sections.
[relation] actual_derived_sheaf_cohomology_implementation
[status] statement; target proposition, no proof supplied.
[scope] Actual sheaves, scheme structural map and cohomology modules are used.
-/
def fHodgeSheafIsoStatement (C : TameCompactification n h₀)
    {h₁ : chartPolynomialBijectiveStatement 1}
    (h : tameRationalPotentialLiftStatement C h₁) (p q : ℕ) (F : C.totalSpace.Modules)
    (_e : tameAdaptedLogFormsSheaf C h q ≅ F) : Prop :=
  fHodgeNumber C h p q = Module.finrank ℂ (sheafCohomology C.structureMap F p)

/-- Form degrees above the actual dimension vanish.

[source] Przyjalkowski2018v2; KKP2017; AxiomStacksF56a316; Mathlib401d
[locator] Exterior powers in Definition 6.5; KKP Lemma 2.12.
[relation] actual_derived_sheaf_cohomology_implementation
[status] statement; target proposition, no proof supplied.
[scope] n is tied to C.smooth, so the bound is the genuine dimension of the compactification.
-/
def fHodgeFormsDegreeVanishingStatement (C : TameCompactification n h₀)
    {h₁ : chartPolynomialBijectiveStatement 1}
    (h : tameRationalPotentialLiftStatement C h₁) (p q : ℕ) (_hq : n < q) : Prop :=
  fHodgeNumber C h p q = 0

/-- Coherent cohomology above the scheme dimension vanishes.

[source] Przyjalkowski2018v2; Stacks02UZ
[locator] Grothendieck vanishing for coherent sheaves; Definition 6.6.
[relation] actual_derived_sheaf_cohomology_implementation
[status] statement; target proposition, no proof supplied.
[scope] Requires the separate coherence comparison for the constructed adapted sheaf; the target records the resulting bound.
-/
def fHodgeCohomologicalDegreeVanishingStatement (C : TameCompactification n h₀)
    {h₁ : chartPolynomialBijectiveStatement 1}
    (h : tameRationalPotentialLiftStatement C h₁) (p q : ℕ) (_hp : n < p) : Prop :=
  fHodgeNumber C h p q = 0

/-- Proper smooth ordinary Hodge cohomology is finite dimensional.

[source] Stacks02O3; ToricLocal20261125
[locator] Stacks Lemma 30.19.2 and smooth differential local freeness.
[relation] actual_derived_sheaf_cohomology_implementation
[status] statement; target proposition, no proof supplied.
[scope] Actual sheaves, scheme structural map and cohomology modules are used.
-/
def ordinaryHodgeFiniteStatement {X : Scheme.{0}}
    (s : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (_hs : SmoothOfRelativeDimension d s) (_hp : IsProper s) (p q : ℕ) : Prop :=
  FiniteDimensional ℂ (ordinaryHodgeSpace s p q)

/-- The K3 Hodge diamond in the actual sheaf-cohomological convention.

[source] Huybrechts2016
[locator] Huybrechts Chapter 1, complex K3 cohomology.
[relation] actual_derived_sheaf_cohomology_implementation
[status] statement; target proposition, no proof supplied.
[scope] All nine entries refer to the constructed differential sheaves and derived cohomology; this theorem is only stated.
-/
def k3HodgeDiamondStatement {X : Scheme.{0}}
    (s : X ⟶ Spec (CommRingCat.of ℂ)) (_h : IsK3Surface s) : Prop :=
  ordinaryHodgeNumber s 0 0 = 1 ∧ ordinaryHodgeNumber s 0 1 = 0 ∧
  ordinaryHodgeNumber s 0 2 = 1 ∧ ordinaryHodgeNumber s 1 0 = 0 ∧
  ordinaryHodgeNumber s 1 1 = 20 ∧ ordinaryHodgeNumber s 1 2 = 0 ∧
  ordinaryHodgeNumber s 2 0 = 1 ∧ ordinaryHodgeNumber s 2 1 = 0 ∧
  ordinaryHodgeNumber s 2 2 = 1

end Toric.PrzyjalkowskiHodgeStatements
