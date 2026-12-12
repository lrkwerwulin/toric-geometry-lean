module
public import Toric.PrzyjalkowskiVanishingCyclesStatements
public import Toric.PrzyjalkowskiMixedHodgeStatements

/-!
# The i-number formula relative to a specified Hodge realization
The underlying vector space is the actual vanishing-cycle hypercohomology.
The Hodge filtrations are explicitly additional mathematical data. This module
DOES NOT characterize or construct the canonical Steenbrink/Saito realization.
In particular, it makes no claim that arbitrary mixed Hodge structures on the
same underlying vector space produce the same i-number. Finiteness of the sum
is an explicit proof argument; there is no silent zero for an infinite sum.
-/
@[expose] public noncomputable section
open CategoryTheory
open scoped BigOperators
namespace Toric.PrzyjalkowskiVanishingHodgeStatements
open PrzyjalkowskiVanishingCyclesStatements PrzyjalkowskiMixedHodgeStatements
variable {X : TopCat.{0}} (w : C(X, ℂ))
variable (K : CochainComplex.Plus (RationalSheaf X))

/-- Mixed Hodge filtrations on the actual fibrewise vanishing-cycle hypercohomology.

[source] Przyjalkowski2018v2; KKP2017; Deligne1971; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12; KKP Definition 3.4 and Remark 3.5(ii); Deligne II Definition 2.3.1; GKR Definition 4.1.
[relation] actual_vanishing_hypercohomology_formula_relative_to_specified_Hodge_realization
[status] definition; actual construction.
[scope] A specified actual mixed Hodge realization is an explicit input. The canonical geometric realization remains a separate missing construction.
-/
abbrev VanishingHodgeRealization :=
  ∀ (lam : ℂ) (m : ℤ), MixedHodgeStructure (complexVanishingHypercohomology X w K lam m)

variable {w K}

/-- The actual summand in Definition 6.12, at the stated cohomological degree.

[source] Przyjalkowski2018v2; KKP2017; Deligne1971; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12; KKP Definition 3.4 and Remark 3.5(ii); Deligne II Definition 2.3.1; GKR Definition 4.1.
[relation] actual_vanishing_hypercohomology_formula_relative_to_specified_Hodge_realization
[status] definition; actual construction.
[scope] A specified actual mixed Hodge realization is an explicit input. The canonical geometric realization remains a separate missing construction.
-/
def iHodgeSummand (H : VanishingHodgeRealization w K) (p q : ℤ) (lk : ℂ × ℤ) : ℕ :=
  mixedHodgeNumber (H lk.1 (p+q-1)) p (q+lk.2)

/-- The exact finite-support obligation for the sum over critical values and weights.

[source] Przyjalkowski2018v2; KKP2017; Deligne1971; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12; KKP Definition 3.4 and Remark 3.5(ii); Deligne II Definition 2.3.1; GKR Definition 4.1.
[relation] actual_vanishing_hypercohomology_formula_relative_to_specified_Hodge_realization
[status] statement; target proposition, no proof supplied.
[scope] A specified actual mixed Hodge realization is an explicit input. The canonical geometric realization remains a separate missing construction.
-/
def iHodgeFiniteSupportStatement (H : VanishingHodgeRealization w K) (p q : ℤ) : Prop :=
  (Function.support (iHodgeSummand H p q)).Finite

/-- The i-number formula as an actual finite sum, relative to the specified realization.

[source] Przyjalkowski2018v2; KKP2017; Deligne1971; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12; KKP Definition 3.4 and Remark 3.5(ii); Deligne II Definition 2.3.1; GKR Definition 4.1.
[relation] actual_vanishing_hypercohomology_formula_relative_to_specified_Hodge_realization
[status] definition; actual construction.
[scope] A specified actual mixed Hodge realization is an explicit input. The canonical geometric realization remains a separate missing construction.
-/
def iHodgeNumberForRealization (H : VanishingHodgeRealization w K) (p q : ℤ)
    (hf : iHodgeFiniteSupportStatement H p q) : ℕ :=
  hf.toFinset.sum (iHodgeSummand H p q)

/-- Changing only the proof of the finite-support obligation cannot change the number.

[source] Przyjalkowski2018v2; KKP2017; Deligne1971; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12; KKP Definition 3.4 and Remark 3.5(ii); Deligne II Definition 2.3.1; GKR Definition 4.1.
[relation] actual_vanishing_hypercohomology_formula_relative_to_specified_Hodge_realization
[status] statement; target proposition, no proof supplied.
[scope] A specified actual mixed Hodge realization is an explicit input. The canonical geometric realization remains a separate missing construction.
-/
def iHodgeFinitenessProofIndependenceStatement (H : VanishingHodgeRealization w K) (p q : ℤ)
    (hf hg : iHodgeFiniteSupportStatement H p q) : Prop :=
  iHodgeNumberForRealization H p q hf = iHodgeNumberForRealization H p q hg

/-- The explicit finite sum agrees with the finitely supported sum notation.

[source] Przyjalkowski2018v2; KKP2017; Deligne1971; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12; KKP Definition 3.4 and Remark 3.5(ii); Deligne II Definition 2.3.1; GKR Definition 4.1.
[relation] actual_vanishing_hypercohomology_formula_relative_to_specified_Hodge_realization
[status] statement; target proposition, no proof supplied.
[scope] A specified actual mixed Hodge realization is an explicit input. The canonical geometric realization remains a separate missing construction.
-/
def iHodgeFinsumComparisonStatement (H : VanishingHodgeRealization w K) (p q : ℤ)
    (hf : iHodgeFiniteSupportStatement H p q) : Prop :=
  iHodgeNumberForRealization H p q hf = ∑ᶠ lk : ℂ × ℤ, iHodgeSummand H p q lk

/-- Support in finitely many actual vanishing fibres implies finiteness of the i-number sum.

[source] Przyjalkowski2018v2; KKP2017; Deligne1971; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12; KKP Definition 3.4 and Remark 3.5(ii); Deligne II Definition 2.3.1; GKR Definition 4.1.
[relation] actual_vanishing_hypercohomology_formula_relative_to_specified_Hodge_realization
[status] statement; target proposition, no proof supplied.
[scope] A specified actual mixed Hodge realization is an explicit input. The canonical geometric realization remains a separate missing construction.
-/
def iHodgeFiniteSupportFromFibresStatement
    (H : VanishingHodgeRealization w K) (S : Finset ℂ)
    (_hS : ∀ lam ∉ S, ∀ m : ℤ, Subsingleton (complexVanishingHypercohomology X w K lam m))
    (p q : ℤ) : Prop := iHodgeFiniteSupportStatement H p q

/-- A filtered rational isomorphism between two realizations on the same actual cohomology.

[source] Przyjalkowski2018v2; KKP2017; Deligne1971; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12; KKP Definition 3.4 and Remark 3.5(ii); Deligne II Definition 2.3.1; GKR Definition 4.1.
[relation] actual_vanishing_hypercohomology_formula_relative_to_specified_Hodge_realization
[status] definition; actual construction.
[scope] A specified actual mixed Hodge realization is an explicit input. The canonical geometric realization remains a separate missing construction.
-/
structure FilteredRealizationEquivalence
    (H H' : VanishingHodgeRealization w K) where
  equivalence : ∀ (lam : ℂ) (m : ℤ),
    complexVanishingHypercohomology X w K lam m ≃ₗ[ℚ]
      complexVanishingHypercohomology X w K lam m
  weight : ∀ (lam : ℂ) (m a : ℤ),
    ((H lam m).weight a).map (equivalence lam m).toLinearMap = (H' lam m).weight a
  hodge : ∀ (lam : ℂ) (m p : ℤ),
    ((H lam m).hodge p).map ((equivalence lam m).toLinearMap.baseChange ℂ) =
      (H' lam m).hodge p

/-- Invariance requires a filtered isomorphism, not just the same underlying vector space.

[source] Przyjalkowski2018v2; KKP2017; Deligne1971; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12; KKP Definition 3.4 and Remark 3.5(ii); Deligne II Definition 2.3.1; GKR Definition 4.1.
[relation] actual_vanishing_hypercohomology_formula_relative_to_specified_Hodge_realization
[status] statement; target proposition, no proof supplied.
[scope] A specified actual mixed Hodge realization is an explicit input. The canonical geometric realization remains a separate missing construction.
-/
def iHodgeFilteredEquivalenceStatement (H H' : VanishingHodgeRealization w K)
    (_e : FilteredRealizationEquivalence H H') (p q : ℤ)
    (hf : iHodgeFiniteSupportStatement H p q)
    (hf' : iHodgeFiniteSupportStatement H' p q) : Prop :=
  iHodgeNumberForRealization H p q hf = iHodgeNumberForRealization H' p q hf' 

/-- The sum on a fixed diagonal recovers the dimension of the actual vanishing cohomology.

[source] Przyjalkowski2018v2; KKP2017; Deligne1971; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12; KKP Definition 3.4 and Remark 3.5(ii); Deligne II Definition 2.3.1; GKR Definition 4.1.
[relation] actual_vanishing_hypercohomology_formula_relative_to_specified_Hodge_realization
[status] statement; target proposition, no proof supplied.
[scope] A specified actual mixed Hodge realization is an explicit input. The canonical geometric realization remains a separate missing construction.
-/
def iHodgeDiagonalDimensionStatement (H : VanishingHodgeRealization w K)
    (hf : ∀ p q : ℤ, iHodgeFiniteSupportStatement H p q) (S : Finset ℂ)
    (_hS : ∀ lam ∉ S, ∀ m : ℤ, Subsingleton (complexVanishingHypercohomology X w K lam m))
    (m : ℤ) : Prop :=
  (∑ᶠ p : ℤ, iHodgeNumberForRealization H p (m-p) (hf p (m-p))) =
    ∑ lam ∈ S, Module.finrank ℚ (complexVanishingHypercohomology X w K lam (m-1))

/-- The proper-case coefficient complex is the actual rational constant sheaf.

[source] Przyjalkowski2018v2; KKP2017; Deligne1971; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12; KKP Definition 3.4 and Remark 3.5(ii); Deligne II Definition 2.3.1; GKR Definition 4.1.
[relation] actual_vanishing_hypercohomology_formula_relative_to_specified_Hodge_realization
[status] definition; actual construction.
[scope] A specified actual mixed Hodge realization is an explicit input. The canonical geometric realization remains a separate missing construction.
-/
abbrev ProperVanishingHodgeRealization (w : C(X, ℂ)) :=
  VanishingHodgeRealization w (rationalConstantComplex X)

/-- The general-case coefficient complex is the actual derived direct image Rj_*Q.

[source] Przyjalkowski2018v2; KKP2017; Deligne1971; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12; KKP Definition 3.4 and Remark 3.5(ii); Deligne II Definition 2.3.1; GKR Definition 4.1.
[relation] actual_vanishing_hypercohomology_formula_relative_to_specified_Hodge_realization
[status] definition; actual construction.
[scope] X is the finite part of the compactification and U is its open LG locus. The actual geometric bridge is in GeometricVanishingStatements; the canonical MHS construction is still missing.
-/
abbrev OpenVanishingHodgeRealization {U : TopCat.{0}} (j : U ⟶ X) (w : C(X, ℂ)) :=
  VanishingHodgeRealization w (derivedDirectImageComplex j (rationalConstantComplex U))

end Toric.PrzyjalkowskiVanishingHodgeStatements
