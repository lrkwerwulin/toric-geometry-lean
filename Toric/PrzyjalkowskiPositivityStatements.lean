module
public import Toric.FanoPairStatements
public import Toric.PrzyjalkowskiTameStatements
public import Toric.PrzyjalkowskiDegenerationStatements
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Actual sections, positivity and smooth del Pezzo inputs
The section dimensions below are computed from the local project's Cartier
section modules. Bigness uses their asymptotic growth, not an assigned volume.
Nefness uses ample perturbations. The Kodaira comparison is an unproved target.
Only the smooth specialization of Definition 4.2 is asserted; canonical
singularities and the separate classical embedded Definition 4.1 need their
own constructions. All dimension hypotheses are retained as explicit arguments.
-/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Toric.PrzyjalkowskiPositivityStatements
open CartierDivisorStatements CartierSheafStatements CartierAmplenessStatements
open FanoPairStatements GlobalDifferentialStatements PrzyjalkowskiTameStatements
variable (X : Scheme.{0}) [IsIntegral X]
variable (s : X ⟶ Spec (CommRingCat.of ℂ))
/-- Structural complex scalars in actual global functions.

[source] Mathlib401d
[locator] Mathlib Scheme.ΓSpecIso and Scheme.Hom.appTop.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] definition; actual mathematical object or predicate.
[scope] Actual global Cartier section modules over C; smooth dimension and properness are explicit where needed.
-/
def complexGlobalScalarMap : ℂ →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ s.appTop).hom

/-- Actual Cartier global sections as a complex vector space.

[source] ToricLocal20261125; Mathlib401d
[locator] Local project CartierSheafStatements.cartierSections; restriction of scalars.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] definition; actual mathematical object or predicate.
[scope] Actual global Cartier section modules over C; smooth dimension and properness are explicit where needed.
-/
def complexCartierSections (D : CartierDivisor X) : ModuleCat ℂ :=
  letI : Module ℂ (cartierSections X D ⊤) :=
    Module.compHom (cartierSections X D ⊤) (complexGlobalScalarMap X s)
  ModuleCat.of ℂ (cartierSections X D ⊤)

/-- Dimension of the actual global section space.

[source] Przyjalkowski2018v2; Vojta2011; ToricLocal20261125
[locator] Section 4, Definition 4.2; Vojta Definition 9.11 and Proposition 9.12.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] definition; actual mathematical object or predicate.
[scope] Actual global Cartier section modules over C; smooth dimension and properness are explicit where needed.
-/
def cartierSectionDimension (D : CartierDivisor X) : ℕ :=
  Module.finrank ℂ (complexCartierSections X s D)

/-- Finiteness required to interpret the numerical growth sequence.

[source] Przyjalkowski2018v2; Vojta2011; ToricLocal20261125
[locator] Section 4, Definition 4.2; Vojta Definition 9.11 and Proposition 9.12.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] definition; actual mathematical object or predicate.
[scope] Actual global Cartier section modules over C; smooth dimension and properness are explicit where needed.
-/
def HasFiniteCartierSections (D : CartierDivisor X) : Prop :=
  ∀ m : ℕ, FiniteDimensional ℂ (complexCartierSections X s (m • D))

/-- Bigness via positive-degree asymptotic section growth on divisible multiples.

[source] Przyjalkowski2018v2; Vojta2011; ToricLocal20261125
[locator] Section 4, Definition 4.2; Vojta Definition 9.11 and Proposition 9.12.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] definition; actual mathematical object or predicate.
[scope] n is an explicit integer parameter, and comparison theorems require actual smooth relative dimension n. No dimension is inferred from a free number.
-/
def IsBigCartier (n : ℕ) (D : CartierDivisor X) : Prop :=
  HasFiniteCartierSections X s D ∧ ∃ c : ℝ, ∃ r : ℕ,
    0 < c ∧ 0 < r ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      c * ((r*m : ℕ) : ℝ)^n ≤ (cartierSectionDimension X s ((r*m) • D) : ℝ)

/-- Nefness through all ample perturbations.

[source] EinLazarsfeld2024; ToricLocal20261125
[locator] Ein--Lazarsfeld 2024 preliminary draft, p.101, ample perturbation criterion.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] definition; actual mathematical object or predicate.
[scope] The existence of an ample divisor is included. On a projective scheme this is the usual nef criterion; comparison with curve intersection is a separate theorem.
-/
def IsNefCartier (D : CartierDivisor X) : Prop :=
  (∃ A : CartierDivisor X, CartierAffineBasisAmple X A) ∧
    ∀ A : CartierDivisor X, CartierAffineBasisAmple X A →
      ∀ m : ℕ, CartierAffineBasisAmple X (A + m • D)

/-- Actual principal-divisor linear equivalence.

[source] Stacks02AR; ToricLocal20261125
[locator] Stacks Definition 111.49.1; local principalCartier construction.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] definition; actual mathematical object or predicate.
[scope] Actual global Cartier section modules over C; smooth dimension and properness are explicit where needed.
-/
def CartierLinearlyEquivalent (D E : CartierDivisor X) : Prop :=
  ∃ g : X.functionFieldˣ, D-E = principalCartier X g

/-- Positive multiple linearly equivalent to ample plus effective.

[source] Przyjalkowski2018v2; Vojta2011; ToricLocal20261125
[locator] Section 4, Definition 4.2; Vojta Definition 9.11 and Proposition 9.12.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] definition; actual mathematical object or predicate.
[scope] Actual global Cartier section modules over C; smooth dimension and properness are explicit where needed.
-/
def HasKodairaDecomposition (D : CartierDivisor X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ A E : CartierDivisor X,
    CartierAffineBasisAmple X A ∧ IsEffectiveCartier X E ∧
      CartierLinearlyEquivalent X (m • D) (A+E)

/-- Degree is the normalized leading coefficient of the actual Hilbert function.

[source] Stacks0BEL; Stacks08AE
[locator] Stacks Section 33.45, Definition 33.45.10 and Proposition 33.45.13; Lemma 33.35.16.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] definition; actual mathematical object or predicate.
[scope] No degree is freely assigned: eventual equality with the actual section dimensions and the leading coefficient are required.
-/
def HasCartierDegree (n d : ℕ) (D : CartierDivisor X) : Prop :=
  HasFiniteCartierSections X s D ∧ ∃ P : Polynomial ℚ,
    P.natDegree = n ∧ P.coeff n = (d : ℚ) / Nat.factorial n ∧
      ∃ m₀ : ℕ, ∀ m ≥ m₀, P.eval (m : ℚ) = cartierSectionDimension X s (m • D)

/-- Smooth projective Fano input from actual Cartier ampleness and top-form sheaf.

[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Definition 3.5 and Section 2.1; local FanoPairStatements.IsCartierFano.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] definition; actual mathematical object or predicate.
[scope] Actual global Cartier section modules over C; smooth dimension and properness are explicit where needed.
-/
def IsSmoothProjectiveFano (n : ℕ) [SmoothOfRelativeDimension n s] : Prop :=
  IsProjectiveOverComplex s ∧ IsCartierFano X s n

/-- Smooth del Pezzo surface specialization.

[source] Przyjalkowski2018v2; Vojta2011; ToricLocal20261125
[locator] Definition 4.2, smooth specialization.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] definition; actual mathematical object or predicate.
[scope] Does not purport to include canonical singularities or Definition 4.1 embedded degree conventions.
-/
def IsSmoothDelPezzo [SmoothOfRelativeDimension 2 s] : Prop :=
  IsSmoothProjectiveFano X s 2

/-- Smooth weak del Pezzo surface using actual nef and big anticanonical divisors.

[source] Przyjalkowski2018v2; Vojta2011; ToricLocal20261125
[locator] Definition 4.2, smooth specialization.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] definition; actual mathematical object or predicate.
[scope] The singular canonical case needs a separate canonical divisor construction.
-/
def IsSmoothWeakDelPezzo [SmoothOfRelativeDimension 2 s] : Prop :=
  IsProjectiveOverComplex s ∧ IsProper s ∧ ∃ D : CartierDivisor X,
    IsAnticanonicalDivisor X s 2 D ∧ IsNefCartier X D ∧ IsBigCartier X s 2 D

/-- Proper coherent sections have finite dimension.

[source] Stacks02O3; ToricLocal20261125
[locator] Stacks Lemma 30.19.2.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Cartier sheaf local freeness is already proved in the local project; properness over C is explicit.
-/
def properCartierSectionsFiniteStatement (_hp : IsProper s) (D : CartierDivisor X) : Prop :=
  HasFiniteCartierSections X s D

/-- Growth bigness agrees with Kodaira decomposition under actual dimension n.

[source] Przyjalkowski2018v2; Vojta2011; ToricLocal20261125
[locator] Section 4, Definition 4.2; Vojta Definition 9.11 and Proposition 9.12.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual global Cartier section modules over C; smooth dimension and properness are explicit where needed.
-/
def kodairaBignessComparisonStatement (n : ℕ) (_hs : SmoothOfRelativeDimension n s)
    (_hp : IsProjectiveOverComplex s) (D : CartierDivisor X) : Prop :=
  IsBigCartier X s n D ↔ HasKodairaDecomposition X D

/-- Divisible growth is equivalent to growth along all sufficiently large powers.

[source] Przyjalkowski2018v2; Vojta2011; ToricLocal20261125
[locator] Section 4, Definition 4.2; Vojta Definition 9.11 and Proposition 9.12.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual global Cartier section modules over C; smooth dimension and properness are explicit where needed.
-/
def bigGrowthAllLargeMultiplesStatement (n : ℕ) (_hs : SmoothOfRelativeDimension n s)
    (_hp : IsProjectiveOverComplex s) (D : CartierDivisor X) (_hD : IsBigCartier X s n D) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
    c * (m : ℝ)^n ≤ (cartierSectionDimension X s (m • D) : ℝ)

/-- Ample divisors are big in the actual dimension.

[source] Przyjalkowski2018v2; Vojta2011; ToricLocal20261125
[locator] Section 4, Definition 4.2; Vojta Definition 9.11 and Proposition 9.12.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual global Cartier section modules over C; smooth dimension and properness are explicit where needed.
-/
def ampleIsBigStatement (n : ℕ) (_hs : SmoothOfRelativeDimension n s)
    (_hp : IsProjectiveOverComplex s) (D : CartierDivisor X)
    (_hD : CartierAffineBasisAmple X D) : Prop := IsBigCartier X s n D

/-- Ample divisors are nef.

[source] EinLazarsfeld2024; ToricLocal20261125
[locator] Ein--Lazarsfeld 2024, p.101; derived ample-perturbation consequence.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual global Cartier section modules over C; smooth dimension and properness are explicit where needed.
-/
def ampleIsNefStatement (_hp : IsProjectiveOverComplex s) (D : CartierDivisor X)
    (_hD : CartierAffineBasisAmple X D) : Prop := IsNefCartier X D

/-- Bigness is invariant under positive multiples.

[source] Przyjalkowski2018v2; Vojta2011; ToricLocal20261125
[locator] Section 4, Definition 4.2; Vojta Definition 9.11 and Proposition 9.12.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual global Cartier section modules over C; smooth dimension and properness are explicit where needed.
-/
def bigPositiveMultipleStatement (n : ℕ) (_hs : SmoothOfRelativeDimension n s)
    (_hp : IsProjectiveOverComplex s) (D : CartierDivisor X) (m : ℕ) (_hm : 0 < m) : Prop :=
  IsBigCartier X s n (m • D) ↔ IsBigCartier X s n D

/-- Nefness is invariant under positive multiples.

[source] EinLazarsfeld2024; ToricLocal20261125
[locator] Ein--Lazarsfeld 2024, p.101; standard nef criterion.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual global Cartier section modules over C; smooth dimension and properness are explicit where needed.
-/
def nefPositiveMultipleStatement (_hp : IsProjectiveOverComplex s)
    (D : CartierDivisor X) (m : ℕ) (_hm : 0 < m) : Prop :=
  IsNefCartier X (m • D) ↔ IsNefCartier X D

/-- Principal multiplication identifies actual section dimensions.

[source] Stacks02AR; ToricLocal20261125
[locator] Stacks Cartier divisors and invertible sheaves; local rational-section model.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual global Cartier section modules over C; smooth dimension and properness are explicit where needed.
-/
def linearlyEquivalentSectionDimensionStatement (D E : CartierDivisor X)
    (_h : CartierLinearlyEquivalent X D E) : Prop :=
  cartierSectionDimension X s D = cartierSectionDimension X s E

/-- Bigness is independent of the Cartier representative.

[source] Przyjalkowski2018v2; Vojta2011; ToricLocal20261125
[locator] Section 4, Definition 4.2; Vojta Definition 9.11 and Proposition 9.12.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual global Cartier section modules over C; smooth dimension and properness are explicit where needed.
-/
def bigLinearlyEquivalentStatement (n : ℕ) (D E : CartierDivisor X)
    (_h : CartierLinearlyEquivalent X D E) : Prop :=
  IsBigCartier X s n D ↔ IsBigCartier X s n E

/-- Nefness is independent of the Cartier representative.

[source] EinLazarsfeld2024; ToricLocal20261125
[locator] Ample-perturbation criterion and principal sheaf isomorphisms.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual global Cartier section modules over C; smooth dimension and properness are explicit where needed.
-/
def nefLinearlyEquivalentStatement (D E : CartierDivisor X)
    (_h : CartierLinearlyEquivalent X D E) : Prop :=
  IsNefCartier X D ↔ IsNefCartier X E

/-- Actual Cartier sheaf isomorphisms recover linear equivalence.

[source] Stacks02AR; ToricLocal20261125
[locator] Stacks Cartier divisors and invertible modules; local rational-section realization.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Integral schemes are essential; this is an explicit missing comparison theorem, not a claimed existing Picard identification.
-/
def cartierSheafLinearEquivalenceStatement (D E : CartierDivisor X) : Prop :=
  Nonempty (cartierSheaf X D ≅ cartierSheaf X E) ↔ CartierLinearlyEquivalent X D E

/-- Anticanonical Cartier representatives are linearly equivalent.

[source] Przyjalkowski2018v2; Vojta2011; ToricLocal20261125
[locator] Section 4, Definition 4.2; Vojta Definition 9.11 and Proposition 9.12.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual global Cartier section modules over C; smooth dimension and properness are explicit where needed.
-/
def anticanonicalRepresentativeStatement (n : ℕ) [SmoothOfRelativeDimension n s]
    (D E : CartierDivisor X) (_hD : IsAnticanonicalDivisor X s n D)
    (_hE : IsAnticanonicalDivisor X s n E) : Prop :=
  CartierLinearlyEquivalent X D E

/-- Existence and positivity of degree from actual Hilbert asymptotics.

[source] Stacks0BEL; Stacks08AE
[locator] Stacks Definition 33.45.10 and Proposition 33.45.13.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual global Cartier section modules over C; smooth dimension and properness are explicit where needed.
-/
def ampleCartierDegreeExistsStatement (n : ℕ) (_hs : SmoothOfRelativeDimension n s)
    (_hp : IsProjectiveOverComplex s) (D : CartierDivisor X)
    (_hD : CartierAffineBasisAmple X D) : Prop :=
  ∃ d : ℕ, 0 < d ∧ HasCartierDegree X s n d D

/-- Uniqueness from eventual polynomial equality.

[source] Stacks0BEL; Mathlib401d
[locator] Stacks Section 33.45; polynomial uniqueness.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual global Cartier section modules over C; smooth dimension and properness are explicit where needed.
-/
def cartierDegreeUniqueStatement (n d e : ℕ) (D : CartierDivisor X)
    (_hd : HasCartierDegree X s n d D) (_he : HasCartierDegree X s n e D) : Prop := d=e

/-- The smooth del Pezzo condition implies the smooth weak condition.

[source] Przyjalkowski2018v2; Vojta2011; ToricLocal20261125
[locator] Definition 4.2; ample implies nef and big.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual global Cartier section modules over C; smooth dimension and properness are explicit where needed.
-/
def smoothDelPezzoIsWeakStatement [SmoothOfRelativeDimension 2 s]
    (_hX : IsSmoothDelPezzo X s) : Prop := IsSmoothWeakDelPezzo X s

/-- The degree range in the smooth surface classification.

[source] Przyjalkowski2018v2; Vojta2011; ToricLocal20261125
[locator] Section 4, classification paragraph following Definition 4.2.
[relation] concrete_cartier_section_implementation_or_derived_target
[status] statement; target proposition, no proof supplied.
[scope] A classification consequence, not proved here; the smooth surface and actual anticanonical degree hypotheses remain explicit.
-/
def smoothDelPezzoDegreeRangeStatement [SmoothOfRelativeDimension 2 s]
    (_hX : IsSmoothDelPezzo X s) (D : CartierDivisor X)
    (_hD : IsAnticanonicalDivisor X s 2 D) (d : ℕ)
    (_hd : HasCartierDegree X s 2 d D) : Prop := 1 ≤ d ∧ d ≤ 9

end Toric.PrzyjalkowskiPositivityStatements
