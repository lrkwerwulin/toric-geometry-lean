module
public import Toric.DivisorClassStatements
public import Toric.ToricCartierStatements
public import Toric.ToricClassStatements

/-!
# Q-Cartier divisors, indices and simplicial toric schemes
Q-Cartierness is defined using the actual Cartier-to-Weil construction. No
combinatorial predicate is substituted for this geometric property. Normality
is an explicit hypothesis in comparisons with local principal equations.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Toric.PrzyjalkowskiQFactorialStatements
open CartierDivisorStatements CartierWeilStatements DivisorClassStatements
open PrincipalDivisorStatements FanoMirrorStatements PolytopeSupportStatements
open FanSchemeStatements ToricBoundaryStatements
open scoped BigOperators
universe u
section Geometric
variable (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
/-- A prescribed Weil multiple has a genuine Cartier preimage.

[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; ToricLocal20261125
[locator] Section 2.2, Q-factorial paragraph; CLS Section 4.2.
[relation] actual_divisor_implementation_or_explicit_derived_target
[status] definition; actual mathematical predicate or index.
[scope] Actual integral locally Noetherian schemes and Mathlib Weil divisors; a positive integral multiple is required.
-/
def IsCartierMultiple (D : AlgebraicCycle.weilDivisors X ℤ) (m : ℕ) : Prop :=
  ∃ E : CartierDivisor X, ∃ hLF : LocallyFiniteSupport (cartierCoefficient X E),
    cartierWeilDivisor X E hLF = m • D

/-- Q-Cartierness via a positive Cartier multiple.

[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; ToricLocal20261125
[locator] Section 2.2, Q-factorial paragraph; CLS Section 4.2.
[relation] actual_divisor_implementation_or_explicit_derived_target
[status] definition; actual mathematical predicate or index.
[scope] Actual integral locally Noetherian schemes and Mathlib Weil divisors; a positive integral multiple is required.
-/
def IsQCartierWeil (D : AlgebraicCycle.weilDivisors X ℤ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ IsCartierMultiple X D m

/-- Every Weil divisor is Q-Cartier.

[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; ToricLocal20261125
[locator] Section 2.2, Q-factorial paragraph; CLS Section 4.2.
[relation] actual_divisor_implementation_or_explicit_derived_target
[status] definition; actual mathematical predicate or index.
[scope] The ambient normality convention is stated separately; this predicate itself is just the all-divisors property.
-/
def IsQFactorial : Prop :=
  ∀ D : AlgebraicCycle.weilDivisors X ℤ, IsQCartierWeil X D

/-- Least positive Cartier multiple.

[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; ToricLocal20261125
[locator] Section 2.2, Q-factorial paragraph; CLS Section 4.2.
[relation] actual_divisor_implementation_or_explicit_derived_target
[status] definition; actual mathematical predicate or index.
[scope] If no positive Cartier multiple exists, the natural sInf default is zero. Positivity and attainment are separate targets under Q-Cartierness.
-/
def qCartierIndex (D : AlgebraicCycle.weilDivisors X ℤ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ IsCartierMultiple X D m}

/-- The least-positive-multiple definition does not silently assume nonemptiness.

[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; ToricLocal20261125
[locator] Section 2.2, Q-factorial paragraph; CLS Section 4.2.
[relation] actual_divisor_implementation_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual integral locally Noetherian schemes and Mathlib Weil divisors; a positive integral multiple is required.
-/
def qCartierIndexPositiveStatement (D : AlgebraicCycle.weilDivisors X ℤ)
    (_h : IsQCartierWeil X D) : Prop := 0 < qCartierIndex X D

/-- The Cartier index really is a Cartier multiple.

[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; ToricLocal20261125
[locator] Section 2.2, Q-factorial paragraph; CLS Section 4.2.
[relation] actual_divisor_implementation_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual integral locally Noetherian schemes and Mathlib Weil divisors; a positive integral multiple is required.
-/
def qCartierIndexAttainedStatement (D : AlgebraicCycle.weilDivisors X ℤ)
    (_h : IsQCartierWeil X D) : Prop := IsCartierMultiple X D (qCartierIndex X D)

/-- All Cartier multiples are exactly multiples of the index.

[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; ToricLocal20261125
[locator] Section 2.2, Q-factorial paragraph; CLS Section 4.2.
[relation] actual_divisor_implementation_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Includes m=0; the target uses the actual image subgroup of Cartier divisors.
-/
def qCartierIndexDivisibilityStatement (D : AlgebraicCycle.weilDivisors X ℤ)
    (_h : IsQCartierWeil X D) (m : ℕ) : Prop :=
  IsCartierMultiple X D m ↔ qCartierIndex X D ∣ m

/-- Zero is Cartier with index one.

[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; ToricLocal20261125
[locator] Section 2.2, Q-factorial paragraph; CLS Section 4.2.
[relation] actual_divisor_implementation_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual integral locally Noetherian schemes and Mathlib Weil divisors; a positive integral multiple is required.
-/
def qCartierZeroStatement : Prop :=
  IsQCartierWeil X 0 ∧ qCartierIndex X 0 = 1

/-- A Cartier divisor is Q-Cartier.

[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; ToricLocal20261125
[locator] Section 2.2, Q-factorial paragraph; CLS Section 4.2.
[relation] actual_divisor_implementation_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual integral locally Noetherian schemes and Mathlib Weil divisors; a positive integral multiple is required.
-/
def cartierIsQCartierStatement (E : CartierDivisor X)
    (hLF : LocallyFiniteSupport (cartierCoefficient X E)) : Prop :=
  IsQCartierWeil X (cartierWeilDivisor X E hLF)

/-- Closure under addition.

[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; ToricLocal20261125
[locator] Section 2.2, Q-factorial paragraph; CLS Section 4.2.
[relation] actual_divisor_implementation_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual integral locally Noetherian schemes and Mathlib Weil divisors; a positive integral multiple is required.
-/
def qCartierAdditionStatement (D E : AlgebraicCycle.weilDivisors X ℤ)
    (_hD : IsQCartierWeil X D) (_hE : IsQCartierWeil X E) : Prop :=
  IsQCartierWeil X (D+E)

/-- Q-Cartierness is preserved by negation.

[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; ToricLocal20261125
[locator] Section 2.2, Q-factorial paragraph; CLS Section 4.2.
[relation] actual_divisor_implementation_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual integral locally Noetherian schemes and Mathlib Weil divisors; a positive integral multiple is required.
-/
def qCartierNegationStatement (D : AlgebraicCycle.weilDivisors X ℤ) : Prop :=
  IsQCartierWeil X (-D) ↔ IsQCartierWeil X D

/-- Q-Cartierness is invariant under nonzero positive scaling.

[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; ToricLocal20261125
[locator] Section 2.2, Q-factorial paragraph; CLS Section 4.2.
[relation] actual_divisor_implementation_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual integral locally Noetherian schemes and Mathlib Weil divisors; a positive integral multiple is required.
-/
def qCartierPositiveMultipleStatement (D : AlgebraicCycle.weilDivisors X ℤ)
    (m : ℕ) (_hm : 0 < m) : Prop :=
  IsQCartierWeil X (m • D) ↔ IsQCartierWeil X D

/-- One positive multiple works for a finite family.

[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; ToricLocal20261125
[locator] Section 2.2, Q-factorial paragraph; CLS Section 4.2.
[relation] actual_divisor_implementation_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual integral locally Noetherian schemes and Mathlib Weil divisors; a positive integral multiple is required.
-/
def qCartierCommonDenominatorStatement {r : ℕ}
    (D : Fin r → AlgebraicCycle.weilDivisors X ℤ)
    (_hD : ∀ i, IsQCartierWeil X (D i)) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ i, IsCartierMultiple X (D i) m

/-- Normal-scheme comparison with actual local rational equations.

[source] Stacks02AR; Stacks031T; ToricLocal20261125
[locator] Stacks Definition 111.49.1; Lemma 10.157.6(2); local project cartierWeilImageNormalStatement.
[relation] actual_divisor_implementation_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Normal stalks and local finiteness of all principal order functions are explicit, not inferred from integrality.
-/
def qCartierLocalPrincipalStatement
    (_hNormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (_hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (D : AlgebraicCycle.weilDivisors X ℤ) : Prop :=
  IsQCartierWeil X D ↔ ∃ m : ℕ, 0 < m ∧ IsLocallyPrincipalWeil X (m • D)

/-- Local factoriality gives Q-factoriality through actual Cartier lifts.

[source] Stacks0AGA; Stacks0BE9; ToricLocal20261125
[locator] Stacks Lemmas 31.16.7 and 31.28.7, divisor-level consequence.
[relation] actual_divisor_implementation_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual integral locally Noetherian schemes and Mathlib Weil divisors; a positive integral multiple is required.
-/
def locallyFactorialIsQFactorialStatement
    (_hFactorial : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (_hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f)) : Prop :=
  IsQFactorial X

end Geometric

variable {n : ℕ}

/-- Pairing of a rational character with an integral cocharacter.

[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; ToricLocal20261125
[locator] CLS Theorem 4.2.8 and Proposition 4.2.7.
[relation] actual_divisor_implementation_or_explicit_derived_target
[status] definition; actual mathematical predicate or index.
[scope] Actual integral locally Noetherian schemes and Mathlib Weil divisors; a positive integral multiple is required.
-/
def rationalRayPairing (m : Fin n → ℚ) (v : Lattice n) : ℚ :=
  ∑ i, m i * (v i : ℚ)

/-- Concrete local rational character equations.

[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; ToricLocal20261125
[locator] Section 2.2, Q-factorial paragraph; CLS Section 4.2.
[relation] actual_divisor_implementation_or_explicit_derived_target
[status] definition; actual mathematical predicate or index.
[scope] Same sign as the local integral Cartier data; the rational character pairs to minus the divisor coefficient.
-/
def HasRationalLocalEquations (fan : FiniteRationalFan n) (R : RayEnumeration fan)
    (a : DivisorCoefficients R) : Prop :=
  ∀ C ∈ fan.cones, ∃ m : Fin n → ℚ,
    ∀ i, realize (R.vector i) ∈ C → rationalRayPairing m (R.vector i) = -(a i : ℚ)

/-- Every cone has linearly independent primitive ray generators.

[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; ToricLocal20261125
[locator] Section 2.2; CLS Section 3.1 and Proposition 4.2.7.
[relation] actual_divisor_implementation_or_explicit_derived_target
[status] definition; actual mathematical predicate or index.
[scope] Uses all actual rays in each cone; the zero cone has the empty independent family.
-/
def IsSimplicialFan (fan : FiniteRationalFan n) (R : RayEnumeration fan) : Prop :=
  ∀ C ∈ fan.cones, LinearIndependent ℝ
    (fun i : {i : Fin R.count // realize (R.vector i) ∈ C} => realize (R.vector i.val))

/-- Finiteness of cones and coordinates supplies a global denominator.

[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; ToricLocal20261125
[locator] CLS Proposition 4.2.7 and Theorem 4.2.8, derived clearing-denominators step.
[relation] actual_divisor_implementation_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Actual integral locally Noetherian schemes and Mathlib Weil divisors; a positive integral multiple is required.
-/
def rationalEquationsClearDenominatorsStatement (fan : FiniteRationalFan n)
    (R : RayEnumeration fan) (a : DivisorCoefficients R) : Prop :=
  HasRationalLocalEquations fan R a ↔
    ∃ m : ℕ, 0 < m ∧ HasIntegralLocalEquations fan R (m • a)

/-- The linear-algebra criterion behind simplicial Q-factoriality.

[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; ToricLocal20261125
[locator] CLS Proposition 4.2.7.
[relation] actual_divisor_implementation_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Universal quantification is over every ray coefficient vector, not just anticanonical coefficients.
-/
def simplicialRationalEquationsStatement (fan : FiniteRationalFan n)
    (R : RayEnumeration fan) : Prop :=
  IsSimplicialFan fan R ↔ ∀ a : DivisorCoefficients R, HasRationalLocalEquations fan R a

/-- Geometric Q-Cartierness equals the rational ray-equation criterion.

[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; ToricLocal20261125
[locator] CLS Proposition 4.2.7 and Theorem 4.2.8.
[relation] actual_divisor_implementation_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] Genuine glued fan scheme, actual ray Weil divisors and a named codimension-one proof; no combinatorial replacement of the geometric definition.
-/
def invariantWeilQCartierStatement (k : Type u) [Field k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan))
    [IsIntegral (gluedFanScheme k fan h)] [IsLocallyNoetherian (gluedFanScheme k fan h)]
    (R : RayEnumeration fan) (hρ : rayCodimensionStatement k fan h R)
    (a : DivisorCoefficients R) : Prop :=
  IsQCartierWeil (gluedFanScheme k fan h) (coefficientWeilDivisor k fan h R hρ a) ↔
    HasRationalLocalEquations fan R a

/-- Q-factoriality of the actual toric scheme is equivalent to simpliciality.

[source] Przyjalkowski2018v2; CLS2011; Stacks02AR; ToricLocal20261125
[locator] CLS Proposition 4.2.7; review Section 2.2.
[relation] actual_divisor_implementation_or_explicit_derived_target
[status] statement; target proposition, no proof supplied.
[scope] The implication for all Weil divisors needs the invariant-divisor class comparison; it is stated as a target rather than inserted as an axiom.
-/
def fanSchemeQFactorialStatement (k : Type u) [Field k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan))
    [IsIntegral (gluedFanScheme k fan h)] [IsLocallyNoetherian (gluedFanScheme k fan h)]
    (R : RayEnumeration fan) : Prop :=
  IsQFactorial (gluedFanScheme k fan h) ↔ IsSimplicialFan fan R

end Toric.PrzyjalkowskiQFactorialStatements
