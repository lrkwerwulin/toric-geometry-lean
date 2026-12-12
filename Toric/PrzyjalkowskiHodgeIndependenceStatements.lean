module
public import Toric.PrzyjalkowskiHodgeStatements

/-!
# Independence of f-Hodge numbers from the tame compactification

The underlying LG models are identified by an actual scheme isomorphism over
C which intertwines their actual affine potentials.  The conclusions concern
the already constructed adapted logarithmic sheaves and their actual derived
cohomology.  No irregular Hodge filtration is inserted as arbitrary data.

The literature bridge is ESY Section 1.1 and Theorem 1.2.2, together with the
compactification independence following that theorem and Corollaries 1.4.5
and 1.4.8.  At alpha=0 these identify H^p(Omega_f^q) with the q-th graded
piece of the compactification-independent irregular filtration in degree p+q.
Section 1.1 uses normal crossings, so the actual etale-local NC condition in
TameCompactification suffices; global simple normal crossings is not imposed.
The statements below are the resulting comparison obligations, not proofs of
the irregular-Hodge theorems.
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Toric.PrzyjalkowskiHodgeIndependenceStatements
open ProjectiveLineCoordinateStatements PrzyjalkowskiTameStatements
open PrzyjalkowskiLogarithmicFormsStatements PrzyjalkowskiHodgeStatements

variable {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
  {h₁ : chartPolynomialBijectiveStatement 1}

/--
[source] Przyjalkowski2018v2; EsnaultSabbahYu2017
[locator] Definition 6.3(iv); ESY Section 1.1, the common open pair (U,f)
[relation] An actual identification of the two open LG models, over C and compatible with their potentials.
[status] definition
[scope] The compactifications themselves need not be isomorphic, and no extension of the open isomorphism is assumed.
-/
structure TameOpenLGIsomorphism (C C' : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C)
    (hp' : tamePotentialFactorizationStatement h₁ C') where
  iso : (tameOpen C).toScheme ≅ (tameOpen C').toScheme
  overComplex : iso.hom ≫ tameOpenStructureMap C' = tameOpenStructureMap C
  potential : iso.hom ≫ tameOpenPotential C' hp' = tameOpenPotential C hp

/--
[source] EsnaultSabbahYu2017; Sabbah2024; Przyjalkowski2018v2
[locator] ESY Section 1.1, Theorem 1.2.2 and following independence paragraph, Corollaries 1.4.5 and 1.4.8; Sabbah 2024 Section 2; Definition 6.6
[relation] The actual adapted-sheaf cohomology spaces are isomorphic through their common irregular-Hodge graded piece.
[status] statement
[scope] An existence statement for a complex-linear isomorphism; no canonical map or constructed irregular filtration is claimed in Lean.
-/
def fHodgeSpaceCompactificationComparisonStatement
    (C C' : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C)
    (hp' : tamePotentialFactorizationStatement h₁ C')
    (_e : TameOpenLGIsomorphism C C' hp hp')
    (h : tameRationalPotentialLiftStatement C h₁)
    (h' : tameRationalPotentialLiftStatement C' h₁) (p q : ℕ) : Prop :=
  Nonempty (fHodgeSpace C h p q ≅ fHodgeSpace C' h' p q)

/--
[source] EsnaultSabbahYu2017; Sabbah2024; Przyjalkowski2018v2
[locator] ESY Theorem 1.2.2 and Corollary 1.4.8 at alpha=0; Sabbah 2024 Section 2, independence of the good compactification; Definition 6.6
[relation] Well-definedness of the f-number as an invariant of the actual open LG pair.
[status] statement
[scope] Both sides are dimensions of actual H^p(Omega_f^q); NC and projectivity are already actual fields of the two tame compactifications.
-/
def fHodgeCompactificationIndependenceStatement
    (C C' : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C)
    (hp' : tamePotentialFactorizationStatement h₁ C')
    (_e : TameOpenLGIsomorphism C C' hp hp')
    (h : tameRationalPotentialLiftStatement C h₁)
    (h' : tameRationalPotentialLiftStatement C' h₁) (p q : ℕ) : Prop :=
  fHodgeNumber C h p q = fHodgeNumber C' h' p q

/--
[source] EsnaultSabbahYu2017; Sabbah2024; Przyjalkowski2018v2
[locator] ESY Theorem 1.2.2 and Corollary 1.4.8; Definition 6.6 with the negative-degree zero convention
[relation] Compactification independence with the integral indexing used in the comparison conjectures.
[status] statement
[scope] Extends the nonnegative-degree comparison by the actual zero convention, without extra assumptions on p and q.
-/
def integerFHodgeCompactificationIndependenceStatement
    (C C' : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C)
    (hp' : tamePotentialFactorizationStatement h₁ C')
    (_e : TameOpenLGIsomorphism C C' hp hp')
    (h : tameRationalPotentialLiftStatement C h₁)
    (h' : tameRationalPotentialLiftStatement C' h₁) (p q : ℤ) : Prop :=
  integerFHodgeNumber C h p q = integerFHodgeNumber C' h' p q

end Toric.PrzyjalkowskiHodgeIndependenceStatements
