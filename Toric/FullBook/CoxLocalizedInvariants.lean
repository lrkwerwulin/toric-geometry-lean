module

public import Toric.FullBook.CoxCharacterAction
public import Toric.FullBook.LocalizedAlgebraAction
public import Toric.FullBook.CoxLocalization

/-! # Cox character action and degree-zero invariants after localization -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric.FanoMirrorStatements

namespace Toric.FullBook.CoxLocalizedInvariants

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)

/-- [source] CLS2011 [locator] Exercise 5.3.1(b).
[relation] the actual extension of the Cox function action to a stable principal localization.
[status] construction [scope] the action and all its group laws come from the localization universal property. -/
abbrev action (f : CoxRing.Ring R)
    (hf : LocalizedAlgebraAction.StableDenominator (CoxCharacterAction.action R) f) :=
  LocalizedAlgebraAction.action (CoxCharacterAction.action R) f hf

/-- [source] CLS2011 [locator] localization at a homogeneous polynomial in Exercise 5.3.1(b).
[relation] the inverse-character eigenvector formula makes the principal denominator stable under the action.
[status] proved [scope] the polynomial eigenvector theorem remains a named explicit premise. -/
theorem stable_of_homogeneous (heigen : CoxCharacterAction.homogeneousEigenStatement R)
    (a : CoxRing.DegreeGroup R) (f : CoxRing.Ring R) (hf : f ∈ CoxGrading.piece R a) :
    LocalizedAlgebraAction.StableDenominator (CoxCharacterAction.action R) f := by
  intro g
  rw [heigen a f hf g]
  let u : ℂˣ := (CoxCharacterAction.character R g a)⁻¹
  change IsUnit (algebraMap (CoxRing.Ring R) (Localization.Away f) ((u : ℂ) • f))
  rw [Algebra.smul_def, map_mul]
  exact ((u.isUnit.map (algebraMap ℂ (CoxRing.Ring R))).map
    (algebraMap (CoxRing.Ring R) (Localization.Away f))).mul (IsLocalization.Away.algebraMap_isUnit f)

/-- [source] CLS2011 [locator] localized homogeneous action in Exercise 5.3.1.
[relation] p/f^k transforms by the inverse character of deg(p)-k*deg(f).
[status] statement; unproved [scope] numerator and denominator homogeneity are explicit, and the action is the constructed localization action. -/
def fractionActionStatement (a : CoxRing.DegreeGroup R) (f : CoxRing.Ring R)
    (hf : f ∈ CoxGrading.piece R a)
    (hs : LocalizedAlgebraAction.StableDenominator (CoxCharacterAction.action R) f) : Prop :=
  ∀ (b : CoxRing.DegreeGroup R) (p : CoxRing.Ring R), p ∈ CoxGrading.piece R b →
    ∀ (g : CoxRing.QuotientGroup R) (k : ℕ),
      action R f hs g (Localization.mk p (CoxLocalization.denominator R f k)) =
        ((CoxCharacterAction.character R g (b - k • a))⁻¹ : ℂˣ) •
          Localization.mk p (CoxLocalization.denominator R f k)

/-- [source] CLS2011 [locator] Exercise 5.3.1(b), invariants after localization.
[relation] a stable localization has exactly the actual degree-zero homogeneous fractions as fixed elements.
[status] definition [scope] stability is an existential conclusion, and the fixed algebra uses the uniquely constructed extension of the original action. -/
def localizedFixedStatement (f : CoxRing.Ring R) : Prop :=
  ∃ hs : LocalizedAlgebraAction.StableDenominator (CoxCharacterAction.action R) f,
    (InvariantAlgebra.fixedAlgebra (action R f hs) : Set (Localization.Away f)) =
      Set.range (fun z : HomogeneousLocalization.Away (CoxGrading.piece R) f => z.val)

/-- [source] CLS2011 [locator] Exercise 5.3.1(b), S_(x^b).
[relation] every monomial localization has fixed algebra equal to its degree-zero part.
[status] statement; unproved [scope] the monomial exponents are arbitrary nonnegative integers. -/
def monomialLocalizationStatement : Prop :=
  ∀ b : Fin R.count →₀ ℕ, localizedFixedStatement R (MvPolynomial.monomial b 1)

/-- [source] CLS2011 [locator] Exercise 5.3.1, both parts.
[relation] the inverse-character monomial formula, polynomial invariants and monomial-localization invariants are asserted for the same action.
[status] statement; unproved [scope] no independent replacement actions or invariant predicates occur. -/
def exerciseStatement : Prop :=
  CoxCharacterAction.monomialStatement R ∧ CoxCharacterAction.fixedEqualsZeroStatement R ∧
    monomialLocalizationStatement R

end Toric.FullBook.CoxLocalizedInvariants
