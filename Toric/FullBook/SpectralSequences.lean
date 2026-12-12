module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # First-quadrant spectral sequences and convergence (CLS Appendix C) -/

@[expose] public noncomputable section
namespace Toric.FullBook.SpectralSequences

open CategoryTheory CategoryTheory.Limits

/-- [source] CLS2011 [locator] Definition C.1.1.
[status] definition [scope] actual pages are homological complexes, so d²=0;
page transitions identify the next page with homology, as required in the book. -/
abbrev FirstQuadrantSequence := E₂CohomologicalSpectralSequenceNat AddCommGrpCat.{0}

/-- [source] CLS2011 [locator] Definition C.1.1, page term.
[status] definition [scope] r begins at 2 and p,q are nonnegative. -/
def term (E : FirstQuadrantSequence) (r : ℤ) (hr : 2 ≤ r) (p q : ℕ) :
    AddCommGrpCat.{0} := (E.page r hr).X (p, q)

/-- [source] CLS2011 [locator] Definition C.1.1, stable term E_infinity.
[status] definition [scope] p+q+2 exceeds both possible nonzero differential
lengths at (p,q) in the first quadrant. This chooses one stable page. -/
def stableTerm (E : FirstQuadrantSequence) (p q : ℕ) : AddCommGrpCat.{0} :=
  term E ((p + q + 2 : ℕ) : ℤ) (by omega) p q

/-- [source] CLS2011 [locator] Definition C.1.4.
[status] definition [scope] every differential on every page from r onward
vanishes; vanishing on page r alone would not imply degeneration. -/
def DegeneratesAt (E : FirstQuadrantSequence) (r : ℤ) (hr : 2 ≤ r) : Prop :=
  ∀ s : ℤ, ∀ hs : r ≤ s, ∀ a b : ℕ × ℕ,
    (E.page s (hr.trans hs)).d a b = 0

/-- [source] CLS2011 [locator] Definition C.1.2.
[status] definition [scope] H^n has a finite decreasing filtration whose actual
subquotients are E_infinity^{p,n-p}; no unrelated vector spaces are substituted. -/
def ConvergesTo (E : FirstQuadrantSequence) (H : ℕ → AddCommGrpCat.{0}) : Prop :=
  ∀ n : ℕ, ∃ F : ℕ → AddSubgroup (H n),
    Antitone F ∧ F 0 = ⊤ ∧ F (n + 1) = ⊥ ∧
      ∀ p : ℕ, p ≤ n →
        Nonempty (stableTerm E p (n - p) ≃+
          (F p ⧸ (F (p + 1)).comap (F p).subtype))

/-- [source] CLS2011 [locator] Proposition C.1.3.
[status] statement [scope] an abstract isomorphism; the edge-map version is a
separate obligation (Definition C.1.6 and Proposition C.1.7). -/
def singleRowCollapseStatement (E : FirstQuadrantSequence)
    (H : ℕ → AddCommGrpCat.{0}) : Prop :=
  ConvergesTo E H →
    (∀ p q : ℕ, 0 < q → IsZero (term E 2 (by decide) p q)) →
      ∀ n : ℕ, Nonempty (term E 2 (by decide) n 0 ≃+ H n)

/-- [source] CLS2011 [locator] Proposition C.1.5, vanishing corollary.
[status] statement [scope] zero stable terms on one diagonal force the actual
filtered target group in that total degree to vanish. -/
def diagonalVanishingStatement (E : FirstQuadrantSequence)
    (H : ℕ → AddCommGrpCat.{0}) (n : ℕ) : Prop :=
  ConvergesTo E H →
    (∀ p q : ℕ, p + q = n → IsZero (stableTerm E p q)) → IsZero (H n)

/-- [source] CLS2011 [locator] Proposition C.1.5.
[status] statement [scope] if just one stable term on a diagonal can be
nonzero, it is isomorphic to the filtered target in that total degree. -/
def singleDiagonalSurvivorStatement (E : FirstQuadrantSequence)
    (H : ℕ → AddCommGrpCat.{0}) (p₀ q₀ : ℕ) : Prop :=
  ConvergesTo E H →
    (∀ p q : ℕ, p + q = p₀ + q₀ → (p ≠ p₀ ∨ q ≠ q₀) →
      IsZero (stableTerm E p q)) →
        Nonempty (H (p₀ + q₀) ≃+ stableTerm E p₀ q₀)

end Toric.FullBook.SpectralSequences
