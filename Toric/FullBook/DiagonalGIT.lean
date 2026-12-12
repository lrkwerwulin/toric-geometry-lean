module

public import Toric.Torus
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.GroupTheory.Finiteness

/-!
# The affine definitions of diagonal GIT

The character group A and a homomorphism Z^r → A give an actual group
of complex points Hom(A,C*) and its diagonal action. For a faithful
algebraic-group interpretation, the presentation is required to be
surjective and A finitely generated. The semistable and stable point
conditions below are literal polynomial versions of CLS §14.1, with
Zariski relative closedness defined by actual polynomial zero sets.
-/

@[expose] public noncomputable section
namespace Toric.FullBook.DiagonalGIT

open scoped BigOperators Classical
universe u
variable {A : Type u} [AddCommGroup A] {r : ℕ}

/-- [source] CLS2011 [locator] §14.2, character-group description of G.
[status] definition [scope] actual multiplicative characters into C*. -/
abbrev DiagonalGroup (A : Type u) [AddCommGroup A] := Multiplicative A →* ℂˣ

abbrev AffineSpace (r : ℕ) := Fin r → ℂ
abbrev CoordinateRing (r : ℕ) := MvPolynomial (Fin r) ℂ

/-- [source] CLS2011 [locator] §14.2, images of coordinate characters.
[status] definition [scope] degree of the i-th standard integral basis vector. -/
def coordinateWeight (δ : (Fin r → ℤ) →+ A) (i : Fin r) : A :=
  δ (Pi.single i 1)

/-- [source] CLS2011 [locator] §14.1, diagonal action on affine space.
[status] definition [scope] evaluation of actual characters at the coordinate weights. -/
def act (δ : (Fin r → ℤ) →+ A) (g : DiagonalGroup A) (p : AffineSpace r) : AffineSpace r :=
  fun i => (g (Multiplicative.ofAdd (coordinateWeight δ i)) : ℂ) * p i

theorem act_one (δ : (Fin r → ℤ) →+ A) (p : AffineSpace r) : act δ 1 p = p := by
  ext i
  simp [act]

theorem act_mul (δ : (Fin r → ℤ) →+ A) (g h : DiagonalGroup A) (p : AffineSpace r) :
    act δ (g * h) p = act δ g (act δ h p) := by
  ext i
  simp [act, mul_assoc]

/-- [source] CLS2011 [locator] §14.1, character of the linearization.
[status] definition [scope] evaluation pairing A × Hom(A,C*) → C*. -/
def characterValue (χ : A) (g : DiagonalGroup A) : ℂˣ := g (Multiplicative.ofAdd χ)

/-- [source] CLS2011 [locator] Lemma 14.1.1(a).
[status] definition [scope] coefficient of the transformed section in the
standard trivialization of the linearized line bundle. -/
def sectionAction (δ : (Fin r → ℤ) →+ A) (χ : A) (g : DiagonalGroup A)
    (F : CoordinateRing r) (p : AffineSpace r) : ℂ :=
  (characterValue χ g : ℂ) * MvPolynomial.eval (act δ g⁻¹ p) F

/-- [source] CLS2011 [locator] Lemma 14.1.1(b), invariant section.
[status] definition [scope] the transformed coefficient equals the original
polynomial section at every point and every group element. -/
def IsInvariantSection (δ : (Fin r → ℤ) →+ A) (χ : A) (F : CoordinateRing r) : Prop :=
  ∀ g p, sectionAction δ χ g F p = MvPolynomial.eval p F

/-- [source] CLS2011 [locator] Definition 14.1.2.
[status] definition [scope] the literal (G,χ)-semi-invariant polynomial identity. -/
def IsSemiInvariant (δ : (Fin r → ℤ) →+ A) (χ : A) (F : CoordinateRing r) : Prop :=
  ∀ (g : DiagonalGroup A) (p : AffineSpace r),
    MvPolynomial.eval (act δ g p) F = (characterValue χ g : ℂ) * MvPolynomial.eval p F

/-- [source] CLS2011 [locator] Lemma 14.1.1(b), coordinate version.
[status] statement [scope] invariant sections in the chosen trivialization
are exactly the semi-invariant polynomials; no sheaf isomorphism is assumed. -/
def invariantSectionCriterionStatement (δ : (Fin r → ℤ) →+ A) (χ : A)
    (F : CoordinateRing r) : Prop :=
  IsInvariantSection δ χ F ↔ IsSemiInvariant δ χ F

/-- [source] CLS2011 [locator] Definition 14.1.6, principal affine open.
[status] definition [scope] the actual nonvanishing set of the polynomial. -/
def principalOpen (F : CoordinateRing r) : Set (AffineSpace r) :=
  {p | MvPolynomial.eval p F ≠ 0}

/-- [source] CLS2011 [locator] Definition 14.1.6, the orbit of a point.
[status] definition [scope] actual points reached by the specified action. -/
def orbit (δ : (Fin r → ℤ) →+ A) (p : AffineSpace r) : Set (AffineSpace r) :=
  {q | ∃ g : DiagonalGroup A, act δ g p = q}

/-- [source] CLS2011 [locator] Definition 14.1.6(b), isotropy subgroup.
[status] definition [scope] actual stabilizer with the subgroup laws proved. -/
def stabilizer (δ : (Fin r → ℤ) →+ A) (p : AffineSpace r) : Subgroup (DiagonalGroup A) where
  carrier := {g | act δ g p = p}
  one_mem' := act_one δ p
  mul_mem' := by
    intro g h hg hh
    change act δ (g * h) p = p
    change act δ g p = p at hg
    change act δ h p = p at hh
    rw [act_mul, hh, hg]
  inv_mem' := by
    intro g hg
    change act δ (g⁻¹) p = p
    change act δ g p = p at hg
    calc
      act δ (g⁻¹) p = act δ (g⁻¹) (act δ g p) := congrArg (act δ (g⁻¹)) hg.symm
      _ = act δ (g⁻¹ * g) p := (act_mul δ (g⁻¹) g p).symm
      _ = p := by
        have hg' : g⁻¹ * g = 1 := inv_mul_cancel g
        rw [hg', act_one]

/-- [source] CLS2011 [locator] §14.1, Zariski closedness.
[status] definition [scope] an actual common zero set of an ideal in C[x_1,...,x_r]. -/
def IsZariskiClosed (Z : Set (AffineSpace r)) : Prop :=
  ∃ I : Ideal (CoordinateRing r), Z = {p | ∀ F ∈ I, MvPolynomial.eval p F = 0}

/-- [source] CLS2011 [locator] Definition 14.1.6(b), relative closedness.
[status] definition [scope] intersection with a Zariski closed set; this is
not closedness in the classical topology of complex points. -/
def IsRelativelyClosed (Z U : Set (AffineSpace r)) : Prop :=
  ∃ V : Set (AffineSpace r), IsZariskiClosed V ∧ Z = U ∩ V

/-- [source] CLS2011 [locator] Definition 14.1.6(a).
[status] definition [scope] some strictly positive power of χ has a
semi-invariant polynomial nonvanishing at the point. -/
def IsSemistable (δ : (Fin r → ℤ) →+ A) (χ : A) (p : AffineSpace r) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ F : CoordinateRing r,
    IsSemiInvariant δ (d • χ) F ∧ p ∈ principalOpen F

/-- [source] CLS2011 [locator] Definition 14.1.6(b).
[status] definition [scope] includes finite isotropy and closedness of ALL
orbits in the same invariant principal open, as required by the source. -/
def IsStable (δ : (Fin r → ℤ) →+ A) (χ : A) (p : AffineSpace r) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ F : CoordinateRing r,
    IsSemiInvariant δ (d • χ) F ∧ p ∈ principalOpen F ∧
    (stabilizer δ p : Set (DiagonalGroup A)).Finite ∧
    ∀ q ∈ principalOpen F, IsRelativelyClosed (orbit δ q) (principalOpen F)

/-- [source] CLS2011 [locator] Definition 14.1.6(c).
[status] definition [scope] the actual semistable locus. -/
def semistableLocus (δ : (Fin r → ℤ) →+ A) (χ : A) : Set (AffineSpace r) :=
  {p | IsSemistable δ χ p}

/-- [source] CLS2011 [locator] Definition 14.1.6(c).
[status] definition [scope] the actual stable locus. -/
def stableLocus (δ : (Fin r → ℤ) →+ A) (χ : A) : Set (AffineSpace r) :=
  {p | IsStable δ χ p}

/-- [source] CLS2011 [locator] §14.1, positive-degree sections of R_chi.
[status] definition [scope] ideal generated by all positive-character-degree
semi-invariants. This ideal need not be radical and is not the book's squarefree B(χ). -/
def positiveSectionIdeal (δ : (Fin r → ℤ) →+ A) (χ : A) : Ideal (CoordinateRing r) :=
  Ideal.span {F | ∃ d : ℕ, 0 < d ∧ IsSemiInvariant δ (d • χ) F}

/-- [source] CLS2011 [locator] multigrading in (14.2.9).
[status] definition [scope] the actual character degree of a monomial. -/
def monomialDegree (δ : (Fin r → ℤ) →+ A) (a : Fin r →₀ ℕ) : A :=
  δ (fun i => (a i : ℤ))

/-- [source] CLS2011 [locator] equation (14.2.11), B(χ).
[status] definition [scope] generated by squarefree supports of monomials
whose degree is a strictly positive multiple of χ. Clearing denominators
and torsion relates this to the book's virtual-facet formulation. -/
def unstableIdeal (δ : (Fin r → ℤ) →+ A) (χ : A) : Ideal (CoordinateRing r) :=
  Ideal.span {F | ∃ (d : ℕ) (a : Fin r →₀ ℕ), 0 < d ∧
    monomialDegree δ a = d • χ ∧ F = ∏ i ∈ a.support, MvPolynomial.X i}

/-- [source] CLS2011 [locator] Proposition 14.2.21 and equation (14.2.11).
[status] statement [scope] distinguishes the section ideal from its
squarefree radical, with finite-generation and faithful-presentation hypotheses. -/
def unstableRadicalComparisonStatement [AddGroup.FG A]
    (δ : (Fin r → ℤ) →+ A) (χ : A) : Prop :=
  Function.Surjective δ → (positiveSectionIdeal δ χ).radical = unstableIdeal δ χ

/-- [source] CLS2011 [locator] §14.2, Z(χ).
[status] definition [scope] actual common zero set of the constructed unstable ideal. -/
def unstableLocus (δ : (Fin r → ℤ) →+ A) (χ : A) : Set (AffineSpace r) :=
  {p | ∀ F ∈ unstableIdeal δ χ, MvPolynomial.eval p F = 0}

/-- [source] CLS2011 [locator] Corollary 14.2.22, locus clause.
[status] statement [scope] set equality; the geometric quotient clause of
the corollary is a separate, unfinished comparison. -/
def semistableComplementStatement [AddGroup.FG A]
    (δ : (Fin r → ℤ) →+ A) (χ : A) : Prop :=
  Function.Surjective δ → semistableLocus δ χ = (unstableLocus δ χ)ᶜ

/-- [source] CLS2011 [locator] polynomial criterion used in Proposition 14.2.21.
[status] statement [scope] a monomial of a positive character multiple
uses only coordinates that are nonzero at the point. Finite generation
and faithful character presentation are retained explicitly. -/
def semistableMonomialStatement [AddGroup.FG A]
    (δ : (Fin r → ℤ) →+ A) (χ : A) (p : AffineSpace r) : Prop :=
  Function.Surjective δ →
    (IsSemistable δ χ p ↔ ∃ (d : ℕ) (a : Fin r →₀ ℕ),
      0 < d ∧ monomialDegree δ a = d • χ ∧ ∀ i, a i ≠ 0 → p i ≠ 0)

end Toric.FullBook.DiagonalGIT
