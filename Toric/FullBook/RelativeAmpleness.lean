module

public import Toric.FullBook.RelativeProjectiveStatements
public import Toric.FullBook.CoherentSheaves
public import Toric.CartierTensorStatements

/-! # CLS 7.2.5 and Appendix 7.A

Absolute ampleness is the eventual global generation condition on every
coherent sheaf. Relative ampleness is its affine-cover version. The book's
f-ampleness is separately defined through powers and projective embeddings;
their equivalence for proper maps is an unproved theorem statement.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Toric.FullBook.RelativeProjective

namespace Toric.FullBook.RelativeAmpleness

variable {X Y : Scheme} (f : X ⟶ Y) (bY : Y ⟶ complexPoint)

/-- [source] CLS2011 [locator] Definition 7.A.1.
[relation] eventual global generation after tensoring every actual coherent sheaf by powers of the line bundle.
[status] definition [scope] coherent means finite type quasi-coherent on a locally noetherian scheme; natural k0 is equivalent to an integer threshold for nonnegative powers. -/
def IsAbsolutelyAmple (F : X.Modules) : Prop :=
  IsLocallyNoetherian X ∧ SheafFoundations.Invertible X F ∧
    ∀ G : X.Modules, CoherentSheaves.IsCoherent X G →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → SheafFoundations.GeneratedByGlobals X
      (Toric.CartierTensorStatements.tensorSheaf X G (Toric.CartierTensorStatements.tensorPower X F k))

/-- [source] StacksProject [locator] properties.tex, definition-ample; CLS2011, paragraph after 7.A.1.
[relation] quasi-compactness and affine positive-power nonvanishing neighborhoods of every point.
[status] definition [scope] this independent geometric definition is compared with 7.A.1 below, rather than identified by assumption. -/
def IsAffineNonvanishingAmple (F : X.Modules) : Prop :=
  SheafFoundations.Invertible X F ∧ IsCompact (Set.univ : Set X) ∧
    ∀ x : X, ∃ (k : ℕ) (_ : 0 < k)
      (s : Γ(Toric.CartierTensorStatements.tensorPower X F k, ⊤)),
      x ∈ Toric.CartierTensorStatements.sectionNonvanishingOpen X
        (Toric.CartierTensorStatements.tensorPower X F k) s ∧
      IsAffineOpen (Toric.CartierTensorStatements.sectionNonvanishingOpen X
        (Toric.CartierTensorStatements.tensorPower X F k) s)

/-- [source] CLS2011; StacksProject [locator] paragraph after Definition 7.A.1; properties.tex, proposition-characterize-ample.
[relation] the geometric affine-neighborhood criterion equals eventual global generation against every coherent sheaf.
[status] statement; unproved [scope] finite type over C supplies the noetherian and quasi-compact setting required for this comparison. -/
def absoluteCriterionStatement (bX : X ⟶ complexPoint) (F : X.Modules) : Prop :=
  FiniteTypeOverComplex bX → (IsAbsolutelyAmple F ↔ IsAffineNonvanishingAmple F)

/-- [source] CLS2011; StacksProject [locator] Definition 7.A.2; morphisms.tex, definition-relatively-ample.
[relation] the restriction of one fixed line bundle is absolutely ample on every inverse image in an affine open cover.
[status] definition [scope] this is the literal CLS affine-cover version; comparisons are restricted to finite type complex schemes. -/
def IsRelativelyAmple (F : X.Modules) : Prop :=
  SheafFoundations.Invertible X F ∧ ∃ C : Set Y.Opens,
    sSup C = ⊤ ∧ ∀ U ∈ C, IsAffineOpen U ∧
      IsAbsolutelyAmple (restrictedSheaf f F U)

/-- [source] StacksProject [locator] morphisms.tex, definition-relatively-ample.
[relation] a quasi-compact map and geometric ampleness over every affine target open.
[status] definition [scope] preserves Stacks' every-open quantifier and quasi-compactness, rather than silently replacing them by the CLS cover convention. -/
def IsStacksRelativelyAmple (F : X.Modules) : Prop :=
  SheafFoundations.Invertible X F ∧ QuasiCompact f ∧
    ∀ U : Y.Opens, IsAffineOpen U → IsAffineNonvanishingAmple (restrictedSheaf f F U)

/-- [source] CLS2011; StacksProject [locator] Definition 7.A.2; morphisms.tex, lemma-characterize-relatively-ample.
[relation] comparison of the exact Stacks and CLS relative-ampleness definitions.
[status] statement; unproved [scope] finite type over C gives the intended noetherian context for the coherent-sheaf criterion. -/
def stacksComparisonStatement (F : X.Modules) : Prop :=
  FiniteTypeOverComplex bY → FiniteTypeOverComplex (f ≫ bY) →
    (IsRelativelyAmple f F ↔ IsStacksRelativelyAmple f F)

/-- [source] CLS2011 [locator] Definition 7.2.5(a), line-bundle formulation.
[relation] projectivity with respect to the specified line bundle for a proper morphism.
[status] definition [scope] includes properness explicitly; comparison with O(D) is not silently assumed. -/
def IsVeryAmple (F : X.Modules) : Prop := IsProper f ∧ IsProjectiveWith f bY F

/-- [source] CLS2011 [locator] Definition 7.2.5(b), line-bundle formulation.
[relation] some positive tensor power is f-very ample.
[status] definition [scope] keeps both the invertible-sheaf hypothesis and the positive exponent. -/
def IsAmple (F : X.Modules) : Prop :=
  SheafFoundations.Invertible X F ∧ ∃ k : ℕ, 0 < k ∧
    IsVeryAmple f bY (Toric.CartierTensorStatements.tensorPower X F k)

/-- [source] CLS2011 [locator] Theorem 7.A.4, equivalence of (b) and (c).
[relation] the positive-power clause follows from the definition once properness and invertibility are supplied.
[status] proved [scope] this proves only (b) iff (c); the equivalence with relative ampleness remains a separate theorem target. -/
theorem ample_iff_positive_power (F : X.Modules) (hf : IsProper f)
    (hF : SheafFoundations.Invertible X F) :
    IsAmple f bY F ↔ ∃ k : ℕ, 0 < k ∧
      IsProjectiveWith f bY (Toric.CartierTensorStatements.tensorPower X F k) := by
  simp [IsAmple, IsVeryAmple, hf, hF]

/-- [source] CLS2011; StacksProject [locator] Proposition 7.A.6(a); modules.tex, nonvanishing of a section.
[relation] the existing open construction agrees with nonzero value in the actual residue-field fiber.
[status] statement; unproved [scope] this ties the local-frame construction to the precise set denoted X_s in the source. -/
def nonvanishingFiberStatement (F : X.Modules) (s : Γ(F, ⊤)) : Prop :=
  SheafFoundations.Invertible X F → ∀ x : X,
    x ∈ Toric.CartierTensorStatements.sectionNonvanishingOpen X F s ↔
      LineBundleSections.fiberValue X F ⊤ x (by simp) s ≠ 0

/-- [source] CLS2011 [locator] Definition 7.2.5(a), Cartier divisor clause.
[relation] the actual Cartier sheaf O_X(D) is f-very ample.
[status] definition [scope] uses the integral-scheme Cartier-divisor and Cartier-sheaf constructions already in the project. -/
def IsVeryAmpleDivisor [IsIntegral X] (D : Toric.CartierDivisorStatements.CartierDivisor X) : Prop :=
  IsVeryAmple f bY (Toric.CartierSheafStatements.cartierSheaf X D)

/-- [source] CLS2011 [locator] Definition 7.2.5(b), Cartier divisor clause.
[relation] a positive integral multiple kD is f-very ample.
[status] definition [scope] the divisor multiple is taken in the actual Cartier-divisor group. -/
def IsAmpleDivisor [IsIntegral X] (D : Toric.CartierDivisorStatements.CartierDivisor X) : Prop :=
  ∃ k : ℕ, 0 < k ∧ IsVeryAmpleDivisor f bY (k • D)

/-- [source] CLS2011 [locator] Definition 7.2.5, agreement of divisor and line-bundle ampleness.
[relation] positive divisor multiples agree with positive tensor powers for ampleness.
[status] statement; unproved [scope] requires the genuine O(kD)-tensor-power comparison, not a definition of O(kD) by this assertion. -/
def divisorComparisonStatement [IsIntegral X]
    (D : Toric.CartierDivisorStatements.CartierDivisor X) : Prop :=
  IsAmpleDivisor f bY D ↔ IsAmple f bY (Toric.CartierSheafStatements.cartierSheaf X D)

/-- [source] CLS2011 [locator] Proposition 7.A.3.
[relation] on an affine target, relative and absolute ampleness coincide.
[status] statement; unproved [scope] actual finite type complex schemes and an invertible sheaf; the coherent-sheaf definition is not replaced by projectivity. -/
def affineComparisonStatement (F : X.Modules) : Prop :=
  FiniteTypeOverComplex bY → FiniteTypeOverComplex (f ≫ bY) → IsAffine Y →
    SheafFoundations.Invertible X F → (IsRelativelyAmple f F ↔ IsAbsolutelyAmple F)

/-- [source] CLS2011 [locator] Theorem 7.A.4, all three clauses.
[relation] relative ampleness, the book's f-ampleness and positive-power projectivity agree for a proper morphism.
[status] statement; unproved [scope] no equivalence is built into the relative-ampleness definition. -/
def properComparisonStatement (F : X.Modules) : Prop :=
  FiniteTypeOverComplex bY → FiniteTypeOverComplex (f ≫ bY) → IsProper f →
    SheafFoundations.Invertible X F →
    (IsRelativelyAmple f F ↔ IsAmple f bY F) ∧
    (IsAmple f bY F ↔ ∃ k : ℕ, 0 < k ∧
      IsProjectiveWith f bY (Toric.CartierTensorStatements.tensorPower X F k))

/-- [source] CLS2011 [locator] Proposition 7.A.5.
[relation] f-ampleness can be tested on each member of any specified affine open cover of the target.
[status] statement; unproved [scope] each restriction uses the induced complex structure and the actual pullback of F. -/
def affineCoverStatement (F : X.Modules) (C : Set Y.Opens) : Prop :=
  FiniteTypeOverComplex bY → FiniteTypeOverComplex (f ≫ bY) → IsProper f →
    SheafFoundations.Invertible X F → sSup C = ⊤ → (∀ U ∈ C, IsAffineOpen U) →
    (IsAmple f bY F ↔ ∀ U ∈ C,
      IsAmple (f ∣_ U) (U.ι ≫ bY) (restrictedSheaf f F U))

/-- [source] CLS2011 [locator] Proposition 7.A.6(a).
[relation] the actual nonvanishing open of every global section of an f-ample line bundle is affine.
[status] statement; unproved [scope] target is affine and f is projective; the existing union-of-local-frames nonvanishing construction is reused. -/
def nonvanishingAffineStatement (F : X.Modules) : Prop :=
  FiniteTypeOverComplex bY → IsAffine Y → IsProjective f bY → IsAmple f bY F →
    ∀ s : Γ(F, ⊤), IsAffineOpen (Toric.CartierTensorStatements.sectionNonvanishingOpen X F s)

/-- [source] CLS2011 [locator] Proposition 7.A.6(b).
[relation] all sufficiently high powers are generated by their actual global sections.
[status] statement; unproved [scope] a single uniform threshold works for every later exponent. -/
def highPowerGenerationStatement (F : X.Modules) : Prop :=
  FiniteTypeOverComplex bY → IsAffine Y → IsProjective f bY → IsAmple f bY F →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      SheafFoundations.GeneratedByGlobals X (Toric.CartierTensorStatements.tensorPower X F k)

end Toric.FullBook.RelativeAmpleness
