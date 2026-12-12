module

public import Toric.FullBook.AmpleSectionOpens

/-! # The actual affine-section-open definition of an ample invertible sheaf

This records Stacks properties, definition-ample, independently of the book's
complete-linear-system definition. Nonvanishing opens and positive tensor
powers are the existing actual sheaf constructions. Their comparison is a
target theorem, not an identification by definition.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry

namespace Toric.FullBook.AmpleSectionDefinition

variable (X : Scheme) (F : X.Modules)

/-- [source] StacksProject [locator] properties.tex, definition-ample.
[relation] an ACTUAL invertible module sheaf on a quasi-compact scheme admits, at EVERY point, a section of a STRICTLY POSITIVE actual tensor power whose actual nonvanishing open is affine and contains that point.
[status] definition [scope] CompactSpace is quasi-compactness of the actual underlying scheme space; no Hausdorffness is added. Sections of tensor powers are arbitrary global sections, not only pure powers of one chosen section. -/
def IsAmple : Prop :=
  SheafFoundations.Invertible X F ∧ CompactSpace X ∧
  ∀ x : X, ∃ k : ℕ, 0 < k ∧
    ∃ s : Γ(Toric.CartierTensorStatements.tensorPower X F k, ⊤),
      x ∈ SectionPowers.nonvanishing X (Toric.CartierTensorStatements.tensorPower X F k) s ∧
      IsAffineOpen (SectionPowers.nonvanishing X (Toric.CartierTensorStatements.tensorPower X F k) s)

variable (b : X ⟶ Spec (CommRingCat.of ℂ))

/-- [source] StacksProject; CLS2011 [locator] definition-ample and the complete-linear-system definition6.1.9 over a point.
[relation] the ACTUAL affine-section-open definition agrees with the book's ACTUAL positive-tensor-power complete-system embedding criterion on a NONEMPTY proper finite-type complex scheme.
[status] statement; unproved [scope] nonemptiness is needed because the book model uses a nonempty complete section basis; finite type and properness are explicit. No toric, smoothness or integrality condition is added to this sheaf comparison. -/
def completeSystemComparisonStatement : Prop :=
  Nonempty X → RelativeProjective.FiniteTypeOverComplex b → AlgebraicGeometry.IsProper b →
    (IsAmple X F ↔ VeryAmple.IsAmple X b F)

variable [IsIntegral X]

/-- [source] StacksProject; CLS2011 [locator] definition-ample and Cartier ample definition6.1.9(b), needed by Theorem6.2.8.
[relation] the ACTUAL Cartier divisor sheaf satisfies Stacks affine-section-open ampleness iff the SAME original Cartier divisor is ample by the book's complete-linear-system definition.
[status] statement; unproved [scope] uses the actual Cartier sheaf and its actual tensor/Cartier comparison; nonemptiness, finite type and properness remain explicit. -/
def cartierComparisonStatement (D : Toric.CartierDivisorStatements.CartierDivisor X) : Prop :=
  Nonempty X → RelativeProjective.FiniteTypeOverComplex b → AlgebraicGeometry.IsProper b →
    (IsAmple X (Toric.CartierSheafStatements.cartierSheaf X D) ↔
      VeryAmple.IsAmpleDivisor X b D)

end Toric.FullBook.AmpleSectionDefinition
