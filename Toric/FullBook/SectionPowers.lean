module

public import Toric.FullBook.LineBundleSections
public import Toric.CartierTensorStatements

/-! # Actual powers of a section and their nonvanishing opens -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry

namespace Toric.FullBook.SectionPowers

variable (X : Scheme) (F : X.Modules)

/-- [source] CLS2011 [locator] s^k in the hint to Exercise 7.3.6(b).
[relation] the actual recursive pure tensor of the original section, with unit section in degree zero.
[status] construction [scope] the target is the actual sheaf tensor power, not an unrelated copy of a section module. -/
def sectionPower (s : Γ(F, ⊤)) : (k : ℕ) → Γ(Toric.CartierTensorStatements.tensorPower X F k, ⊤)
  | 0 => (1 : Γ(X, ⊤))
  | k + 1 => Toric.CartierTensorStatements.tensorSection X
      (Toric.CartierTensorStatements.tensorPower X F k) F ⊤ (sectionPower s k) s

/-- [source] CLS2011 [locator] s^(k+1)=s^k tensor s in Exercise 7.3.6(b).
[relation] the recursion is the specified tensor pairing on sections.
[status] proved [scope] equality in the actual successor tensor-power sheaf. -/
theorem sectionPower_succ (s : Γ(F, ⊤)) (k : ℕ) :
    sectionPower X F s (k + 1) = Toric.CartierTensorStatements.tensorSection X
      (Toric.CartierTensorStatements.tensorPower X F k) F ⊤ (sectionPower X F s k) s := rfl

/-- [source] CLS2011 [locator] the nonzero set in Exercise 7.3.6(a).
[relation] the choice-free actual open defined from all local rank-one frames.
[status] definition reuse [scope] its identification with nonzero fiber values is a separate target. -/
abbrev nonvanishing (s : Γ(F, ⊤)) : X.Opens :=
  Toric.CartierTensorStatements.sectionNonvanishingOpen X F s

/-- [source] CLS2011 [locator] U={x | s(x) != 0} in Exercise 7.3.6(a).
[relation] the constructed open has exactly the original residue-field fiber test.
[status] statement; unproved [scope] this uses points x; the raw TeX bound variable s is a recorded variable-name error. -/
def fiberNonvanishingStatement : Prop := SheafFoundations.Invertible X F →
  ∀ (s : Γ(F, ⊤)) (x : X), x ∈ nonvanishing X F s ↔
    LineBundleSections.fiberValue X F ⊤ x (by simp) s ≠ 0

/-- [source] CLS2011 [locator] the power reduction in Exercise 7.3.6(b).
[relation] every positive pure tensor power has exactly the same nonvanishing open as the original section.
[status] statement; unproved [scope] positivity is essential, since the zeroth power is the unit section. -/
def positivePowerNonvanishingStatement : Prop := SheafFoundations.Invertible X F →
  ∀ (s : Γ(F, ⊤)) (k : ℕ), 0 < k →
    nonvanishing X (Toric.CartierTensorStatements.tensorPower X F k) (sectionPower X F s k) =
      nonvanishing X F s

end Toric.FullBook.SectionPowers
