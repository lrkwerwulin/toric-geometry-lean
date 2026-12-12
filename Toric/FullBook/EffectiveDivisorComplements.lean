module

public import Toric.FullBook.AmpleSectionOpens
public import Toric.FullBook.WeilDivisors
public import Toric.CartierWeilStatements

/-! # The canonical section 1 and the affine complement of an ample effective divisor -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry
open Toric.CartierDivisorStatements Toric.CartierSheafStatements Toric.CartierAmplenessStatements

namespace Toric.FullBook.EffectiveDivisorComplements

variable (X : Scheme) [IsIntegral X] (D : CartierDivisor X)

/-- [source] CLS2011 [locator] 1 in Gamma(X,O(D)), Exercise 7.3.6(c).
[relation] the constant rational function one is an actual Cartier section of an effective divisor.
[status] proved construction [scope] regularity is transferred between actual local equations using their quotient-germ equality. -/
def oneSection (hD : IsEffectiveCartier X D) : cartierSections X D ⊤ := by
  refine ⟨fun _ => 1, ⟨fun _ _ => rfl, ?_⟩⟩
  intro x f hf
  let q := localEquationAt X D x.val
  have hg : quotientGerm X x.val f = quotientGerm X x.val q.equation :=
    hf.trans (q.represents x.val q.mem).symm
  exact (sameCartierGermRegularIff X x.val f q.equation hg 1).mpr (by
    simpa [q] using hD x.val)

/-- [source] CLS2011 [locator] the support of a Cartier divisor in Exercise 7.3.6(c).
[relation] points where a local defining rational equation fails to be a local-ring unit.
[status] definition [scope] this is the Cartier support; comparison with the actual Weil-cycle support is stated separately. -/
def support : Set X := {x | ¬ RegularUnitValue X x ((localEquationAt X D x).equation : X.functionField)}

/-- [source] CLS2011 [locator] X minus Supp(D), Exercise 7.3.6(c).
[relation] the actual open constructed from the canonical section one.
[status] construction [scope] its carrier equality with the support complement is proved next. -/
def complement (hD : IsEffectiveCartier X D) : X.Opens :=
  nonvanishingOpen X D (oneSection X D hD)

/-- [source] CLS2011 [locator] Exercise 7.3.6(c).
[relation] the nonvanishing set of the canonical section one is exactly X minus the Cartier support.
[status] proved [scope] uses the actual local-unit description, not nonzeroness in the function field. -/
theorem complement_carrier (hD : IsEffectiveCartier X D) :
    (complement X D hD : Set X) = (support X D)ᶜ := by
  ext x
  simpa [complement, SectionNonvanishing, oneSection, support] using
    (mem_nonvanishingOpen_iff X D (oneSection X D hD) x)

/-- [source] CLS2011 [locator] the two nonvanishing descriptions in Exercise 7.3.6(c).
[relation] the Cartier-section open agrees with the general line-bundle section open for the same canonical section.
[status] statement; unproved [scope] the two opens were constructed independently. -/
def sectionOpenComparisonStatement (hD : IsEffectiveCartier X D) : Prop :=
  SectionPowers.nonvanishing X (cartierSheaf X D) (oneSection X D hD) = complement X D hD

variable (b : X ⟶ Spec (CommRingCat.of ℂ))

/-- [source] CLS2011 [locator] the conclusion of Exercise 7.3.6.
[relation] an ample effective Cartier divisor on a complete normal variety has an affine open complement.
[status] statement; unproved [scope] ampleness is the original positive-multiple complete-linear-system definition. -/
def affineComplementStatement : Prop := RelativeProjective.FiniteTypeOverComplex b → IsProper b →
  (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    ∀ hD : IsEffectiveCartier X D, VeryAmple.IsAmpleDivisor X b D → IsAffineOpen (complement X D hD)

variable [IsLocallyNoetherian X]

/-- [source] CLS2011 [locator] Supp(D) as a Weil divisor in Exercise 7.3.6(c).
[relation] the actual Cartier support agrees with the support of its actual associated Weil cycle on a normal variety.
[status] statement; unproved [scope] local finiteness is the explicit input required to construct that cycle. -/
def weilSupportComparisonStatement
    (hLF : LocallyFiniteSupport (Toric.CartierWeilStatements.cartierCoefficient X D)) : Prop :=
  WeilDivisors.IsNormal X → support X D =
    WeilDivisors.support X (Toric.CartierWeilStatements.cartierWeilDivisor X D hLF)

/-- [source] CLS2011 [locator] Exercise 7.3.6, the original Weil-support wording.
[relation] the exact support complement of the associated effective Weil divisor is an affine open.
[status] statement; unproved [scope] the open, Cartier-effectivity witness and canonical section comparison are conclusions. -/
def fullWeilComplementStatement
    (hLF : LocallyFiniteSupport (Toric.CartierWeilStatements.cartierCoefficient X D)) : Prop :=
  RelativeProjective.FiniteTypeOverComplex b → IsProper b → WeilDivisors.IsNormal X →
    WeilDivisors.IsEffective X (Toric.CartierWeilStatements.cartierWeilDivisor X D hLF) →
    VeryAmple.IsAmpleDivisor X b D →
      ∃ hD : IsEffectiveCartier X D, IsAffineOpen (complement X D hD) ∧
        (complement X D hD : Set X) =
          (WeilDivisors.support X (Toric.CartierWeilStatements.cartierWeilDivisor X D hLF))ᶜ ∧
        sectionOpenComparisonStatement X D hD

end Toric.FullBook.EffectiveDivisorComplements
