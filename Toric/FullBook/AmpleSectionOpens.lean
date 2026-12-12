module

public import Toric.FullBook.SectionPowers
public import Toric.FullBook.VeryAmple
public import Toric.FullBook.RelativeAmpleness

/-! # The marked-section embedding and affine nonvanishing sets in Exercise 7.3.6 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry

namespace Toric.FullBook.AmpleSectionOpens

variable (X : Scheme) (b : X ⟶ Spec (CommRingCat.of ℂ)) (F : X.Modules)

/-- [source] CLS2011 [locator] the basis beginning with s in Exercise 7.3.6(a).
[relation] the actual complete section basis, with s as its zeroth vector, its prescribed closed embedding, and the exact coordinate-open identity.
[status] structure definition [scope] all local projective-map equations are retained; an arbitrary unrelated embedding is not enough. -/
structure MarkedEmbedding (s : Γ(F, ⊤)) where
  dimension : ℕ
  basis : Module.Basis (Fin (dimension + 1)) ℂ (LineBundleSections.GlobalSections X b F)
  first : LineBundleSections.globalSectionEquiv X b F (basis 0) = s
  coefficients : LinearSystemMaps.LocalData X F (VeryAmple.completeBasisSections X b F basis)
  noBasepoint : LinearSystemMaps.HasNoBasepoint X F (VeryAmple.completeBasisSections X b F basis)
  map : X ⟶ ProjectiveLineBundleData.Base dimension
  closed : IsClosedImmersion map
  over : map ≫ ProjectiveGeometry.projectiveProjection ℂ dimension = b
  local_formula : ∀ i, (coefficients.opens i).ι ≫ map =
    LinearSystemMaps.localMap X b F (VeryAmple.completeBasisSections X b F basis) coefficients i
  first_open : SectionPowers.nonvanishing X F s = map ⁻¹ᵁ ProjectiveLineBundleData.chart dimension 0

/-- [source] CLS2011 [locator] the hint to Exercise 7.3.6(a).
[relation] any nonzero global section can be the first vector of a complete basis realizing the specified closed embedding.
[status] statement; unproved [scope] the variety setting is expressed by finite type over C and properness. -/
def markedEmbeddingStatement : Prop := RelativeProjective.FiniteTypeOverComplex b → IsProper b →
  VeryAmple.IsVeryAmple X b F → ∀ s : Γ(F, ⊤), s ≠ 0 → Nonempty (MarkedEmbedding X b F s)

/-- [source] CLS2011 [locator] Exercise 7.3.6(a).
[relation] the actual nonvanishing open of a section of a very ample line bundle is affine.
[status] statement; unproved [scope] the zero section is allowed as well, giving the empty affine open. -/
def veryAmpleAffineStatement : Prop := RelativeProjective.FiniteTypeOverComplex b → IsProper b →
  VeryAmple.IsVeryAmple X b F → ∀ s : Γ(F, ⊤), IsAffineOpen (SectionPowers.nonvanishing X F s)

/-- [source] CLS2011 [locator] Exercise 7.3.6(b), choose k with L^k very ample.
[relation] the very ample positive tensor power and the original section have the same nonvanishing open.
[status] statement; unproved [scope] powers are the actual recursive section tensors, and k is strictly positive. -/
def powerReductionStatement : Prop := SheafFoundations.Invertible X F →
  VeryAmple.IsAmple X b F → ∀ s : Γ(F, ⊤),
    ∃ k : ℕ, 0 < k ∧ VeryAmple.IsVeryAmple X b (Toric.CartierTensorStatements.tensorPower X F k) ∧
      SectionPowers.nonvanishing X (Toric.CartierTensorStatements.tensorPower X F k)
        (SectionPowers.sectionPower X F s k) = SectionPowers.nonvanishing X F s

/-- [source] CLS2011 [locator] Exercise 7.3.6(b) and Proposition 7.A.6(a) over a point.
[relation] the actual nonvanishing open of every section of an ample line bundle is affine.
[status] statement; unproved [scope] ampleness is the complete-linear-system definition, not a substituted affineness assumption. -/
def ampleAffineStatement : Prop := RelativeProjective.FiniteTypeOverComplex b → IsProper b →
  SheafFoundations.Invertible X F → VeryAmple.IsAmple X b F →
    ∀ s : Γ(F, ⊤), IsAffineOpen (SectionPowers.nonvanishing X F s)

end Toric.FullBook.AmpleSectionOpens
