module

public import Toric.FullBook.GITProj
public import Toric.FullBook.DiagonalSchemeAction
public import Toric.FullBook.GoodQuotients
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Topology.KrullDimension

/-!
# The good quotient and stable quotient statements of CLS 14.1.12

The source is the constructed semistable open subscheme; the target is
the constructed Proj of the actual section ring. Existence of the quotient
map is a proposition, not an input used to pretend it was constructed.
The stable-domain clause compares actual closed complex points with the
original polynomial stability condition.
-/

@[expose] public noncomputable section
namespace Toric.FullBook.GITQuotientStatements

open AlgebraicGeometry CategoryTheory DiagonalGIT DiagonalSchemeAction GITSectionRing
open scoped TensorProduct
universe u
variable {A : Type u} [AddCommGroup A] {r : ℕ}

/-- [source] CLS2011 [locator] §14.1, affine space over the complex field.
[status] definition [scope] the canonical structure morphism from the actual affine scheme. -/
def ambientToBase : affineSpaceScheme (r := r) ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (CoordinateRing r)))

/-- [source] CLS2011 [locator] §14.1, semistable variety over the complex field.
[status] definition [scope] restriction of the actual affine-space structure morphism. -/
def semistableToBase (δ : (Fin r → ℤ) →+ A) (χ : A) :
    semistableScheme δ χ ⟶ Spec (CommRingCat.of ℂ) :=
  (semistableOpen δ χ).ι ≫ ambientToBase

/-- [source] CLS2011 [locator] Proposition 14.1.12(a),(c).
[status] definition [scope] the Proj quotient structure map over C. -/
def quotientToBase (δ : (Fin r → ℤ) →+ A) (χ : A) :
    GITProj.quotient δ χ ⟶ Spec (CommRingCat.of ℂ) :=
  GITProj.structureMap δ χ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (zeroAlgebra δ χ)))

/-- [source] CLS2011 [locator] Proposition 14.1.12(c), restricted action.
[status] definition [scope] the action on the open scheme must commute with
its inclusion and the already constructed ambient diagonal scheme action. -/
def IsRestrictedAction (δ : (Fin r → ℤ) →+ A) (χ : A)
    (ρ : GoodQuotients.Action (DiagonalGroup A) (semistableScheme δ χ)) : Prop :=
  ∀ g, (ρ g).asIso.hom ≫ (semistableOpen δ χ).ι =
    (semistableOpen δ χ).ι ≫ (schemeEquiv δ g).hom

/-- [source] CLS2011 [locator] Proposition 14.1.12(c).
[status] definition [scope] actual action and actual quotient morphism,
with the three good-quotient conditions and compatibility over C. A value
of this structure is not assumed to exist; existence is the next proposition. -/
structure GoodQuotientPresentation (δ : (Fin r → ℤ) →+ A) (χ : A) where
  action : GoodQuotients.Action (DiagonalGroup A) (semistableScheme δ χ)
  restricts : IsRestrictedAction δ χ action
  map : semistableScheme δ χ ⟶ GITProj.quotient δ χ
  good : GoodQuotients.IsGoodQuotient action map
  over_base : map ≫ quotientToBase δ χ = semistableToBase δ χ

/-- [source] CLS2011 [locator] Proposition 14.1.12(c).
[status] statement [scope] existence of the good quotient map onto the
specific Proj scheme, including its actual restricted action and base morphism. -/
def goodQuotientStatement [AddGroup.FG A] (δ : (Fin r → ℤ) →+ A) (χ : A) : Prop :=
  Function.Surjective δ → Nonempty (GoodQuotientPresentation δ χ)

/-- [source] CLS2011 [locator] Proposition 14.1.12(d), the stable open domain.
[status] definition [scope] actual inclusion of the inverse image of an
open in the quotient, all the way into the ambient affine scheme. -/
def openDomainInclusion {δ : (Fin r → ℤ) →+ A} {χ : A}
    (P : GoodQuotientPresentation δ χ) (U : (GITProj.quotient δ χ).Opens) :
    (P.map ⁻¹ᵁ U).toScheme ⟶ affineSpaceScheme (r := r) :=
  (P.map ⁻¹ᵁ U).ι ≫ (semistableOpen δ χ).ι

/-- [source] CLS2011 [locator] Proposition 14.1.12(d), geometric stable quotient.
[status] statement [scope] a nonempty open of the actual Proj has preimage
exactly the stable complex points, with a geometric quotient and an action
that is the restriction of the already specified semistable action. -/
def stableGeometricQuotientStatement [AddGroup.FG A] {δ : (Fin r → ℤ) →+ A} {χ : A}
    (P : GoodQuotientPresentation δ χ) : Prop :=
  Function.Surjective δ → (stableLocus δ χ).Nonempty →
    ∃ U : (GITProj.quotient δ χ).Opens, (U : Set (GITProj.quotient δ χ)).Nonempty ∧
      Dense (U : Set (GITProj.quotient δ χ)) ∧
      ∃ ρ : GoodQuotients.Action (DiagonalGroup A) (P.map ⁻¹ᵁ U).toScheme,
        (∀ g, (ρ g).asIso.hom ≫ (P.map ⁻¹ᵁ U).ι =
          (P.map ⁻¹ᵁ U).ι ≫ (P.action g).asIso.hom) ∧
        GoodQuotients.IsGeometricQuotient ρ (P.map ∣_ U) ∧
        (∀ p : AffineSpace r, IsStable δ χ p ↔
          point p ∈ Set.range (openDomainInclusion P U))

/-- [source] CLS2011 [locator] Proposition 14.1.12(d), dimension of a diagonal group.
[status] definition [scope] rank of the actual character group via rational scalar extension. -/
def characterRank (A : Type u) [AddCommGroup A] : ℕ :=
  Module.finrank ℚ (ℚ ⊗[ℤ] A)

/-- [source] CLS2011 [locator] Proposition 14.1.12(d), dimension clause.
[status] statement [scope] actual topological Krull dimension of the Proj,
with addition avoiding truncated subtraction of natural-number dimensions. -/
def dimensionStatement [AddGroup.FG A] (δ : (Fin r → ℤ) →+ A) (χ : A) : Prop :=
  Function.Surjective δ → (stableLocus δ χ).Nonempty →
    topologicalKrullDim (GITProj.quotient δ χ) + (characterRank A : WithBot ℕ∞) =
      (r : WithBot ℕ∞)

end Toric.FullBook.GITQuotientStatements
