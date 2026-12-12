module

public import Toric.FullBook.DisjointCurveIntersections

/-! # Actual curve intersections of Weil divisors Cartier near the original curve -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ToricBoundaryStatements
open Toric.CartierDivisorStatements Toric.CartierSheafStatements Toric.CartierWeilStatements

namespace Toric.FullBook.LocalWeilCurveIntersections

section General

variable (X : CompleteCurves.Ambient) (C : CompleteCurves.Curve X)
variable (N : CompleteCurves.Normalization X C)
local instance : IsIntegral X.scheme := X.integral
local instance : IsLocallyNoetherian X.scheme := CompleteCurves.locallyNoetherian X

/-- [source] CLS2011; Stacks divisors [locator] the open-neighborhood argument of Exercise 6.4.1; local Cartier/Weil comparison near the curve.
[relation] an ACTUAL original open subscheme contains the ENTIRE original curve, and the ORIGINAL normalization/inclusion map factors through its ACTUAL open inclusion.
[status] structure definition [scope] the factor is constrained by the original scheme map, not an arbitrary map from a curve. Original open integrality and factor existence are conclusions below. -/
structure Neighborhood where
  opens : X.scheme.Opens
  contains : (C.support : Set X.scheme) ⊆ (opens : Set X.scheme)
  integral : IsIntegral opens.toScheme
  factor : (CompleteCurves.normalizedCurve X C N).scheme ⟶ opens.toScheme
  over : factor ≫ opens.ι = CurveIntersections.toAmbient X C N

variable (V : Neighborhood X C N)

/-- [source] CLS2011 [locator] the ORIGINAL normalization map restricted to the actual support-complement neighborhood in Exercise 6.4.1.
[relation] any factor through the SAME original open inclusion is the EXACT same original factor.
[status] proved [scope] uniqueness follows from the actual open immersion being a monomorphism, preventing replacement by a different parametrized curve map. -/
theorem factor_unique (f : (CompleteCurves.normalizedCurve X C N).scheme ⟶ V.opens.toScheme)
    (hf : f ≫ V.opens.ι = CurveIntersections.toAmbient X C N) : f = V.factor := by
  apply (cancel_mono V.opens.ι).1
  exact hf.trans V.over.symm

/-- [source] CLS2011; Stacks divisors [locator] the actual local Cartier representative used near the curve in Exercise 6.4.1.
[relation] the ORIGINAL Cartier-divisor type on the ORIGINAL actual open, using its fixed integral structure proof.
[status] construction [scope] only a type alias fixing the actual native germ quotient; no abstract group of formal divisor labels is substituted. -/
def LocalDivisor := letI := V.integral; CartierDivisor V.opens.toScheme

/-- [source] CLS2011; Stacks divisors [locator] actual Cartier/Weil representative compatibility in the open-neighborhood argument of Exercise 6.4.1.
[relation] at EVERY original open scheme point, the local Cartier order is EXACTLY the restriction of the ORIGINAL Weil coefficient on X.
[status] definition [scope] equality on actual scheme points fixes the represented divisor, rather than just its numerical degree or an unrelated class. -/
def Represents (D : AlgebraicCycle.weilDivisors X.scheme ℤ) (A : LocalDivisor X C N V) : Prop :=
  letI := V.integral
  ∀ y : V.opens.toScheme, cartierCoefficient V.opens.toScheme A y = D.val (V.opens.ι y)

/-- [source] CLS2011 [locator] the zero divisor on the original support complement in Exercise 6.4.1.
[relation] the ACTUAL zero Cartier divisor on the ORIGINAL open neighborhood.
[status] construction [scope] the claim that this zero divisor represents the original Weil divisor near the curve is a separate explicit conclusion. -/
def zero : LocalDivisor X C N V :=
  letI := V.integral
  (0 : CartierDivisor V.opens.toScheme)

/-- [source] CLS2011; Stacks varieties [locator] Exercise 6.4.1 local-neighborhood interpretation; definition-degree-invertible-sheaf.
[relation] the degree of the ACTUAL pullback of the ORIGINAL local Cartier sheaf along the UNIQUE factor of the ORIGINAL normalization/inclusion map.
[status] construction [scope] this extends the original geometric intersection expression to Weil divisors Cartier near the curve WITHOUT assuming they are globally Q-Cartier. Neither a degree map nor an assigned zero is an input. -/
def number (A : LocalDivisor X C N V) : ℤ :=
  letI := V.integral
  CurveLineBundleDegrees.degree (CompleteCurves.normalizedCurve X C N)
    ((Scheme.Modules.pullback V.factor).obj (cartierSheaf V.opens.toScheme A))

/-- [source] CLS2011; Stacks divisors/varieties [locator] well-definedness of the local-neighborhood intersection expression required in Exercise 6.4.1(b).
[relation] ANY two actual original open Cartier representatives of the SAME original Weil divisor have the SAME actual normalization-pullback cohomological degree.
[status] statement; unproved [scope] original coefficient equalities and exact original factor maps are required; arbitrary local divisors or numerical identifications cannot replace them. -/
def independenceStatement : Prop := ∀ (D : AlgebraicCycle.weilDivisors X.scheme ℤ)
  (V W : Neighborhood X C N) (A : LocalDivisor X C N V) (B : LocalDivisor X C N W),
    Represents X C N V D A → Represents X C N W D B →
      number X C N V A = number X C N W B

/-- [source] CLS2011 [locator] compatibility with the ORIGINAL globally Cartier pairing in Definition 6.3.6 and Exercise 6.4.1(a).
[relation] when the local original Cartier coefficients are the restriction of an ORIGINAL global Cartier divisor, the ACTUAL local degree equals the already constructed ORIGINAL global normalization-pullback intersection.
[status] statement; unproved [scope] both expressions use the SAME original normalized curve and original inclusion map. -/
def globalComparisonStatement : Prop := ∀ (D : CartierDivisor X.scheme)
  (V : Neighborhood X C N) (A : LocalDivisor X C N V),
    (letI := V.integral
      ∀ y : V.opens.toScheme, cartierCoefficient V.opens.toScheme A y =
        cartierCoefficient X.scheme D (V.opens.ι y)) →
      number X C N V A = CurveIntersections.number X C N D

end General

section Toric

variable {n : ℕ} (fan : FiniteRationalFan n) (R : RayEnumeration fan)
variable (h : HasColimit (chartDiagram ℂ fan)) (G : ToricAmbientVarieties.Geometry fan h)
variable [IsIntegral (ToricAmbientVarieties.ambient fan h G).scheme]

/-- [source] CLS2011 [locator] Exercise 6.4.1(b), WITHOUT a hidden global Q-Cartier hypothesis.
[relation] if the ORIGINAL ray and wall have no common cone, the ORIGINAL ray support is disjoint from the ORIGINAL wall curve; its exact actual support-complement open carries a ZERO Cartier representative of the ORIGINAL ray divisor, and EVERY actual near-curve Cartier representative has ZERO original cohomological intersection.
[status] statement; unproved [scope] original wall geometry, normalization, integral open and unique original factor-map existence are conclusions. No simpliciality, convex support, completeness or global Q-Cartier assumption is added. -/
def toricStatement : Prop :=
  DisjointCurveIntersections.rayWallDisjointStatement fan R h ∧
  ∃ hc : rayCodimensionStatement ℂ fan h R,
    ∀ (W : ToricWalls.Wall fan) (ρ : Fin R.count),
      DisjointCurveIntersections.NoCommonCone fan R W ρ →
      ∃ P : ToricWallCurves.Properties fan h W,
        let C := ToricWallCurves.curve fan h W G P
        Nonempty (CompleteCurves.Normalization (ToricAmbientVarieties.ambient fan h G) C) ∧
        ∀ N : CompleteCurves.Normalization (ToricAmbientVarieties.ambient fan h G) C,
          ∃ V : Neighborhood (ToricAmbientVarieties.ambient fan h G) C N,
            (V.opens : Set (ToricAmbientVarieties.ambient fan h G).scheme) =
              (rayClosedSet ℂ fan h R ρ)ᶜ ∧
            Represents (ToricAmbientVarieties.ambient fan h G) C N V
              (DisjointCurveIntersections.rayWeil fan R h G hc ρ)
              (zero (ToricAmbientVarieties.ambient fan h G) C N V) ∧
            ∀ (V' : Neighborhood (ToricAmbientVarieties.ambient fan h G) C N)
                (A : LocalDivisor (ToricAmbientVarieties.ambient fan h G) C N V'),
              Represents (ToricAmbientVarieties.ambient fan h G) C N V'
                (DisjointCurveIntersections.rayWeil fan R h G hc ρ) A →
                number (ToricAmbientVarieties.ambient fan h G) C N V' A = 0

/-- [source] CLS2011 [locator] the unrestricted original-fan statement of Exercise 6.4.1(b).
[relation] ORIGINAL fan/ray input yields actual original geometry and ALL precise support-disjoint/local-Cartier/zero-degree conclusions, even without global Q-Cartier ray divisors.
[status] statement; unproved [scope] this is the explicit actual local-near-curve extension needed to read the source without adding global simpliciality. All original geometric and technical witnesses are conclusions. -/
def originalInputStatement : Prop := ∃ h : HasColimit (chartDiagram ℂ fan),
  ∃ G : ToricAmbientVarieties.Geometry fan h,
    letI : IsIntegral (ToricAmbientVarieties.ambient fan h G).scheme :=
      (ToricAmbientVarieties.ambient fan h G).integral
    toricStatement fan R h G

end Toric

end Toric.FullBook.LocalWeilCurveIntersections
