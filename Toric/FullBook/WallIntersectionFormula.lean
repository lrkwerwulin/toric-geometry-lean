module

public import Toric.FullBook.ToricWallCurves
public import Toric.FullBook.CurveIntersections

/-! # The actual geometric intersection formula of CLS Proposition 6.3.8 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements
open Toric.CartierDivisorStatements Toric.ToricBoundaryStatements Toric.ToricCartierStatements
open Toric.PolytopeSupportStatements

namespace Toric.FullBook.WallIntersectionFormula

variable {n : ℕ} (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram ℂ fan))
variable (G : ToricAmbientVarieties.Geometry fan h)
variable [IsIntegral (gluedFanScheme ℂ fan h)]
variable [IsOpenImmersion (fanTorusInclusion ℂ fan h)]

/-- [source] CLS2011 [locator] Cartier data m_sigma in Proposition 6.3.8 and its proof.
[relation] the ORIGINAL actual Cartier divisor has precisely the rational-character equations chi^(-m_sigma) on EVERY original fan chart.
[status] structure definition [scope] local equations are actual equalities of quotient germs in the original function field. Arbitrary coefficient vectors without the geometric representative condition are not Cartier data here. -/
structure CharacterData (D : CartierDivisor (gluedFanScheme ℂ fan h)) where
  exponent : ConeIndex fan → Lattice n
  represents : ∀ σ : ConeIndex fan,
    RepresentsOn (gluedFanScheme ℂ fan h) D (chartOpen ℂ fan h G.charts σ)
      (rationalCharacterUnit ℂ (fanTorusInclusion ℂ fan h) (-exponent σ))

/-- [source] CLS2011 [locator] the existing Cartier-data assembly of Theorem 4.2.8 used in Proposition 6.3.8.
[relation] the downloaded actual toric Cartier divisor and its PROVED character equations give these exact geometric Cartier data.
[status] construction conditional on the named actual overlap-unit comparison [scope] connects the original project's Cartier assembly, without replacing the original divisor or assuming the intersection formula. -/
def fromLocalCartierData (R : RayEnumeration fan) (a : DivisorCoefficients R)
    (d : LocalCartierData fan R a)
    (hu : localEquationsUnitOnOverlapStatement ℂ fan h R a d G.charts) :
    CharacterData fan h G (toricCartierDivisor ℂ fan h R a d G.charts G.cover hu) where
  exponent := d.linearPart
  represents σ := toricCartier_represents ℂ fan h R a d G.charts G.cover hu σ

variable (W : ToricWalls.Wall fan)

/-- [source] CLS2011 [locator] m_sigma-m_sigma-prime belongs to tau-perp in the proof of Proposition 6.3.8.
[relation] the ORIGINAL character exponents differ by a member of the actual all-real-vector annihilator lattice of the ORIGINAL wall.
[status] statement; unproved [scope] it follows from the actual local quotient-germ representative conditions, rather than being assumed in CharacterData. -/
def differenceAnnihilatesStatement : Prop :=
  ∀ (D : CartierDivisor (gluedFanScheme ℂ fan h)) (d : CharacterData fan h G D),
    d.exponent W.left - d.exponent W.right ∈ OrbitConeStatements.annihilatorLattice W.face.val

/-- [source] CLS2011 [locator] the integer pairing displayed in Proposition 6.3.8.
[relation] pair the difference of the ORIGINAL local Cartier exponents with the actual positively primitive lift from the ORIGINAL wall quotient.
[status] construction [scope] no arbitrary wall coefficient or supplied geometric intersection value is an input. -/
def slope (D : CartierDivisor (gluedFanScheme ℂ fan h)) (d : CharacterData fan h G D)
    (u : ToricWalls.Generator fan W) : ℤ :=
  pairing (d.exponent W.left - d.exponent W.right) u.vector

/-- [source] CLS2011 [locator] Proposition 6.3.8.
[relation] the ORIGINAL geometric normalization-pullback integer intersection on the original canonical wall curve equals the prescribed integer pairing of the original character exponents and positive primitive quotient lift.
[status] statement; unproved [scope] quantifies over every actual Cartier divisor with its actual character equations. No complete-fan, smooth-fan or arbitrary numerical-pairing assumption is added. -/
def formulaStatement (P : ToricWallCurves.Properties fan h W)
    (N : CompleteCurves.Normalization (ToricAmbientVarieties.ambient fan h G)
      (ToricWallCurves.curve fan h W G P)) : Prop :=
  ∀ (D : CartierDivisor (gluedFanScheme ℂ fan h)) (d : CharacterData fan h G D)
    (u : ToricWalls.Generator fan W),
    CurveIntersections.number (ToricAmbientVarieties.ambient fan h G)
      (ToricWallCurves.curve fan h W G P) N D = slope fan h G W D d u

/-- [source] CLS2011 [locator] Proposition 6.3.8 and its preceding wall/complete-curve construction.
[relation] the ORIGINAL wall has a positive primitive quotient lift and its FIXED orbit closure is a smooth complete P^1; actual normalization data exist and the original geometric intersection formula holds for ALL such technical data and actual Cartier representatives.
[status] statement; unproved [scope] all required curve and normalization properties are conclusions. Their nonemptiness prevents vacuous formula targets on missing curve/normalization data. -/
def fullStatement : Prop := ToricWalls.generatorExistenceStatement fan W ∧
  ∃ P : ToricWallCurves.Properties fan h W,
    Nonempty (CompleteCurves.Normalization (ToricAmbientVarieties.ambient fan h G)
      (ToricWallCurves.curve fan h W G P)) ∧
      ∀ N, formulaStatement fan h G W P N

/-- [source] CLS2011 [locator] Proposition 6.3.8 for the original finite rational fan.
[relation] the original fan yields its ACTUAL ambient fan scheme and the full geometric wall formula for EVERY original wall.
[status] statement; unproved [scope] original-input existence concludes the geometry used in the conditional constructions, rather than assuming a replacement ambient variety or an already correct pairing. -/
def originalInputStatement : Prop :=
  ∃ h : HasColimit (chartDiagram ℂ fan), ∃ G : ToricAmbientVarieties.Geometry fan h,
    letI : IsIntegral (gluedFanScheme ℂ fan h) := G.integralNormal.1
    letI : IsOpenImmersion (fanTorusInclusion ℂ fan h) := G.torusOpen
    ∀ W : ToricWalls.Wall fan, fullStatement fan h G W

end Toric.FullBook.WallIntersectionFormula
