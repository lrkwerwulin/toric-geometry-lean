module

public import Toric.FullBook.EffectiveDivisorComplements
public import Toric.FullBook.ToricWallIntersections

/-! # Support-disjoint curves, trivial pullbacks and actual zero intersection -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ToricBoundaryStatements
open Toric.CartierDivisorStatements Toric.CartierSheafStatements

namespace Toric.FullBook.DisjointCurveIntersections

section General

variable (X : CompleteCurves.Ambient)
local instance : IsIntegral X.scheme := X.integral

/-- [source] CLS2011 [locator] support-disjointness in Exercise 6.4.1(a).
[relation] the ORIGINAL complete reduced closed curve is disjoint from the ACTUAL Cartier local-unit support of the ORIGINAL divisor.
[status] definition [scope] no effectiveness, toric structure, ambient properness or arbitrary Weil-support identification is added. -/
def IsDisjoint (D : CartierDivisor X.scheme) (C : CompleteCurves.Curve X) : Prop :=
  Disjoint (C.support : Set X.scheme) (EffectiveDivisorComplements.support X.scheme D)

/-- [source] CLS2011 [locator] restriction to X minus Supp(D) in the hint of Exercise 6.4.1(a).
[relation] the ACTUAL normalization/inclusion pullback of ORIGINAL O_X(D) is isomorphic to the ACTUAL normalized curve structure-module sheaf when the ORIGINAL support is disjoint.
[status] statement; unproved [scope] fixes both original sheaf and original normalization map, not an unrelated trivial line bundle or chosen degree-zero certificate. -/
def trivialPullbackStatement : Prop := ∀ (D : CartierDivisor X.scheme) (C : CompleteCurves.Curve X),
  IsDisjoint X D C → ∀ N : CompleteCurves.Normalization X C,
    Nonempty (CurveIntersections.pullbackSheaf X C N (cartierSheaf X.scheme D) ≅
      SheafOfModules.unit (CompleteCurves.normalizedCurve X C N).scheme.ringCatSheaf)

/-- [source] CLS2011 [locator] Exercise 6.4.1(a).
[relation] EVERY original support-disjoint Cartier divisor/complete curve pair has ACTUAL original normalization data and ALL such actual cohomological normalization-pullback intersection numbers are ZERO.
[status] statement; unproved [scope] general normal varieties are retained without ambient completeness/projectivity. Normalization existence is a conclusion, preventing a vacuous universal numerical formula. -/
def zeroStatement : Prop := ∀ (D : CartierDivisor X.scheme) (C : CompleteCurves.Curve X),
  IsDisjoint X D C → Nonempty (CompleteCurves.Normalization X C) ∧
    ∀ N : CompleteCurves.Normalization X C, CurveIntersections.number X C N D = 0

/-- [source] CLS2011 [locator] Exercise 6.4.1(a) with its actual original pullback explanation.
[relation] both actual trivial pullback and actual zero intersection assertions hold for ALL original Cartier divisors and support-disjoint complete curves.
[status] statement; unproved [scope] the ambient already uses the original normal-variety convention, and no arbitrary numerical pairing or degree map is supplied. -/
def generalStatement : Prop := trivialPullbackStatement X ∧ zeroStatement X

end General

section Toric

variable {n : ℕ} (fan : FiniteRationalFan n) (R : RayEnumeration fan)

/-- [source] CLS2011 [locator] rho and tau do not lie in a common cone in Exercise 6.4.1(b).
[relation] NO original fan cone contains BOTH the original wall cone and the original enumerated ray.
[status] definition [scope] a condition on the ORIGINAL cones and primitive vectors, independent of orbit disjointness and intersection values. -/
def NoCommonCone (W : ToricWalls.Wall fan) (ρ : Fin R.count) : Prop :=
  ¬ ∃ σ : ConeIndex fan, W.face.val ≤ σ.val ∧ ρ ∈ PrimitiveRelations.coneRays fan R σ

variable (h : HasColimit (chartDiagram ℂ fan)) (G : ToricAmbientVarieties.Geometry fan h)
variable [IsIntegral (ToricAmbientVarieties.ambient fan h G).scheme]
variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G))

/-- [source] CLS2011 [locator] D_rho intersect V(tau) is empty in Exercise 6.4.1(b).
[relation] the ACTUAL closure of the ORIGINAL generic ray point and the ACTUAL canonical reduced ORIGINAL wall orbit support are disjoint.
[status] statement; unproved [scope] the preceding no-common-cone condition is independently defined. No simpliciality, support convexity or completeness is required for this geometric target. -/
def rayWallDisjointStatement : Prop := ∀ (W : ToricWalls.Wall fan) (ρ : Fin R.count),
  NoCommonCone fan R W ρ →
    Disjoint (rayClosedSet ℂ fan h R ρ)
      (GlobalOrbitClosures.support fan h W.face : Set (gluedFanScheme ℂ fan h))

/-- [source] CLS2011 [locator] the ACTUAL ray divisor of Exercise 6.4.1(b).
[relation] the ORIGINAL single-ray coefficient Weil divisor on the ORIGINAL fan scheme.
[status] construction [scope] original ray-point codimension is explicit; no Q-Cartier assumption or unrelated divisor is built into this construction. -/
def rayWeil (hc : rayCodimensionStatement ℂ fan h R) (ρ : Fin R.count) :
    AlgebraicCycle.weilDivisors (ToricAmbientVarieties.ambient fan h G).scheme ℤ :=
  coefficientWeilDivisor ℂ fan h R hc (Pi.single ρ 1)

/-- [source] CLS2011 [locator] the zero ray-wall intersection conclusion in Exercise 6.4.1(b).
[relation] whenever the ORIGINAL ray divisor is globally Q-Cartier, an EXACT positive Cartier lift exists and EVERY such lift has ACTUAL original rational normalization-pullback intersection ZERO with the ORIGINAL wall curve.
[status] statement; unproved [scope] source geometric disjointness has no simpliciality restriction. This actual global rational pairing is used only on its explicitly Q-Cartier domain; a separate unrestricted local-near-curve Weil pairing is not silently invented. -/
def rayWallZeroStatement (hc : rayCodimensionStatement ℂ fan h R)
    (W : ToricWalls.Wall fan) (ρ : Fin R.count) (P : ToricWallCurves.Properties fan h W) : Prop :=
  RationalCurveIntersections.IsQCartier (ToricAmbientVarieties.ambient fan h G) (rayWeil fan R h G hc ρ) →
    Nonempty (RationalCurveIntersections.CartierMultiple (ToricAmbientVarieties.ambient fan h G)
      (rayWeil fan R h G hc ρ)) ∧
    ∀ M : RationalCurveIntersections.CartierMultiple (ToricAmbientVarieties.ambient fan h G)
        (rayWeil fan R h G hc ρ),
      RationalCurveIntersections.number (ToricAmbientVarieties.ambient fan h G)
        (ToricWallCurves.curve fan h W G P)
        (K.normalization (ToricWallCurves.curve fan h W G P)) (rayWeil fan R h G hc ρ) M = 0

/-- [source] CLS2011 [locator] Exercise 6.4.1(b), actual disjointness and the defined rational-pairing consequence.
[relation] original ray codimension and original complete wall-curve geometry exist; no-common-cone gives ACTUAL original support disjointness and the zero intersection target on the defined global Q-Cartier domain.
[status] statement; unproved [scope] no global simpliciality premise is added. Unrestricted local-near-curve Weil intersection is an explicit remaining extension, not an assumed global Q-Cartier certificate. -/
def toricStatement : Prop := rayWallDisjointStatement fan R h ∧
  ∃ hc : rayCodimensionStatement ℂ fan h R,
    ∀ (W : ToricWalls.Wall fan) (ρ : Fin R.count), NoCommonCone fan R W ρ →
      ∃ P : ToricWallCurves.Properties fan h W, rayWallZeroStatement fan R h G K hc W ρ P

/-- [source] CLS2011 [locator] original-fan form of Exercise 6.4.1(b).
[relation] the ORIGINAL fan and ray enumeration supply actual geometry and normalization context satisfying original support disjointness and the zero actual rational pairing on its explicit domain.
[status] statement; unproved [scope] all geometry, codimension and wall-curve data are conclusions; no unrelated complete curve, ray support or numerical function is supplied. -/
def originalInputStatement : Prop := ∃ h : HasColimit (chartDiagram ℂ fan),
  ∃ G : ToricAmbientVarieties.Geometry fan h,
    letI : IsIntegral (ToricAmbientVarieties.ambient fan h G).scheme :=
      (ToricAmbientVarieties.ambient fan h G).integral
    ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G),
      toricStatement fan R h G K

end Toric

end Toric.FullBook.DisjointCurveIntersections
