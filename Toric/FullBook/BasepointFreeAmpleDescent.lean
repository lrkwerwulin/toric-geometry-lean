module

public import Toric.FullBook.BasepointFreeQuotientPolytopes
public import Toric.FullBook.ToricCartierPullback
public import Toric.FullBook.VeryAmple
public import Toric.FullBook.AmpleSectionDefinition

/-! # The actual proper quotient morphism and ample descent in Theorem6.2.8

Every morphism below is the native chart descent of the EXACT original
quotient lattice map. The target divisor is fixed by the minima of the ACTUAL
translated quotient polytope on EVERY target ray. Neither a replacement
proper map nor an arbitrary ample divisor is supplied as input.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements
open Toric.PolytopeSupportStatements Toric.ToricCartierStatements
open Toric.CartierDivisorStatements Toric.CartierSheafStatements

namespace Toric.FullBook.BasepointFreeAmpleDescent

open CLS.Chapter02.Polytopes BasepointFreeQuotientPolytopes

variable {n r : ℕ} (fan : FiniteRationalFan n) (R : RayEnumeration fan)
variable (a : DivisorCoefficients R) (d : LocalCartierData fan R a)
variable (E : GeneralizedFanSchemes.Coordinates (normalCollection fan R a) r)
variable (m₀ : Lattice n)

/-- [source] CLS2011 [locator] the canonical divisor of the translated P_D on its quotient-fan variety in Theorem6.2.8.
[relation] native target rays and integral Cartier characters, with EVERY target coefficient EXACTLY minus the minimum of the ACTUAL quotient polytope on that original primitive ray.
[status] structure definition [scope] no ampleness, properness, scheme, polyhedron equality, pullback or desired class equation is a field. Its existence is concluded below. -/
structure CanonicalData where
  rays : RayEnumeration E.fan
  coefficients : DivisorCoefficients rays
  localData : LocalCartierData E.fan rays coefficients
  minimum : ∀ i : Fin rays.count,
    (coefficients i : ℝ) = -PolytopeDivisors.minimumFunction
      (quotientPolytope fan R a E m₀) (realize (rays.vector i))

variable (hX : HasColimit (chartDiagram ℂ fan))
variable (GX : ToricAmbientVarieties.Geometry fan hX)

section Geometric
variable [IsIntegral (gluedFanScheme ℂ fan hX)]
variable [IsOpenImmersion (ToricBoundaryStatements.fanTorusInclusion ℂ fan hX)]
variable (huD : localEquationsUnitOnOverlapStatement ℂ fan hX R a d GX.charts)

/-- [source] CLS2011 [locator] ALL conclusions and the integral-translation argument of Theorem6.2.8; Exercise6.2.5.
[relation] the EXACT quotient-lattice chart morphism is proper over C and toric on the original torus; the EXACT minimum-defined target divisor is geometrically ample, its actual Cartier pullback equals the actual translated source divisor, and that translation is the ORIGINAL principal character change.
[status] definition of the target property [scope] original coordinates, target colimit/geometry, cone/chart compatibility, actual canonical Cartier data and EVERY overlap/pullback witness are existential outputs. Actual support, sheaf pullback, divisor equality and principal-Cartier class equality are all required. -/
def Descent : Prop :=
  PolytopeComparison fan R a E m₀ ∧ MinimumFactorization fan R a E m₀ ∧
  ∃ (C : CanonicalData fan R a E m₀)
    (hY : HasColimit (chartDiagram ℂ E.fan))
    (GY : ToricAmbientVarieties.Geometry E.fan hY)
    (P : FanMorphisms.Choice fan E.fan (quotientMap fan R a E))
    (hp : FanMorphisms.ChartsCompatible fan E.fan (quotientMap fan R a E) P hY),
    letI := GY.integralNormal.1
    letI := GY.torusOpen
    ∃ huY : localEquationsUnitOnOverlapStatement ℂ E.fan hY C.rays C.coefficients C.localData GY.charts,
    ∃ huShift : localEquationsUnitOnOverlapStatement ℂ fan hX R
      (translatedCoefficients fan R a m₀) (translatedData fan R a m₀ d) GX.charts,
    let pc := ToricCartierPullback.coefficients fan E.fan (quotientMap fan R a E) P
      C.rays C.coefficients C.localData R
    ∃ dp : LocalCartierData fan R pc,
      (∀ σ : ConeIndex fan, dp.linearPart σ =
        ToricCartierPullback.pulledPart fan E.fan (quotientMap fan R a E) P
          C.rays C.coefficients C.localData σ) ∧
      ∃ huPull : localEquationsUnitOnOverlapStatement ℂ fan hX R pc dp GX.charts,
        let D := toricCartierDivisor ℂ fan hX R a d GX.charts GX.cover huD
        let Dshift := toricCartierDivisor ℂ fan hX R (translatedCoefficients fan R a m₀)
          (translatedData fan R a m₀ d) GX.charts GX.cover huShift
        let Dpull := toricCartierDivisor ℂ fan hX R pc dp GX.charts GX.cover huPull
        let Dbar := toricCartierDivisor ℂ E.fan hY C.rays C.coefficients C.localData
          GY.charts GY.cover huY
        let g := FanMorphisms.morphism fan E.fan (quotientMap fan R a E) P hY hp hX
        IsComplete E.fan ∧ IsProper g ∧
        ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ E.fan hY) ∧
        g ≫ gluedStructureMap ℂ E.fan hY = gluedStructureMap ℂ fan hX ∧
        ToricBoundaryStatements.fanTorusInclusion ℂ fan hX ≫ g =
          ConeMorphismStatements.torusSchemeMorphism ℂ (quotientMap fan R a E) ≫
            ToricBoundaryStatements.fanTorusInclusion ℂ E.fan hY ∧
        coefficientPolyhedron C.rays C.coefficients = quotientPolytope fan R a E m₀ ∧
        VeryAmple.IsAmpleDivisor (gluedFanScheme ℂ E.fan hY)
          (gluedStructureMap ℂ E.fan hY) Dbar ∧
        AmpleSectionDefinition.IsAmple (gluedFanScheme ℂ E.fan hY)
          (cartierSheaf (gluedFanScheme ℂ E.fan hY) Dbar) ∧
        pc = translatedCoefficients fan R a m₀ ∧
        ToricCartierPullback.SupportComposition fan E.fan (quotientMap fan R a E) P
          C.rays C.coefficients C.localData R dp ∧
        (∀ x : fanSupport fan,
          chosenSupportFunction (translatedData fan R a m₀ d) x =
            chosenSupportFunction C.localData
              (ToricCartierPullback.supportMap fan E.fan (quotientMap fan R a E) P x)) ∧
        Nonempty (cartierSheaf (gluedFanScheme ℂ fan hX) Dpull ≅
          (Scheme.Modules.pullback g).obj (cartierSheaf (gluedFanScheme ℂ E.fan hY) Dbar)) ∧
        Dpull = Dshift ∧
        Dshift = D + principalCartier (gluedFanScheme ℂ fan hX)
          (ToricBoundaryStatements.rationalCharacterUnit ℂ
            (ToricBoundaryStatements.fanTorusInclusion ℂ fan hX) m₀) ∧
        cartierClassMap (gluedFanScheme ℂ fan hX) D =
          cartierClassMap (gluedFanScheme ℂ fan hX) Dpull

end Geometric

/-- [source] CLS2011 [locator] Theorem6.2.8 and Exercise6.2.5, with the ORIGINAL complete BPF Cartier divisor.
[relation] the ORIGINAL fan/ray coefficients/local Cartier data yield native source geometry; actual geometric basepoint freeness gives an ORIGINAL lattice translation point, an ACTUAL quotient coordinate presentation, and ALL proper/ample/support/sheaf/linear-equivalence conclusions for EVERY such coordinate presentation and EVERY original lattice translation point.
[status] statement; unproved [scope] no full-dimensionality of P_D, freely selected quotient lattice, arbitrary proper map or arbitrary ample divisor is assumed. Raw theorem prints properness and ample pullback linear equivalence; no extra connected-fiber clause is claimed to be printed there. -/
def originalInputStatement : Prop := IsComplete fan →
  ∃ (hX : HasColimit (chartDiagram ℂ fan)) (GX : ToricAmbientVarieties.Geometry fan hX),
    letI := GX.integralNormal.1
    letI := GX.torusOpen
    ∃ huD : localEquationsUnitOnOverlapStatement ℂ fan hX R a d GX.charts,
      Toric.CartierAmplenessStatements.GloballyGenerated (gluedFanScheme ℂ fan hX)
        (cartierSheaf (gluedFanScheme ℂ fan hX)
          (toricCartierDivisor ℂ fan hX R a d GX.charts GX.cover huD)) →
        (LatticePoints (coefficientPolyhedron R a)).Nonempty ∧
        (∃ r : ℕ, Nonempty (GeneralizedFanSchemes.Coordinates (normalCollection fan R a) r)) ∧
        ∀ (r : ℕ) (E : GeneralizedFanSchemes.Coordinates (normalCollection fan R a) r)
          (m₀ : Lattice n), m₀ ∈ LatticePoints (coefficientPolyhedron R a) →
            Descent fan R a d E m₀ hX GX huD

end Toric.FullBook.BasepointFreeAmpleDescent
