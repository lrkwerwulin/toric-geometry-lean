module

public import Toric.FullBook.ToricAmbientVarieties

/-! # Canonical reduced orbit closures inside the original fan colimit -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.OrbitConeStatements

namespace Toric.FullBook.GlobalOrbitClosures

variable {n : ℕ} (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram ℂ fan))

/-- [source] CLS2011 [locator] O(tau) and V(tau) in Theorem 3.2.6 and section 6.3.
[relation] the ORIGINAL affine monomial-kernel generic prime in U_tau mapped by the ORIGINAL chart inclusion.
[status] construction [scope] this is a genuine scheme prime, distinct from the closed distinguished zero/one complex point. No arbitrary global orbit point is supplied. -/
def genericPoint (τ : ConeIndex fan) : gluedFanScheme ℂ fan h :=
  chartInclusion ℂ fan h τ (orbitSchemePoint ℂ (fan.rational τ.val τ.property) le_rfl)

/-- [source] CLS2011 [locator] V(tau) as the orbit closure, Theorem 3.2.6(d).
[relation] the actual Zariski closure of the original mapped monomial-kernel generic prime.
[status] construction [scope] the affine/global and complex-orbit comparisons remain separate explicit targets. -/
def support (τ : ConeIndex fan) : Closeds (gluedFanScheme ℂ fan h) :=
  ⟨closure ({genericPoint fan h τ} : Set (gluedFanScheme ℂ fan h)), isClosed_closure⟩

/-- [source] CLS2011; Stacks schemes [locator] the subvariety V(tau), Proposition 3.2.7; definition-reduced-induced-scheme.
[relation] the canonical reduced closed subscheme of the ORIGINAL orbit-closure support.
[status] construction [scope] uses the actual vanishing ideal, not a separate abstract toric variety with an unspecified comparison. -/
abbrev scheme (τ : ConeIndex fan) : Scheme :=
  (Scheme.IdealSheafData.vanishingIdeal (support fan h τ)).subscheme

/-- [source] CLS2011 [locator] V(tau) subset X_Sigma, Theorem 3.2.6(d).
[relation] the actual canonical closed inclusion of the original reduced orbit closure.
[status] construction [scope] its domain is precisely the specified vanishing-ideal subscheme. -/
def inclusion (τ : ConeIndex fan) : scheme fan h τ ⟶ gluedFanScheme ℂ fan h :=
  (Scheme.IdealSheafData.vanishingIdeal (support fan h τ)).subschemeι

/-- [source] CLS2011; Mathlib401d [locator] the orbit-closure inclusion in 3.2.6(d); native subscheme closed immersion.
[relation] the specified ORIGINAL reduced orbit-closure inclusion is closed.
[status] proved [scope] no separate embedding certificate is used. -/
theorem inclusion_closed (τ : ConeIndex fan) : IsClosedImmersion (inclusion fan h τ) := by
  dsimp [inclusion]
  infer_instance

/-- [source] CLS2011 [locator] V(tau) as a Zariski closure in Theorem 3.2.6(d).
[relation] the actual closed scheme inclusion has exactly the original prime-closure image.
[status] proved [scope] exact scheme-point set equality; the complex-orbit comparison is separately stated. -/
theorem inclusion_range (τ : ConeIndex fan) : Set.range (inclusion fan h τ) =
    closure ({genericPoint fan h τ} : Set (gluedFanScheme ℂ fan h)) := by
  change Set.range (inclusion fan h τ) = (support fan h τ : Set (gluedFanScheme ℂ fan h))
  simp [inclusion]

/-- [source] CLS2011 [locator] the same orbit prime in all containing charts, Theorem 3.2.6(c),(d).
[relation] the actual affine monomial-kernel point in EVERY U_sigma containing tau maps to the fixed original global point.
[status] statement; unproved [scope] prevents choosing an unrelated global generic point or silently assuming chart independence. -/
def genericChartCompatibilityStatement (τ : ConeIndex fan) : Prop :=
  ∀ (σ : ConeIndex fan) (ht : τ.val ≤ σ.val),
    chartInclusion ℂ fan h σ (orbitSchemePoint ℂ (fan.rational σ.val σ.property) ht) =
      genericPoint fan h τ

/-- [source] CLS2011 [locator] O(tau) in Theorem 3.2.6 and section 6.3.
[relation] the actual complex torus orbit in U_tau, mapped by the original chart inclusion.
[status] construction [scope] uses the downloaded torus action on the actual zero/one distinguished point; it is not defined to be the entire generic-prime closure. -/
def complexOrbit (τ : ConeIndex fan) : Set (gluedFanScheme ℂ fan h) :=
  chartInclusion ℂ fan h τ '' orbitRationalSchemePoints ℂ (fan.rational τ.val τ.property) le_rfl

/-- [source] CLS2011 [locator] V(tau) is the closure of O(tau), Theorem 3.2.6(d).
[relation] the ACTUAL complex orbit of the original affine distinguished point is dense in the already specified original reduced orbit support.
[status] statement; unproved [scope] retains the separate complex-point and generic-scheme-prime constructions. -/
def complexOrbitClosureStatement (τ : ConeIndex fan) : Prop :=
  closure (complexOrbit fan h τ) = (support fan h τ : Set (gluedFanScheme ℂ fan h))

/-- [source] CLS2011 [locator] V(tau) intersect U_sigma and Proposition 3.2.7.
[relation] the actual affine orbit-closure semigroup scheme is the actual base change of the original global reduced orbit closure to each containing chart, with its ORIGINAL chart inclusion fixed.
[status] statement; unproved [scope] requires an over-chart scheme isomorphism, not only dimension or abstract toric-variety equivalence. -/
def chartPullbackStatement (τ : ConeIndex fan) : Prop :=
  ∀ (σ : ConeIndex fan) (ht : τ.val ≤ σ.val),
    ∃ e : orbitClosureScheme ℂ σ.val τ.val ≅
        pullback (inclusion fan h τ) (chartInclusion ℂ fan h σ),
      e.hom ≫ pullback.snd _ _ = orbitClosureInclusion ℂ (fan.rational σ.val σ.property) ht

end Toric.FullBook.GlobalOrbitClosures
