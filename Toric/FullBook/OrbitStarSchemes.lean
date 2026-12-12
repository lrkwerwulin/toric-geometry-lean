module

public import Toric.FullBook.ConeSpanQuotient

/-! # Proposition3.2.7: ACTUAL quotient-star scheme and original orbit closure -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ConeFaceStatements

namespace Toric.FullBook.OrbitStarSchemes

variable {n d : ℕ} (fan : FiniteRationalFan n) (τ : ConeIndex fan)

/-- [source] CLS2011 [locator] native X_Star(tau) inProposition3.2.7.
[relation] actual ORIGINAL quotient coordinates, EXACT projected containing-cone star collection and its native chart-colimit toric geometry.
[status] structure definition [scope] no orbit-closure isomorphism, original point/action comparison or desired sheaf pullback is a field; existence is a conclusion. -/
structure Realization (d : ℕ) where
  coordinates : ConeSpanQuotient.Coordinates τ.val d
  targetFan : FiniteRationalFan d
  cones : (targetFan.cones : Set (Cone d)) = ConeSpanQuotient.star fan τ coordinates
  colimit : HasColimit (chartDiagram ℂ targetFan)
  geometry : ToricAmbientVarieties.Geometry targetFan colimit

/-- [source] CLS2011 [locator] original identity point of the quotient torus inProposition3.2.7/9.
[relation] ACTUAL augmentation scheme map of the ORIGINAL rankd Laurent algebra.
[status] construction [scope] every original Laurent character evaluates toONE. -/
def torusUnitPoint (d : ℕ) : Spec (CommRingCat.of ℂ) ⟶ ToricBoundaryStatements.torusScheme ℂ d :=
  Spec.map (CommRingCat.ofHom
    (augmentation : AddMonoidAlgebra ℂ (Lattice d) →ₐ[ℂ] ℂ).toRingHom)

variable (h : HasColimit (chartDiagram ℂ fan))

/-- [source] CLS2011 [locator] ORIGINAL distinguished zero/one orbit point in3.2.2/5/7.
[relation] actual Spec evaluation morphism of the native original distinguished semigroup point, followed by ORIGINAL chart inclusion.
[status] construction [scope] not the generic scheme prime or an arbitrary global rational point. -/
def distinguishedPoint : Spec (CommRingCat.of ℂ) ⟶ gluedFanScheme ℂ fan h :=
  Spec.map (CommRingCat.ofHom
    (pointEquiv (OrbitConeStatements.orbitDistinguishedPoint ℂ
      (C := τ.val) (F := τ.val) le_rfl)).toRingHom) ≫ chartInclusion ℂ fan h τ

variable (target : FiniteRationalFan d) (ht : HasColimit (chartDiagram ℂ target))

/-- [source] CLS2011 [locator] original actual orbit inclusion underProposition3.2.7/9.
[relation] actual native orbit-closure isomorphism followed by ORIGINAL canonical reduced closed inclusion.
[status] construction [scope] original support and entire reduced closed scheme retained. -/
def inclusion (e : gluedFanScheme ℂ target ht ≅ GlobalOrbitClosures.scheme fan h τ) :
    gluedFanScheme ℂ target ht ⟶ gluedFanScheme ℂ fan h :=
  e.hom ≫ GlobalOrbitClosures.inclusion fan h τ

/-- [source] CLS2011; Mathlib401d [locator] original orbit inclusion ofProposition3.2.7.
[relation] EVERY such actual orbit comparison yields an ACTUAL closed immersion.
[status] proved [scope] original native closed subscheme construction, no embedding certificate premise. -/
theorem inclusion_closed (e : gluedFanScheme ℂ target ht ≅ GlobalOrbitClosures.scheme fan h τ) :
    IsClosedImmersion (inclusion fan τ h target ht e) := by
  let := GlobalOrbitClosures.inclusion_closed fan h τ
  dsimp [inclusion]
  infer_instance

/-- [source] CLS2011 [locator] prescribed original dense tori inProposition3.2.7/Exercise6.2.10.
[relation] ACTUAL source/target torus restrictions would be a scheme map induced by an actual lattice homomorphism.
[status] definition [scope] no changed dense torus or freely supplied equivariance predicate. -/
def MapsOriginalTori (i : gluedFanScheme ℂ target ht ⟶ gluedFanScheme ℂ fan h) : Prop :=
  ∃ f : Lattice d →+ Lattice n,
    ToricBoundaryStatements.fanTorusInclusion ℂ target ht ≫ i =
      ConeMorphismStatements.torusSchemeMorphism ℂ f ≫
        ToricBoundaryStatements.fanTorusInclusion ℂ fan h

/-- [source] CLS2011 [locator] original quotient torus/orbit identification inProposition3.2.7/9.
[relation] SAME actual orbit comparison preserves C, original quotient-induced action of EVERY ambient torus point and ORIGINAL distinguished orbit point.
[status] definition [scope] compatible quotient coordinates prescribe the action; arbitrary abstract orbit-closure isomorphisms cannot move the original torus identity. -/
def OriginalTorusComparison (E : ConeSpanQuotient.Coordinates τ.val d)
    (e : gluedFanScheme ℂ target ht ≅ GlobalOrbitClosures.scheme fan h τ) : Prop :=
  let i := inclusion fan τ h target ht e
  i ≫ gluedStructureMap ℂ fan h = gluedStructureMap ℂ target ht ∧
  (∀ t : Torus ℂ n,
    FanTorusAction.translation target ht
      (LatticeTorusStatements.torusMap
        (LatticeTorusStatements.latticeTranspose (ConeSpanQuotient.projection τ.val E)) t) ≫ i =
      i ≫ FanTorusAction.translation fan h t) ∧
  torusUnitPoint d ≫ ToricBoundaryStatements.fanTorusInclusion ℂ target ht ≫ i =
    distinguishedPoint fan τ h

/-- [source] CLS2011 [locator] FULLProposition3.2.7 and original quotient-star construction(3.2.8).
[relation] ANY original fan/cone has actual source geometry and actual quotient-star native toric scheme isomorphic to the ORIGINAL reduced orbit closure, fixing original C/quotient action/distinguished point.
[status] statement; unproved [scope] arbitrary fans/cones, without completeness/projectivity/polytope hypotheses. ALL native geometry/quotient-coordinate/star-fan/isomorphism witnesses output. Literal generated N_tau equals whole integral span intersection is required, not assumed. -/
def originalInputStatement : Prop :=
  ConeSpanQuotient.generatedLattice τ.val = ConeSpanQuotient.spanLattice τ.val ∧
  ∃ h : HasColimit (chartDiagram ℂ fan), ToricAmbientVarieties.Geometry fan h ∧
    GlobalOrbitClosures.complexOrbitClosureStatement fan h τ ∧
    GlobalOrbitClosures.genericChartCompatibilityStatement fan h τ ∧
    GlobalOrbitClosures.chartPullbackStatement fan h τ ∧
    ∃ (d : ℕ) (Y : Realization fan τ d), d + coneDimension τ.val = n ∧
      ∃ e : gluedFanScheme ℂ Y.targetFan Y.colimit ≅ GlobalOrbitClosures.scheme fan h τ,
        OriginalTorusComparison fan τ h Y.targetFan Y.colimit Y.coordinates e ∧
        (τ.val ≠ ⊥ → ¬ MapsOriginalTori fan h Y.targetFan Y.colimit
          (inclusion fan τ h Y.targetFan Y.colimit e))

end Toric.FullBook.OrbitStarSchemes
