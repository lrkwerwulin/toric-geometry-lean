module

public import Toric.FullBook.FacePolytopeCoordinates
public import Toric.FullBook.OrbitStarSchemes

/-! # Exercise6.2.10: actual closed orbit inclusion and canonical sheaf restriction

The sheaf pullback is the native Scheme.Modules.pullback along the actual
CLOSED inclusion. No function-field or Cartier-divisor pullback is assumed
for this non-dominant map. The source asks for an ordinary module-sheaf
isomorphism; no extra equivariant linearization compatibility is imposed.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements

namespace Toric.FullBook.FaceCartierRestriction

open CLS.Chapter02.Polytopes FacePolytopeCoordinates

variable {n d : ℕ} {P Q : Set (RealSpace n)} (A : PolytopeDivisors.Data P)
variable (M : PolytopeCartierModels.Model A) (τ : ConeIndex A.fan)
variable (E : ConeSpanQuotient.Coordinates τ.val d) (v : Lattice n)
variable (B : PolytopeDivisors.Data (facePolytope Q τ.val E v))
variable (L : PolytopeCartierModels.Model B)

/-- [source] CLS2011 [locator] canonical original dense-torus identity point used to fix X_Q=V(sigma_Q).
[relation] actual Spec morphism from augmentation of the ORIGINAL rankd Laurent algebra.
[status] construction [scope] sends EVERY original Laurent character toONE, not an unspecified rational point. -/
def torusUnitPoint (d : ℕ) : Spec (CommRingCat.of ℂ) ⟶ ToricBoundaryStatements.torusScheme ℂ d :=
  OrbitStarSchemes.torusUnitPoint d

/-- [source] CLS2011 [locator] original zero/one distinguished orbit point of3.2.2/5, used in3.2.9/Exercise6.2.10.
[relation] ACTUAL scheme morphism evaluating original affine characters at the native distinguished orbit point, followed by ORIGINAL chart inclusion.
[status] construction [scope] fixes the actual orbit point, distinct from the generic prime of its closure. -/
def distinguishedPoint : Spec (CommRingCat.of ℂ) ⟶ PolytopeCartierModels.space A M :=
  OrbitStarSchemes.distinguishedPoint A.fan τ M.colimit

/-- [source] CLS2011 [locator] actual i:X_Q toX_P inExercise6.2.10.
[relation] ACTUAL isomorphism to the ORIGINAL canonical reduced orbit closure followed by its already constructed closed subscheme inclusion.
[status] construction [scope] the comparison is later fixed over C, by original quotient-torus action and the original distinguished point; not an arbitrary embedding into X_P. -/
def inclusion (e : PolytopeCartierModels.space B L ≅ GlobalOrbitClosures.scheme A.fan M.colimit τ) :
    PolytopeCartierModels.space B L ⟶ PolytopeCartierModels.space A M :=
  OrbitStarSchemes.inclusion A.fan τ M.colimit B.fan L.colimit e

/-- [source] CLS2011; Mathlib401d [locator] actual orbit inclusion inExercise6.2.10.
[relation] EVERY actual orbit-closure comparison gives an ACTUAL closed immersion by the constructed original closed subscheme.
[status] proved [scope] no separate closed-embedding certificate is supplied. -/
theorem inclusion_closed
    (e : PolytopeCartierModels.space B L ≅ GlobalOrbitClosures.scheme A.fan M.colimit τ) :
    IsClosedImmersion (inclusion A M τ E v B L e) := by
  exact OrbitStarSchemes.inclusion_closed A.fan τ M.colimit B.fan L.colimit e

/-- [source] CLS2011 [locator] NOT a toric morphism for a proper face inExercise6.2.10.
[relation] an actual morphism would even restrict to a native lattice-induced map between the TWO prescribed original dense tori.
[status] definition [scope] actual scheme-map equality, with no arbitrary predicate or changed dense torus. Its negation below is stronger than merely lacking a chosen equivariance certificate. -/
def MapsOriginalTori (i : PolytopeCartierModels.space B L ⟶ PolytopeCartierModels.space A M) : Prop :=
  OrbitStarSchemes.MapsOriginalTori A.fan M.colimit B.fan L.colimit i

/-- [source] CLS2011 [locator] Proposition3.2.9 and ALLExercise6.2.10 clauses.
[relation] original X_Q-to-orbit comparison preserves C, original quotient-induced torus action and original distinguished point; ACTUAL module-sheaf pullback of SAME canonical O(D_P) is SAME canonical O(D_Q). Properface map cannot map the prescribed original dense tori; wholeface map is iso.
[status] statement; unproved [scope] canonical Q divisor is constructed in ACTUAL quotient character lattice after ORIGINAL lattice-vertex translation. Ordinary native module-sheaf iso is required, not a function-field pullback, Picard equality or arbitrary invertible sheaf. -/
def comparisonStatement : Prop :=
  ∃ e : PolytopeCartierModels.space B L ≅ GlobalOrbitClosures.scheme A.fan M.colimit τ,
    let i := inclusion A M τ E v B L e
    i ≫ gluedStructureMap ℂ A.fan M.colimit = gluedStructureMap ℂ B.fan L.colimit ∧
    (∀ t : Torus ℂ n,
      FanTorusAction.translation B.fan L.colimit
        (LatticeTorusStatements.torusMap
          (LatticeTorusStatements.latticeTranspose (ConeSpanQuotient.projection τ.val E)) t) ≫ i =
        i ≫ FanTorusAction.translation A.fan M.colimit t) ∧
    torusUnitPoint d ≫ ToricBoundaryStatements.fanTorusInclusion ℂ B.fan L.colimit ≫ i =
      distinguishedPoint A M τ ∧
    Nonempty ((Scheme.Modules.pullback i).obj (PolytopeCartierModels.sheaf A M) ≅
      PolytopeCartierModels.sheaf B L) ∧
    (Q ≠ P → ¬ MapsOriginalTori A M τ E v B L i) ∧
    (Q = P → IsIso i)

/-- [source] CLS2011 [locator] Exercise6.2.10 with required actual3.2.9 face/orbit construction.
[relation] EVERY original full lattice P and NONEMPTY face Q has actual source canonical Cartier models and original normal cone; EVERY source Cartier model, quotient coordinate choice, original lattice-vertex translation and target canonical facet/Cartier model has the ACTUAL original closed orbit inclusion and SAME canonical module-sheaf restriction iso.
[status] statement; unproved [scope] all source/face models, quotient coordinates, original vertices and orbit/sheaf comparisons OUTPUTS. Nonempty model/coordinate/vertex outputs prevent vacuous universal statements. Point faces, rankzero, proper faces and Q=P included. No non-dominant function-field map or desired pullback equality is a premise. -/
def originalInputStatement (P Q : Set (RealSpace n)) : Prop :=
  LatticePolytope P → FullDimensional P → NonemptyFace Q P →
  ∃ (A : PolytopeDivisors.Data P) (τ : ConeIndex A.fan),
    τ.val = CLS.Chapter02.NormalFans.normalCone P Q ∧
    Nonempty (PolytopeCartierModels.Model A) ∧
    (∃ v : Lattice n, realize v ∈ Q ∧ IsVertex Q (realize v)) ∧
    ∃ d : ℕ, Nonempty (ConeSpanQuotient.Coordinates τ.val d) ∧
      ∀ (M : PolytopeCartierModels.Model A) (E : ConeSpanQuotient.Coordinates τ.val d)
        (v : Lattice n), realize v ∈ Q → IsVertex Q (realize v) →
        GlobalOrbitClosures.complexOrbitClosureStatement A.fan M.colimit τ ∧
        GlobalOrbitClosures.genericChartCompatibilityStatement A.fan M.colimit τ ∧
        GlobalOrbitClosures.chartPullbackStatement A.fan M.colimit τ ∧
        coordinateStatement Q τ.val E v ∧
        starStatement (Q := Q) (v := v) (P := P) (A := A) (τ := τ) (E := E) ∧
        (∃ B : PolytopeDivisors.Data (facePolytope Q τ.val E v),
          Nonempty (PolytopeCartierModels.Model B)) ∧
        ∀ (B : PolytopeDivisors.Data (facePolytope Q τ.val E v))
          (L : PolytopeCartierModels.Model B),
          (B.fan.cones : Set (Cone d)) = ConeSpanQuotient.star A.fan τ E ∧
          comparisonStatement A M τ E v B L

end Toric.FullBook.FaceCartierRestriction
