module

public import Toric.FullBook.FanMorphisms
public import Toric.FullBook.ToricAmbientVarieties
public import Toric.FullBook.PullbackSectionSheaves

/-! # Actual invariant Cartier pullback for EVERY toric morphism

Local characters are pulled back by the ORIGINAL lattice transpose, including
non-dominant lattice maps. The actual sheaf pullback is used; no unrestricted
function-field pullback is assumed. Uniqueness is equality of actual Cartier
divisors, not equality of nonunique local-character choices or Picard classes.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements
open Toric.PolytopeSupportStatements Toric.ToricCartierStatements
open Toric.CartierDivisorStatements Toric.CartierSheafStatements

namespace Toric.FullBook.ToricCartierPullback

variable {n m : ℕ} (source : FiniteRationalFan n) (target : FiniteRationalFan m)
variable (f : Lattice n →+ Lattice m) (P : FanMorphisms.Choice source target f)
variable (RY : RayEnumeration target) (aY : DivisorCoefficients RY)
variable (dY : LocalCartierData target RY aY)

/-- [source] CLS2011 [locator] phi-dual(m_sigma) in the proof of Proposition6.2.7.
[relation] the ACTUAL transpose of the SAME original lattice map applied to the chosen containing target cone's actual Cartier character.
[status] construction [scope] arbitrary lattice maps and arbitrary source cones, without dominance, completeness or maximal-dimensional assumptions. -/
def pulledPart (σ : ConeIndex source) : Lattice n :=
  LatticeTorusStatements.latticeTranspose f (dY.linearPart (P.cone σ))

/-- [source] CLS2011 [locator] support composition in Proposition6.2.7(b).
[relation] the actual real extension sends every original support point into the target support through its specified containing target cone.
[status] construction [scope] cone preservation supplies the membership proof; no independent support map is given as data. -/
def supportMap (x : fanSupport source) : fanSupport target :=
  ⟨ConeMorphismStatements.realExtension f x.val,
    (P.cone (chosenContainingCone source x)).val,
    (P.cone (chosenContainingCone source x)).property,
    P.preserves (chosenContainingCone source x) x.val (Classical.choose_spec x.property).2⟩

/-- [source] CLS2011 [locator] actual support map in Proposition6.2.7(b).
[relation] it is exactly the ORIGINAL lattice map's real extension at every support point.
[status] proved [scope] the support membership proof does not change the underlying vector. -/
@[simp] theorem supportMap_val (x : fanSupport source) :
    (supportMap source target f P x).val = ConeMorphismStatements.realExtension f x.val := rfl

variable (RX : RayEnumeration source)

/-- [source] CLS2011 [locator] coefficients of the invariant pullback in Proposition6.2.7.
[relation] minus the actual pulled local character paired with EACH original primitive source ray.
[status] construction [scope] uses the original native ray cone, not a freely chosen maximal cone or an assumed divisor pullback on function fields. -/
def coefficients : DivisorCoefficients RX := fun i =>
  -pairing (pulledPart source target f P RY aY dY
    (ToricBoundaryStatements.rayIndex source RX i)) (RX.vector i)

/-- [source] CLS2011 [locator] local pullback data in the proof of Proposition6.2.7.
[relation] actual integral local Cartier data exist with EVERY source local part EXACTLY the prescribed original lattice transpose.
[status] statement; unproved [scope] every source face and ray equation is included, rather than assuming local-data compatibility. -/
def localDataStatement : Prop :=
  ∃ dX : LocalCartierData source RX (coefficients source target f P RY aY dY RX),
    ∀ σ : ConeIndex source,
      dX.linearPart σ = pulledPart source target f P RY aY dY σ

/-- [source] CLS2011 [locator] containing target cones in the proof of Proposition6.2.7.
[relation] EVERY other compatible target-cone choice gives the SAME actual pullback ray coefficients and the SAME local functional on EACH original source cone.
[status] statement; unproved [scope] local lattice characters themselves need not agree on lower-dimensional cones; only their restrictions are equated. No smallest-target-cone assumption is imposed. -/
def choiceIndependenceStatement : Prop :=
  ∀ Q : FanMorphisms.Choice source target f,
    coefficients source target f P RY aY dY RX = coefficients source target f Q RY aY dY RX ∧
    ∀ (σ : ConeIndex source) (x : RealSpace n), x ∈ σ.val →
      realPairing (realize (pulledPart source target f P RY aY dY σ)) x =
        realPairing (realize (pulledPart source target f Q RY aY dY σ)) x

/-- [source] CLS2011 [locator] Proposition6.2.7(b).
[relation] equality of the ACTUAL chosen support functions at EVERY original support point after the exact prescribed support map.
[status] definition [scope] defined for ANY candidate invariant Cartier coefficients/data, so uniqueness is not limited to a preselected coefficient family. -/
def SupportComposition {aX : DivisorCoefficients RX} (dX : LocalCartierData source RX aX) : Prop :=
  ∀ x : fanSupport source,
    chosenSupportFunction dX x = chosenSupportFunction dY (supportMap source target f P x)

variable (hY : HasColimit (chartDiagram ℂ target))
variable (hX : HasColimit (chartDiagram ℂ source))
variable (GX : ToricAmbientVarieties.Geometry source hX)
variable (GY : ToricAmbientVarieties.Geometry target hY)

variable (hp : FanMorphisms.ChartsCompatible source target f P hY)

/-- [source] CLS2011 [locator] Proposition6.2.7(a),(b), including ACTUAL divisor uniqueness.
[relation] the fixed original lattice-induced scheme morphism pulls the actual target Cartier sheaf to the actual transposed-character source divisor sheaf, with exact support composition and equality-uniqueness among ALL invariant Cartier divisors having that support.
[status] statement; unproved [scope] no dominance or completeness premise. Local source data/overlap are outputs; uniqueness concerns actual Cartier divisors, not just sheaf classes or nonunique local linear parts. -/
def geometricStatement : Prop :=
  letI := GX.integralNormal.1
  letI := GY.integralNormal.1
  letI := GX.torusOpen
  letI := GY.torusOpen
  ∃ huY : localEquationsUnitOnOverlapStatement ℂ target hY RY aY dY GY.charts,
  ∃ dX : LocalCartierData source RX (coefficients source target f P RY aY dY RX),
    (∀ σ, dX.linearPart σ = pulledPart source target f P RY aY dY σ) ∧
    ∃ huX : localEquationsUnitOnOverlapStatement ℂ source hX RX
      (coefficients source target f P RY aY dY RX) dX GX.charts,
      let D₁ := toricCartierDivisor ℂ source hX RX
        (coefficients source target f P RY aY dY RX) dX GX.charts GX.cover huX
      let D₂ := toricCartierDivisor ℂ target hY RY aY dY GY.charts GY.cover huY
      let g := FanMorphisms.morphism source target f P hY hp hX
      SupportComposition source target f P RY aY dY RX dX ∧
      Nonempty (cartierSheaf (gluedFanScheme ℂ source hX) D₁ ≅
        (Scheme.Modules.pullback g).obj (cartierSheaf (gluedFanScheme ℂ target hY) D₂)) ∧
      ∀ (b : DivisorCoefficients RX) (e : LocalCartierData source RX b)
        (he : localEquationsUnitOnOverlapStatement ℂ source hX RX b e GX.charts),
        SupportComposition source target f P RY aY dY RX e →
          toricCartierDivisor ℂ source hX RX b e GX.charts GX.cover he = D₁

/-- [source] CLS2011 [locator] Proposition6.2.7 and Exercise6.2.4 with every native geometric prerequisite concluded.
[relation] ORIGINAL fans, lattice/cone choice and target invariant Cartier data yield actual original schemes, geometric gluing, target/source divisors, support composition, sheaf pullback and actual uniqueness.
[status] statement; unproved [scope] mathematical inputs contain NO scheme map, source pullback divisor, desired support identity or sheaf isomorphism. All native geometric existence witnesses are conclusions. -/
def originalInputStatement : Prop :=
  choiceIndependenceStatement source target f P RY aY dY RX ∧
  ∃ (hY : HasColimit (chartDiagram ℂ target)) (hX : HasColimit (chartDiagram ℂ source))
    (GX : ToricAmbientVarieties.Geometry source hX) (GY : ToricAmbientVarieties.Geometry target hY)
    (hp : FanMorphisms.ChartsCompatible source target f P hY),
    geometricStatement source target f P RY aY dY RX hY hX GX GY hp

end Toric.FullBook.ToricCartierPullback
