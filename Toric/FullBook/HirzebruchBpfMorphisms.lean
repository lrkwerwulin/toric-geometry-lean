module

public import Toric.FullBook.HirzebruchBpfNormalFans
public import Toric.FullBook.HirzebruchIntersections
public import Toric.FullBook.ToricCartierPullback
public import Toric.FullBook.NormalFanToricSchemes
public import Toric.FullBook.AmpleSectionDefinition

/-! # The ACTUAL original H2 projection, named divisors and P1 pullback

The map is the EXACT original first-coordinate lattice projection of3.3.5.
Both segment polytopes use their ACTUAL original quotient lattices. The
polynomial-P1 comparison fixes the original torus coordinates [1:chi].
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.PolytopeSupportStatements
open Toric.ToricCartierStatements Toric.CartierDivisorStatements Toric.CartierSheafStatements

namespace Toric.FullBook.HirzebruchBpfMorphisms

open HirzebruchBpfCalculations

/-- [source] CLS2011 [locator] EXACT map of Example3.3.5 referred to by6.2.10.
[relation] the ORIGINAL lattice map (a,b) to a, as an actual additive homomorphism.
[status] construction [scope] no free quotient map or unspecified P1 morphism is selected. -/
def projection : Lattice 2 →+ Lattice 1 where
  toFun u := ![u 0]
  map_zero' := by ext i; fin_cases i; rfl
  map_add' u v := by ext i; fin_cases i; rfl

/-- [source] CLS2011 [locator] original coordinate formula in Example3.3.5.
[relation] the lattice projection fixes the first ORIGINAL coordinate of EVERY original vector.
[status] proved [scope] not only a formula on the four original ray vectors. -/
@[simp] theorem projection_apply (u : Lattice 2) : projection u 0 = u 0 := by simp [projection]

variable (A : HirzebruchFans.Data 2)

/-- [source] CLS2011 [locator] original P1 quotient fans of Examples6.2.6 and6.2.10.
[relation] ACTUAL quotient coordinates for BOTH original segment polytopes, SAME native ordinary P1 fan, exact original first-coordinate projection and exact primitive target rays.
[status] structure definition [scope] no scheme, P1 isomorphism, desired divisor identity, properness, ampleness or pullback is a field; ALL existence is concluded below. -/
structure Target where
  model : GeneralizedFanSchemes.Coordinates
    (DegenerateNormalFans.normalFan (coefficientPolyhedron A.rays (coefficients A 1))) 1
  shifted : GeneralizedFanSchemes.Coordinates
    (DegenerateNormalFans.normalFan (coefficientPolyhedron A.rays (coefficients A 2))) 1
  sameFan : shifted.fan = model.fan
  integral : ∀ u : Lattice 2,
    model.integral (GeneralizedFans.latticeProjection
      (DegenerateNormalFans.normalFan (coefficientPolyhedron A.rays (coefficients A 1))) u) = projection u
  shiftedIntegral : ∀ u : Lattice 2,
    shifted.integral (GeneralizedFans.latticeProjection
      (DegenerateNormalFans.normalFan (coefficientPolyhedron A.rays (coefficients A 2))) u) = projection u
  real : ∀ x : RealSpace 2,
    model.real (GeneralizedFans.realProjection
      (DegenerateNormalFans.normalFan (coefficientPolyhedron A.rays (coefficients A 1))) x) =
      ConeMorphismStatements.realExtension projection x
  shiftedReal : ∀ x : RealSpace 2,
    shifted.real (GeneralizedFans.realProjection
      (DegenerateNormalFans.normalFan (coefficientPolyhedron A.rays (coefficients A 2))) x) =
      ConeMorphismStatements.realExtension projection x
  cones : (model.fan.cones : Set (Cone 1)) =
    {⊥, ConeFaceStatements.rayOf (![1] : Lattice 1), ConeFaceStatements.rayOf (![-1] : Lattice 1)}
  rays : RayEnumeration model.fan
  index : Fin rays.count ≃ Fin 2
  vectors : ∀ ρ, rays.vector ρ = if index ρ = 0 then (![1] : Lattice 1) else ![-1]

variable (B : Target A)

/-- [source] CLS2011 [locator] the ample divisor on the ORIGINAL P1 in Example6.2.10.
[relation] EXACT canonical segment[0,1] coefficients ZERO on the positive primitive ray, ONE on the negative primitive ray.
[status] construction [scope] fixes the actual invariant point divisor rather than supplying an arbitrary ample divisor. -/
def targetCoefficients : DivisorCoefficients B.rays := fun ρ => if B.index ρ = 0 then 0 else 1

variable (M : Models A) (h : HasColimit (chartDiagram ℂ A.fan))
variable (G : ToricAmbientVarieties.Geometry A.fan h)

/-- [source] CLS2011 [locator] ALL named-divisor/generation/actual P1/pullback clauses in6.1.2,6.2.6,6.2.10.
[relation] original native ray Cartier lifts identify EVERY original named divisor; actual generation distinguishes D4,D1,shift from D2+D4. EXACT first-coordinate native chart map has polynomial-P1 comparison fixing [1:chi], and the actual canonical target ample divisor pulls back to ORIGINAL D1. The shifted actual source divisor differs by ORIGINAL principal chi^e2 and is linearly equivalent to D1.
[status] statement; unproved [scope] ALL native source/target geometry, Cartier ray lifts/local equations/overlaps, exact quotient coordinates, chart choices/compatibility and P1 isomorphism are outputs. Main geometry/generation/class/pullback assertions are UNPROVED. -/
def geometricStatement : Prop :=
  letI := G.integralNormal.1
  letI : IsIntegral (ToricAmbientVarieties.ambient A.fan h G).scheme := G.integralNormal.1
  letI := G.torusOpen
  ∃ J : HirzebruchIntersections.CartierRays 2 A h G,
  ∃ hu : ∀ k : Fin 4, localEquationsUnitOnOverlapStatement ℂ A.fan h A.rays
    (coefficients A k) (M.data k) G.charts,
  let D := fun k : Fin 4 => toricCartierDivisor ℂ A.fan h A.rays
    (coefficients A k) (M.data k) G.charts G.cover (hu k)
  let prime := fun i : Fin 4 => HirzebruchIntersections.CartierRays.divisor 2 A h G J
    (HirzebruchFans.rayIndex 2 A i)
  let bpf := fun E : CartierDivisor (gluedFanScheme ℂ A.fan h) =>
    Toric.CartierAmplenessStatements.GloballyGenerated (gluedFanScheme ℂ A.fan h)
      (cartierSheaf (gluedFanScheme ℂ A.fan h) E)
  D 0 = prime 3 ∧ D 1 = prime 0 ∧
  D 2 = 3 • prime 0 + prime 1 - prime 3 ∧ D 3 = prime 1 + prime 3 ∧
  bpf (D 0) ∧ bpf (D 1) ∧ bpf (D 2) ∧ ¬ bpf (D 3) ∧
  D 2 = D 1 + principalCartier (gluedFanScheme ℂ A.fan h)
    (ToricBoundaryStatements.rationalCharacterUnit ℂ
      (ToricBoundaryStatements.fanTorusInclusion ℂ A.fan h) (![0,1] : Lattice 2)) ∧
  cartierClassMap (gluedFanScheme ℂ A.fan h) (D 2) =
    cartierClassMap (gluedFanScheme ℂ A.fan h) (D 1) ∧
  ∃ (B : Target A) (ht : HasColimit (chartDiagram ℂ B.model.fan))
    (Gt : ToricAmbientVarieties.Geometry B.model.fan ht)
    (P : FanMorphisms.Choice A.fan B.model.fan projection)
    (hp : FanMorphisms.ChartsCompatible A.fan B.model.fan projection P ht)
    (dt : LocalCartierData B.model.fan B.rays (targetCoefficients A B)),
    letI := Gt.integralNormal.1
    letI := Gt.torusOpen
    ∃ hut : localEquationsUnitOnOverlapStatement ℂ B.model.fan ht B.rays
      (targetCoefficients A B) dt Gt.charts,
    let pc := ToricCartierPullback.coefficients A.fan B.model.fan projection P
      B.rays (targetCoefficients A B) dt A.rays
    ∃ dp : LocalCartierData A.fan A.rays pc,
      (∀ σ, dp.linearPart σ = ToricCartierPullback.pulledPart A.fan B.model.fan projection P
        B.rays (targetCoefficients A B) dt σ) ∧
      ∃ hup : localEquationsUnitOnOverlapStatement ℂ A.fan h A.rays pc dp G.charts,
        let g := FanMorphisms.morphism A.fan B.model.fan projection P ht hp h
        let Dt := toricCartierDivisor ℂ B.model.fan ht B.rays (targetCoefficients A B) dt
          Gt.charts Gt.cover hut
        let Dpull := toricCartierDivisor ℂ A.fan h A.rays pc dp G.charts G.cover hup
        ∃ e : gluedFanScheme ℂ B.model.fan ht ≅ ProjectiveGeometry.projectiveSpace ℂ 1,
          e.hom ≫ ProjectiveGeometry.projectiveProjection ℂ 1 = gluedStructureMap ℂ B.model.fan ht ∧
          ToricBoundaryStatements.fanTorusInclusion ℂ B.model.fan ht ≫ e.hom =
            NormalFanToricSchemes.standardTorusEmbedding ∧
          IsProper g ∧ IsProper (g ≫ e.hom) ∧
          g ≫ gluedStructureMap ℂ B.model.fan ht = gluedStructureMap ℂ A.fan h ∧
          ToricBoundaryStatements.fanTorusInclusion ℂ A.fan h ≫ g =
            ConeMorphismStatements.torusSchemeMorphism ℂ projection ≫
              ToricBoundaryStatements.fanTorusInclusion ℂ B.model.fan ht ∧
          coefficientPolyhedron B.rays (targetCoefficients A B) =
            convexHull ℝ {(0 : RealSpace 1), ![1]} ∧
          VeryAmple.IsAmpleDivisor (gluedFanScheme ℂ B.model.fan ht)
            (gluedStructureMap ℂ B.model.fan ht) Dt ∧
          AmpleSectionDefinition.IsAmple (gluedFanScheme ℂ B.model.fan ht)
            (cartierSheaf (gluedFanScheme ℂ B.model.fan ht) Dt) ∧
          pc = coefficients A 1 ∧ Dpull = D 1 ∧
          ToricCartierPullback.SupportComposition A.fan B.model.fan projection P
            B.rays (targetCoefficients A B) dt A.rays (M.data 1) ∧
          Nonempty (cartierSheaf (gluedFanScheme ℂ A.fan h) (D 1) ≅
            (Scheme.Modules.pullback g).obj (cartierSheaf (gluedFanScheme ℂ B.model.fan ht) Dt))

/-- [source] CLS2011 [locator] Examples6.1.2,6.2.6,6.2.10 with ORIGINAL3.3.5 map.
[relation] the closed ORIGINAL H2 has ALL exact native local/normal-fan models and actual geometric named-divisor/P1/projection/canonical-ample pullback comparisons.
[status] statement; unproved [scope] no technical fan/scheme/geometry/divisor/P1 certificate is an input. The general all-r family in3.3.5 remains separate; the referred original map here is its r=2 instance. -/
def originalInputStatement : Prop :=
  ∃ (A : HirzebruchFans.Data 2) (M : Models A)
    (h : HasColimit (chartDiagram ℂ A.fan)) (G : ToricAmbientVarieties.Geometry A.fan h),
    HirzebruchBpfNormalFans.normalFanStatement A ∧ geometricStatement A M h G

end Toric.FullBook.HirzebruchBpfMorphisms
