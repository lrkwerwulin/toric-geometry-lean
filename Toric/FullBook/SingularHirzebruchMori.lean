module

public import Toric.FullBook.SingularHirzebruchIntersections
public import Toric.FullBook.PrimitiveNumericalRelations
public import Toric.FullBook.MoriExtremalRays

/-! # Actual primitive classes and ALL extremal walls of CLS Exercise 6.4.7(c) -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements
open Toric.ConeFaceStatements
open scoped BigOperators Classical

namespace Toric.FullBook.SingularHirzebruchMori

variable (r : ℕ)

/-- [source] CLS2011 [locator] the original primitive collections requested in Exercise6.4.7(c).
[relation] the TWO exact original collections P13 and P24, in source labels one through four.
[status] construction [scope] Lean labels are zero-based; native primitive classification is a separate target. -/
def labels : Fin 2 → Finset (Fin 4) := ![{0, 2}, {1, 3}]

/-- [source] CLS2011 [locator] original primitive-vector calculation for Exercise6.4.7(c).
[relation] cast the ORIGINAL modified integral ray into the original rational coordinate space.
[status] construction [scope] no arbitrary ray configuration or numerical class is inserted. -/
def rationalRay (i : Fin 4) : Fin 2 → ℚ := fun k => (SingularHirzebruchFans.ray r i k : ℚ)

/-- [source] CLS2011 [locator] the P13 primitive relation requested in Exercise6.4.7(c).
[relation] ORIGINAL u1+u3=((r-1)/r)u1+(1/r)u2, retaining the ORIGINAL overlap ray u1.
[status] proved [scope] exact rational vector calculation in the printed r>1 domain, not a claim that formal coefficients are geometric curve intersections. -/
theorem relation13 (hr : 1 < r) : rationalRay r 0 + rationalRay r 2 =
    (((r : ℚ) - 1) / r) • rationalRay r 0 + (1 / (r : ℚ)) • rationalRay r 1 := by
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  ext k
  fin_cases k <;> norm_num [rationalRay, SingularHirzebruchFans.ray] <;> field_simp [hr0] <;> ring

/-- [source] CLS2011 [locator] the P24 primitive relation requested in Exercise6.4.7(c).
[relation] the EXACT original integral relation u2+u4=0.
[status] proved [scope] the native minimal cone is separately required to be the actual zero cone. -/
theorem relation24 : SingularHirzebruchFans.ray r 1 + SingularHirzebruchFans.ray r 3 = 0 := by
  ext k
  fin_cases k <;> simp [SingularHirzebruchFans.ray]

/-- [source] CLS2011 [locator] original primitive relation coefficient vectors in Exercise6.4.7(c).
[relation] exact original vectors r(P13)=(1/r,-1/r,1,0) and r(P24)=(0,1,0,1).
[status] construction [scope] P13 overlap is retained; original actual primitive-class comparison is a separate target. -/
def primitiveVector : Fin 2 → (Fin 4 → ℚ) :=
  ![![1 / (r : ℚ), -(1 / (r : ℚ)), 1, 0], ![0, 1, 0, 1]]

variable (A : SingularHirzebruchFans.Data r)

/-- [source] CLS2011 [locator] native original primitive collections in Exercise6.4.7(c).
[relation] the exact ORIGINAL native finite ray collection for P13 or P24.
[status] construction [scope] uses the same original exhaustive ray-label bijection. -/
def collection (i : Fin 2) : Finset (Fin A.rays.count) := (labels i).image A.index.symm

/-- [source] CLS2011 [locator] determine ALL primitive collections for Exercise6.4.7(c).
[relation] native original primitive collections are EXACTLY original P13 and P24.
[status] statement; unproved [scope] actual fan-cone minimal noncontainment is used, not an arbitrary assigned collection predicate. -/
def primitiveClassificationStatement : Prop := ∀ P : Finset (Fin A.rays.count),
  CoxRing.IsPrimitiveCollection A.rays P ↔ P.image A.index = labels 0 ∨ P.image A.index = labels 1

/-- [source] CLS2011 [locator] the native original primitive coefficient vector in Exercise6.4.7(c).
[relation] transfer the EXACT original rational coefficients to every native original ray index and cast to real values.
[status] construction [scope] no coefficient-to-curve map is supplied. -/
def coefficients (i : Fin 2) : Fin A.rays.count → ℝ := fun ρ => (primitiveVector r i (A.index ρ) : ℝ)

variable (h : HasColimit (chartDiagram ℂ A.fan)) (G : ToricAmbientVarieties.Geometry A.fan h)
variable [IsIntegral (ToricAmbientVarieties.ambient A.fan h G).scheme]
variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient A.fan h G))
variable (D : ToricDualSequences.Data A.fan h G A.rays K)
variable (E : ToricDualSequences.Exactness A.fan h G A.rays K D)
variable (T : SingularHirzebruchIntersections.Realization r A h)

/-- [source] CLS2011 [locator] numerical classes of the ORIGINAL curves in Exercise6.4.7(c).
[relation] the actual numerical real class of the ORIGINAL canonical complete ray curve.
[status] construction [scope] independent of the displayed primitive vectors and candidate intersection matrix. -/
def curveClass (i : Fin 4) : NumericalSpaces.CurveSpace (ToricAmbientVarieties.ambient A.fan h G) K :=
  NumericalSpaces.curveClass (ToricAmbientVarieties.ambient A.fan h G) K
    (SingularHirzebruchIntersections.curve r A h G T i)

/-- [source] CLS2011 [locator] actual primitive relations and corresponding original curve classes for Exercise6.4.7(c).
[relation] original P13 has actual minimal cone12 and vector(1/r,-1/r,1,0); P24 has actual zero cone and vector(0,1,0,1). Their CONSTRUCTED native betaStar-inverse primitive classes are EXACTLY the ORIGINAL actual curves D2 and D3.
[status] statement; unproved [scope] every native relation/minimality/kernel/actual-class witness is concluded. The shared original ray of P13 and cone12 is NOT removed. -/
def primitiveComparisonStatement : Prop := ∀ i : Fin 2,
  ∃ q : PrimitiveRelations.Relation A.fan A.rays (collection r A i),
    q.cone.val = (if i = 0 then SingularHirzebruchFans.adjacentCone r 0 1 else ⊥) ∧
    PrimitiveNumericalRelations.coefficients A.fan A.rays (collection r A i) q = coefficients r A i ∧
    ∃ kq : PrimitiveNumericalRelations.kernelStatement A.fan A.rays (collection r A i) q,
      PrimitiveNumericalRelations.primitiveClass A.fan A.rays h G K D E (collection r A i) q kq =
        curveClass r A h G K T (if i = 0 then 1 else 2)

/-- [source] CLS2011 [locator] exact actual original curve relations used to determine extrema in Exercise6.4.7(c).
[relation] actual original classes satisfy D1=(1/r)D3 and D4=D2+(1/r)D3, with D2,D3 their ORIGINAL independent candidates.
[status] statement; unproved [scope] equalities are in the ACTUAL original numerical curve tensor space, not assigned rational coordinates. -/
def curveRelationsStatement : Prop :=
  curveClass r A h G K T 0 = (1 / (r : ℝ)) • curveClass r A h G K T 2 ∧
  curveClass r A h G K T 3 = curveClass r A h G K T 1 + (1 / (r : ℝ)) • curveClass r A h G K T 2

/-- [source] CLS2011 [locator] determine ALL ORIGINAL extremal ray walls in Exercise6.4.7(c).
[relation] in the exact original four-wall realization, ORIGINAL walls1,2,3 are extremal and wall4 is NOT.
[status] statement; unproved [scope] actual nonzero numerical class and genuine facehood of the actual Mori cone define extremality. Source domain r>1 is retained in the closed statement. -/
def extremalCriterionStatement : Prop := ∀ i : Fin 4,
  MoriExtremalRays.IsExtremalWall A.fan h G K (T.walls.wall i) (T.curves i) ↔ i ≠ 3

/-- [source] CLS2011 [locator] ALL native original extremal walls in Exercise6.4.7(c).
[relation] EVERY original native wall has its actual canonical complete curve and is extremal EXACTLY for original supports ray1,ray2,ray3.
[status] statement; unproved [scope] exhausts all actual wall supports and does not restrict the answer to a supplied list lacking reverse orientations or geometry. -/
def allWallsExtremalityStatement : Prop := ∀ W : ToricWalls.Wall A.fan,
  ∃ P : ToricWallCurves.Properties A.fan h W,
    MoriExtremalRays.IsExtremalWall A.fan h G K W P ↔
      W.face.val = rayOf (SingularHirzebruchFans.ray r 0) ∨
      W.face.val = rayOf (SingularHirzebruchFans.ray r 1) ∨
      W.face.val = rayOf (SingularHirzebruchFans.ray r 2)

/-- [source] CLS2011 [locator] actual Mori faces/generators implicit in determining the original extrema in Exercise6.4.7(c).
[relation] ORIGINAL actual classes D2,D3 are nonzero genuine Mori-face generators and their ACTUAL nonnegative hull is the entire ORIGINAL Mori cone.
[status] statement; unproved [scope] the classes were independently constructed from original canonical curves. No free coordinate cone or prescribed intersection matrix defines Mori. -/
def moriStatement : Prop :=
  MoriExtremalRays.IsExtremalClass (ToricAmbientVarieties.ambient A.fan h G) K (curveClass r A h G K T 1) ∧
  MoriExtremalRays.IsExtremalClass (ToricAmbientVarieties.ambient A.fan h G) K (curveClass r A h G K T 2) ∧
  NefMoriCones.moriCone (ToricAmbientVarieties.ambient A.fan h G) K =
    PointedCone.hull ℝ {curveClass r A h G K T 1, curveClass r A h G K T 2}

/-- [source] CLS2011 [locator] ALL original primitive-relation/extremal-wall assertions of Exercise6.4.7(c), together with original part(b).
[relation] the SAME actual original four-ray geometry, original Cartier/intersection realization and original dual exact sequence satisfy all primitive/curve/Mori/extremal assertions.
[status] statement; unproved [scope] all class/degree comparisons are actual original geometric statements, not conclusions assumed in definitions. -/
def conclusions : Prop := SingularHirzebruchIntersections.conclusions r A h G K D.rays T ∧
  primitiveClassificationStatement r A ∧ primitiveComparisonStatement r A h G K D E T ∧
  curveRelationsStatement r A h G K T ∧ moriStatement r A h G K T ∧
  extremalCriterionStatement r A h G K T ∧ allWallsExtremalityStatement r A h G K

/-- [source] CLS2011 [locator] complete written answer to Exercise6.4.7(a)(b)(c) from the ORIGINAL modified rays.
[relation] every ORIGINAL r>1 has the exact original fan and actual geometry, its actual TWO-point singular locus, exact original Cartier/congruence/intersection answer, native primitive relations and ALL actual extremal wall/Mori conclusions.
[status] statement; unproved [scope] original r is the ONLY input. Fan/normalization/curve/Cartier/actual group/pairing/exactness/kernel/primitive witnesses are all conclusions. No singularity, matrix or cone is assigned by definition. -/
def originalInputStatement : Prop := 1 < r → ∃ A : SingularHirzebruchFans.Data r,
  SingularHirzebruchFans.fanProperties r A ∧ ∃ h : HasColimit (chartDiagram ℂ A.fan),
    ∃ G : ToricAmbientVarieties.Geometry A.fan h,
      letI : IsIntegral (ToricAmbientVarieties.ambient A.fan h G).scheme :=
        (ToricAmbientVarieties.ambient A.fan h G).integral
      (∀ W : SingularHirzebruchFans.Walls r A, SingularHirzebruchFans.singularityStatement r A h G W) ∧
      ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ A.fan h) ∧
      ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient A.fan h G),
        ∃ D : ToricDualSequences.Data A.fan h G A.rays K,
          ∃ E : ToricDualSequences.Exactness A.fan h G A.rays K D,
            ∃ T : SingularHirzebruchIntersections.Realization r A h, conclusions r A h G K D E T

end Toric.FullBook.SingularHirzebruchMori
