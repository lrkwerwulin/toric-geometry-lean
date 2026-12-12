module

public import Toric.FullBook.FiveRayFans
public import Toric.FullBook.MoriExtremalRays
public import Toric.FullBook.ToricWallIntersections
public import Mathlib.Algebra.GCDMonoid.Finset

/-! # Nine original wall relations, primitive classes and the ACTUAL five-ray Mori cone -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements
open scoped BigOperators Classical

namespace Toric.FullBook.FiveRayMori

/-- [source] CLS2011 [locator] normalized r(tau03) in Exercise6.4.5(a).
[relation] EXACT original integer relation vector (2,0,1,0,1).
[status] construction [scope] coefficients follow from the written original rays; geometric curve comparison is separate. -/
def r03 : Fin 5 → ℤ := ![2, 0, 1, 0, 1]

/-- [source] CLS2011 [locator] normalized r(tau24) in Exercise6.4.5(a).
[relation] EXACT original integer relation vector (0,1,-1,1,-1).
[status] construction [scope] both original opposite-ray coefficients are positive. -/
def r24 : Fin 5 → ℤ := ![0, 1, -1, 1, -1]

/-- [source] CLS2011 [locator] normalized r(tau02) in Exercise6.4.5(a).
[relation] EXACT original integer relation vector (2,1,0,1,0).
[status] construction [scope] normalization is integer gcd ONE, not an assigned geometric degree. -/
def r02 : Fin 5 → ℤ := ![2, 1, 0, 1, 0]

/-- [source] CLS2011 [locator] all nine normalized original wall relations in Exercise6.4.5(a).
[relation] original walls02,04 have r02; wall24 has r24; the other SIX have r03.
[status] construction [scope] wall order is exactly FiveRayFans.wallLabels. Native actual wall relations are separately targeted. -/
def wallCoefficients (i : Fin 9) : Fin 5 → ℤ :=
  if i = 1 ∨ i = 3 then r02 else if i = 7 then r24 else r03

/-- [source] CLS2011 [locator] original primitive-vector relations in Exercise6.4.5.
[relation] the exact original integral ray sum of a five-entry relation vector.
[status] construction [scope] all coordinates lie in the ORIGINAL integer lattice. -/
def integralSum (b : Fin 5 → ℤ) : Lattice 3 := ∑ i : Fin 5, b i • FiveRayFans.ray i

/-- [source] CLS2011 [locator] the nine original normalized relations in Exercise6.4.5(a).
[relation] EVERY specified original wall coefficient vector has ZERO original integer ray sum and gcd of ALL five absolute coefficients ONE.
[status] proved [scope] exact finite integer calculation, preserving the original gcd normalization. -/
theorem normalized_relations : ∀ i : Fin 9,
    integralSum (wallCoefficients i) = 0 ∧
      Finset.univ.gcd (fun ρ : Fin 5 => (wallCoefficients i ρ).natAbs) = 1 := by
  intro i
  fin_cases i <;> decide

/-- [source] CLS2011 [locator] precisely THREE distinct original relations in Exercise6.4.5(a).
[relation] the three exact original integer vectors are pairwise distinct and every original wall vector is one of them.
[status] proved [scope] genuine vector equality, not a count of free relation labels. -/
theorem three_distinct : r03 ≠ r24 ∧ r03 ≠ r02 ∧ r24 ≠ r02 ∧
    ∀ i : Fin 9, wallCoefficients i = r03 ∨ wallCoefficients i = r24 ∨ wallCoefficients i = r02 := by
  decide

/-- [source] CLS2011 [locator] Exercise6.4.5(b).
[relation] the EXACT original gcd-one wall vectors satisfy r03+r24=r02.
[status] proved [scope] this arithmetic identity does not itself prove actual Mori extremality. -/
theorem relation_add : r03 + r24 = r02 := by decide

/-- [source] CLS2011 [locator] read the primitive collection from positive entries in Exercise6.4.5(c).
[relation] original labels with STRICTLY positive original integer wall coefficients.
[status] construction [scope] sign support is computed before any primitive classification or geometric extremality assertion. -/
def positiveLabels (b : Fin 5 → ℤ) : Finset (Fin 5) := Finset.univ.filter (fun i => 0 < b i)

/-- [source] CLS2011 [locator] Exercise6.4.5(c) and the two primitive collections in Example6.4.8.
[relation] positive supports of the TWO original extremal candidate relations are EXACTLY {0,2,4} and {1,3}.
[status] proved [scope] actual primitive relation/class correspondence is separately targeted. -/
theorem positive_supports : positiveLabels r03 = {0, 2, 4} ∧ positiveLabels r24 = {1, 3} := by decide

variable (A : FiveRayFans.Data 0)

/-- [source] CLS2011 [locator] original relations in Exercise6.4.5.
[relation] transfer the exact original integer coefficients to ALL original native ray indices, cast to real coefficients.
[status] construction [scope] preserves every zero, sign and the original exhaustive labeling. -/
def coefficients (b : Fin 5 → ℤ) : Fin A.rays.count → ℝ := fun ρ => (b (A.index ρ) : ℝ)

/-- [source] CLS2011 [locator] original P13 in Examples6.4.8,6.4.12.
[relation] the exact ORIGINAL native two-ray collection {1,3}.
[status] construction [scope] original finite native indices, not an abstract collection label. -/
def p13 : Finset (Fin A.rays.count) := ({1, 3} : Finset (Fin 5)).image A.index.symm

/-- [source] CLS2011 [locator] original P024 in Examples6.4.8,6.4.12.
[relation] the exact ORIGINAL native three-ray collection {0,2,4}.
[status] construction [scope] overlap of this collection with its minimal cone rays2,4 is retained. -/
def p024 : Finset (Fin A.rays.count) := ({0, 2, 4} : Finset (Fin 5)).image A.index.symm

variable (h : HasColimit (chartDiagram ℂ A.fan)) (G : ToricAmbientVarieties.Geometry A.fan h)
variable [IsIntegral (ToricAmbientVarieties.ambient A.fan h G).scheme]
variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient A.fan h G))

/-- [source] CLS2011 [locator] actual original walls of Exercise6.4.5.
[relation] exact original nine walls, their canonical complete reduced orbit curves and their actual native opposite-ray layouts.
[status] structure definition [scope] no numerical class, relation coefficient, intersection number or extremality is a field. -/
structure Geometry where
  walls : FiveRayFans.Walls A
  curves : ∀ i : Fin 9, ToricWallCurves.Properties A.fan h (walls.wall i)
  layouts : ∀ i : Fin 9, ToricWallRelations.Layout A.fan A.rays (walls.wall i)

/-- [source] CLS2011 [locator] the ORIGINAL canonical wall curves of Exercise6.4.5.
[relation] the actual original complete reduced orbit curve for the chosen ORIGINAL wall support.
[status] construction [scope] no chosen parametrization or numerical vector replaces its original closed support. -/
def curve (T : Geometry A h) (i : Fin 9) : CompleteCurves.Curve (ToricAmbientVarieties.ambient A.fan h G) :=
  ToricWallCurves.curve A.fan h (T.walls.wall i) G (T.curves i)

/-- [source] CLS2011 [locator] actual original wall relations of Exercise6.4.5(a).
[relation] EVERY native original wall layout admits an actual positive opposite-ray relation with EXACTLY its prescribed original gcd-one coefficients.
[status] statement; unproved [scope] the integer arithmetic and actual fan-cone relation are independent until this comparison target. -/
def wallRelationsStatement (T : Geometry A h) : Prop := ∀ i : Fin 9,
  ∃ q : ToricWallRelations.Relation A.fan A.rays (T.walls.wall i) (T.layouts i),
    q.coefficient = coefficients A (wallCoefficients i)

variable (D : ToricDualSequences.Data A.fan h G A.rays K)
variable (E : ToricDualSequences.Exactness A.fan h G A.rays K D)

/-- [source] CLS2011 [locator] r(tau) as an actual numerical class in Exercise6.4.5.
[relation] the ORIGINAL specified coefficient vector belongs to the ACTUAL original ray-sum kernel.
[status] definition [scope] its proof is concluded below, not assumed as an unrelated class-coordinate certificate. -/
def Kernel (b : Fin 5 → ℤ) : Prop := ToricRayClasses.alphaStar A.fan A.rays (coefficients A b) = 0

/-- [source] CLS2011 [locator] actual normalized wall-relation classes in Exercise6.4.5.
[relation] the inverse of the CONSTRUCTED actual original beta-star isomorphism applied to the EXACT original relation vector.
[status] construction conditional on the original exact sequence and zero proof [scope] no arbitrary coefficient-to-curve map is supplied. -/
def relationClass (b : Fin 5 → ℤ) (hb : Kernel A b) :
    NumericalSpaces.CurveSpace (ToricAmbientVarieties.ambient A.fan h G) K :=
  ToricDualSequences.classOfRelation A.fan h G A.rays K D E ⟨coefficients A b, hb⟩

/-- [source] CLS2011 [locator] actual wall intersection coordinates in Exercise6.4.5.
[relation] the CONSTRUCTED actual normalized relation class has EVERY exact ORIGINAL intersection coordinate.
[status] proved conditional on the exact original dual sequence [scope] original beta-star is the representative-constrained actual geometric intersection map. -/
theorem relationClass_coefficients (b : Fin 5 → ℤ) (hb : Kernel A b) :
    ToricRayClasses.betaStar A.fan h G A.rays K D.rays D.intersection
      (relationClass A h G K D E b hb) = coefficients A b :=
  ToricDualSequences.classOfRelation_coefficients A.fan h G A.rays K D E _

/-- [source] CLS2011 [locator] the actual original wall classes and normalization in Exercise6.4.5.
[relation] EVERY actual original wall curve is a STRICTLY positive multiple of its actual gcd-normalized relation class, and its ACTUAL cohomological ray intersections have the same positive proportionality form.
[status] statement; unproved [scope] an integer normalized vector is NOT defined to equal an original geometric curve class. Original zero proofs and scaling constants are conclusions. -/
def wallScalingStatement (T : Geometry A h) : Prop := ∀ i : Fin 9,
  ∃ hi : Kernel A (wallCoefficients i),
    (∃ s : ℝ, 0 < s ∧ NumericalSpaces.curveClass (ToricAmbientVarieties.ambient A.fan h G) K
      (curve A h G T i) = s • relationClass A h G K D E (wallCoefficients i) hi) ∧
    (∃ s : ℝ, 0 < s ∧ ∀ ρ : Fin A.rays.count,
      (ToricWallIntersections.number A.fan h G A.rays K D.rays (T.walls.wall i) (T.curves i) ρ : ℝ) =
        s * coefficients A (wallCoefficients i) ρ)

/-- [source] CLS2011 [locator] corresponding primitive classes in Exercise6.4.5(c).
[relation] actual original P13 and P024 relations exist with coefficients r24 and ONE HALF r03; their CONSTRUCTED actual primitive numerical classes are respectively class24 and ONE HALF class03.
[status] statement; unproved [scope] original P024 overlaps minimal-cone rays2,4. Relation, kernel and primitive-class geometry existence are conclusions, not assigned data. -/
def primitiveCorrespondenceStatement (h03 : Kernel A r03) (h24 : Kernel A r24) : Prop :=
  ∃ q13 : PrimitiveRelations.Relation A.fan A.rays (p13 A),
    ∃ q024 : PrimitiveRelations.Relation A.fan A.rays (p024 A),
      PrimitiveNumericalRelations.coefficients A.fan A.rays (p13 A) q13 = coefficients A r24 ∧
      PrimitiveNumericalRelations.coefficients A.fan A.rays (p024 A) q024 = (1 / 2 : ℝ) • coefficients A r03 ∧
      ∃ k13 : PrimitiveNumericalRelations.kernelStatement A.fan A.rays (p13 A) q13,
        ∃ k024 : PrimitiveNumericalRelations.kernelStatement A.fan A.rays (p024 A) q024,
          relationClass A h G K D E r24 h24 =
            PrimitiveNumericalRelations.primitiveClass A.fan A.rays h G K D E (p13 A) q13 k13 ∧
          relationClass A h G K D E r03 h03 = (2 : ℝ) •
            PrimitiveNumericalRelations.primitiveClass A.fan A.rays h G K D E (p024 A) q024 k024

/-- [source] CLS2011 [locator] actual extremal walls and Mori generation in Exercise6.4.5(b)(c).
[relation] the TWO fixed original normalized classes are nonzero genuine ACTUAL Mori-face generators, generate the ACTUAL Mori cone, and the ORIGINAL walls03,24 are extremal with their correct original primitive collections.
[status] statement; unproved [scope] original wall curves, actual exact sequence and all original zero proofs/primitive relations are concluded. Arithmetic vector addition alone is not used as a proof of geometric extremality. -/
def moriStatement (T : Geometry A h) : Prop := ∃ h03 : Kernel A r03, ∃ h24 : Kernel A r24,
  MoriExtremalRays.IsExtremalClass (ToricAmbientVarieties.ambient A.fan h G) K
    (relationClass A h G K D E r03 h03) ∧
  MoriExtremalRays.IsExtremalClass (ToricAmbientVarieties.ambient A.fan h G) K
    (relationClass A h G K D E r24 h24) ∧
  NefMoriCones.moriCone (ToricAmbientVarieties.ambient A.fan h G) K =
    PointedCone.hull ℝ {relationClass A h G K D E r03 h03, relationClass A h G K D E r24 h24} ∧
  MoriExtremalRays.IsExtremalWall A.fan h G K (T.walls.wall 2) (T.curves 2) ∧
  MoriExtremalRays.IsExtremalWall A.fan h G K (T.walls.wall 7) (T.curves 7) ∧
  primitiveCorrespondenceStatement A h G K D E h03 h24

/-- [source] CLS2011 [locator] Examples6.4.8,6.4.12 and ALL written relation/class assertions in Exercise6.4.5(a)(b)(c).
[relation] the ORIGINAL complete projective simplicial fan has exact native primitive classification, original geometric dual sequence and all original wall/curve/relation/Mori/primitive comparison conclusions.
[status] statement; unproved [scope] every actual original geometry and numerical-exactness witness is concluded; the separate common-class three-nef comparison handles part(d). -/
def originalInputStatement : Prop := ∃ A : FiveRayFans.Data 0,
  FiveRayFans.fanProperties A ∧ FiveRayFans.primitiveClassificationStatement A ∧
  ∃ h : HasColimit (chartDiagram ℂ A.fan), ∃ G : ToricAmbientVarieties.Geometry A.fan h,
    letI : IsIntegral (ToricAmbientVarieties.ambient A.fan h G).scheme :=
      (ToricAmbientVarieties.ambient A.fan h G).integral
    ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ A.fan h) ∧
    ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient A.fan h G),
      ∃ D : ToricDualSequences.Data A.fan h G A.rays K,
        ∃ E : ToricDualSequences.Exactness A.fan h G A.rays K D,
          ∃ T : Geometry A h, wallRelationsStatement A h T ∧
            wallScalingStatement A h G K D E T ∧ moriStatement A h G K D E T

end Toric.FullBook.FiveRayMori
