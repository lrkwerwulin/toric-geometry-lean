module

public import Toric.FullBook.ProjectiveMonomialSchemes
public import Toric.FullBook.AffineMonomialLimits
public import Toric.CLS.Chapter02.NormalFanExamples
public import Toric.FullBook.OneParameterLimits
public import Toric.FullBook.ToricAmbientVarieties

/-! # Original all-dimensional projective fan and its fixed character charts -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ConeFaceStatements
open Toric.ConeMorphismStatements Toric.CLS.Chapter02.Polytopes

open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

namespace Toric.FullBook.StandardProjectiveSpaces

variable (n : ℕ)

/-- [source] CLS2011 [locator] Example3.1.10 original e0=-sum(ei),e1,...,en.
[relation] SAME original integral simplex-normal ray family, with e0 at indexZERO.
[status] construction reuse [scope] rankzero vectorZERO retained; no changed lattice or figure reading. -/
abbrev ray := CLS.Chapter02.NormalFans.simplexNormalGenerator n

/-- [source] CLS2011 [locator] standard simplex/projective monomial characters in3.1.10.
[relation] exact original characters0,e1,...,en in coordinate orderX0,...,Xn.
[status] construction [scope] not permuted or replaced by a lattice automorphism. -/
def vertex : Fin (n+1) → Lattice n := Fin.cases 0 (fun i => basisVector i)

/-- [source] CLS2011 [locator] fan of ALL proper subsets inExample3.1.10.
[relation] actual independently defined finite-subset positive hull collection.
[status] construction reuse [scope] lower faces and zero cone included, not only maximal cones. -/
abbrev cones := CLS.Chapter02.NormalFans.simplexFan n

/-- [source] CLS2011 [locator] usual jth projective affine chart in3.1.10/Exercise3.1.3.
[relation] actual positive hull of ALL original rays except j, in original order.
[status] construction [scope] zero-dimensional chart is the empty-family zero cone. -/
def maximalCone (j : Fin (n+1)) : Cone n := coneOf (fun i : Fin n => ray n (j.succAbove i))

/-- [source] CLS2011 [locator] original rational affine chart cones in3.1.10.
[relation] EVERY maximal chart has its actual specified integral finite presentation.
[status] proved [scope] rationality only, not projective/fan/coordinate-ring comparison. -/
theorem maximal_rational (j : Fin (n+1)) : RationalPolyhedral (maximalCone n j) :=
  ⟨n,(fun i : Fin n => ray n (j.succAbove i)),rfl⟩

/-- [source] CLS2011 [locator] original coordinate ratio Xi/Xj in usual affine cover.
[relation] actual original difference m_i-m_j of standard simplex characters.
[status] construction [scope] all original homogeneous coordinate labels kept. -/
def generator (j i : Fin (n+1)) : Lattice n := vertex n i-vertex n j

/-- [source] CLS2011 [locator] actual affine characters ofExample3.1.10/Exercise3.1.3.
[relation] EVERY original ratio character belongs to ENTIRE original native dual semigroup of its chart.
[status] statement; unproved [scope] membership witness is OUTPUT of main statement, not supplied as a source model. -/
def membershipStatement : Prop := ∀ j i : Fin (n+1), i ≠ j →
  generator n j i ∈ dualSemigroup (maximalCone n j)

/-- [source] CLS2011 [locator] original Xi/Xj as an actual semigroup element.
[relation] SAME actual original difference character packaged using its exact membership proof.
[status] conditional construction [scope] whole main statement outputs membership; no arbitrary chart generator. -/
def exponent (hm : membershipStatement n) (j i : Fin (n+1)) (hij : i ≠ j) :
    dualSemigroup (maximalCone n j) := ⟨generator n j i,hm j i hij⟩

/-- [source] CLS2011 [locator] usual affine chart coordinate algebra in3.1.10/Exercise3.1.3.
[relation] fixed polynomial substitution sends kth variable to EXACT original Xi/Xj where i skips j in original order.
[status] conditional construction [scope] actual homomorphism fixed before desired generation/bijectivity. -/
def polynomialMap (hm : membershipStatement n) (j : Fin (n+1)) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] AddMonoidAlgebra ℂ (dualSemigroup (maximalCone n j)) :=
  MvPolynomial.aeval (fun i => chi (exponent n hm j (j.succAbove i) (by simp)))

/-- [source] CLS2011 [locator] actual affine semigroup points of original jth chart.
[relation] native characters of SAME whole original dual semigroup.
[status] construction reuse [scope] no free affine point model or source-only generator values. -/
abbrev ChartPoints (j : Fin (n+1)) := AffineMonomialLimits.Points (maximalCone n j)

/-- [source] CLS2011 [locator] original homogeneous coordinates on usual jth affine chart.
[relation] jth coordinateONE and EVERY other original coordinate equals SAME original Xi/Xj character value.
[status] conditional construction [scope] no reordering; ALL chart points of entire semigroup included. -/
def chartVector (hm : membershipStatement n) (j : Fin (n+1)) (p : ChartPoints n j) :
    Fin (n+1) → ℂ := fun i => if hij : i = j then 1 else
      p (Multiplicative.ofAdd (exponent n hm j i hij))

/-- [source] CLS2011 [locator] original affine chart homogeneous vector is actually nonzero.
[relation] SAME original jth coordinate isONE for EVERY actual chart point.
[status] proved [scope] includes rankzero and uses no desired projective identification. -/
theorem chartVector_ne_zero (hm : membershipStatement n) (j : Fin (n+1)) (p : ChartPoints n j) :
    chartVector n hm j p ≠ 0 := by
  intro h
  have hj := congrFun h j
  simp [chartVector] at hj

/-- [source] CLS2011 [locator] original point of usual projective affine chart.
[relation] SAME actual normalized homogeneous vector in native nonzero/C-unit quotient.
[status] conditional construction [scope] no arbitrary projective point dictionary. -/
def chartPoint (hm : membershipStatement n) (j : Fin (n+1)) (p : ChartPoints n j) :=
  Projectivization.mk ℂ (chartVector n hm j p) (chartVector_ne_zero n hm j p)

/-- [source] CLS2011 [locator] usual affine coordinate rings and all pairwise gluing in3.1.10/Exercise3.1.3.
[relation] EVERY original semigroup exponent has unique nonnegative original-generator expansion, fixed polynomial maps are bijective, and each original Xi/Xj supporting face is actual common chart cone with native principal localization.
[status] statement; unproved [scope] membership is output of whole main statement, no desired chart algebra or localization supplied as a source hypothesis. -/
def affineStatement (hm : membershipStatement n) : Prop :=
  (∀ (j : Fin (n+1)) (m : dualSemigroup (maximalCone n j)), ∃! a : Fin n → ℕ,
    (∑ i, a i • generator n j (j.succAbove i)) = m.val) ∧
  (∀ j : Fin (n+1), Function.Bijective (polynomialMap n hm j)) ∧
  ∀ (j k : Fin (n+1)) (hkj : k ≠ j),
    supportingFace (maximalCone n j) (exponent n hm j k hkj) = maximalCone n j ⊓ maximalCone n k ∧
    faceAlgebraLocalizationStatement ℂ (maximalCone n j) (exponent n hm j k hkj)




/-- [source] CLS2011 [locator] actual jth native fan chart index ofExample3.1.10.
[relation] EXACT original maximal cone in SAME original all-proper-subset fan.
[status] conditional construction [scope] all maximal membership witnesses OUTPUT in whole main statement. -/
def chartIndex (fan : FiniteRationalFan n)
    (hmax : ∀ j : Fin (n+1), maximalCone n j ∈ fan.cones) (j : Fin (n+1)) :
    ConeIndex fan := ⟨maximalCone n j,hmax j⟩

/-- [source] CLS2011 [locator] original homogeneous complex points of Pn in3.1.10.
[relation] SAME direct coordinate SpecC morphism evaluated at actual complex base prime.
[status] construction [scope] original polynomial Proj and specified homogeneous coordinates. -/
def supportPoint (p : ProjectiveCoordinatePoints.Points (n+1)) :
    ProjectiveGeometry.projectiveSpace ℂ n :=
  ProjectiveCoordinatePoints.point p ComplexFanPoints.basePoint

/-- [source] CLS2011 [locator] Zariski topology on original Pn in3.1.10.
[relation] SAME direct polynomial-Proj point map induces Zariski topology on original homogeneous quotient points.
[status] construction [scope] ordinary complex quotient topology remains independently fixed by native Projectivization. -/
@[instance_reducible] def zariskiTopology :
    TopologicalSpace (ProjectiveCoordinatePoints.Points (n+1)) :=
  TopologicalSpace.induced (supportPoint n) inferInstance

/-- [source] CLS2011 [locator] original Pn and fan complex-point comparison in3.1.10.
[relation] SAME direct homogeneous SpecC point followed by SAME native scheme iso inverse preserves original complex base.
[status] definition of comparison requirement [scope] actual base proof is an OUTPUT of full source statement. -/
def FanOverBase (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram ℂ fan))
    (e : gluedFanScheme ℂ fan h ≅ ProjectiveGeometry.projectiveSpace ℂ n) : Prop :=
  ∀ p : ProjectiveCoordinatePoints.Points (n+1),
    (ProjectiveCoordinatePoints.point p ≫ e.inv) ≫ gluedStructureMap ℂ fan h = 𝟙 _

/-- [source] CLS2011 [locator] specified original homogeneous points as native fan C-points in3.1.10.
[relation] SAME direct polynomial-Proj point and SAME scheme iso inverse, over SAME complex base.
[status] conditional construction [scope] exact base/bijection/BOTH topology comparisons are OUTPUTS; no free point dictionary. -/
def toFanPoint (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram ℂ fan))
    (e : gluedFanScheme ℂ fan h ≅ ProjectiveGeometry.projectiveSpace ℂ n)
    (hb : FanOverBase n fan h e) (p : ProjectiveCoordinatePoints.Points (n+1)) :
    ComplexFanPoints.Points fan h := ⟨ProjectiveCoordinatePoints.point p ≫ e.inv,hb p⟩

/-- [source] CLS2011 [locator] FULLExample3.1.10 and usual affine cover inExercise3.1.3.
[relation] literal ALL-proper-subset fan is the ORIGINAL standard-simplex normal fan and its native chart scheme is actual polynomial Pn, fixing original C/torus/ALL original affine coordinate maps and ALL full-prime chart images.
[status] statement; unproved [scope] every n includingZERO; all native fan/colimit/Geometry/maximal memberships/semigroup memberships/affine-algebra/localization/projective comparisons are OUTPUTS. No arbitrary Pn model, lattice change or desired affine cover supplied as hypothesis. -/
def originalInputStatement : Prop :=
  CLS.Chapter02.NormalFans.standardSimplexNormalFanStatement n ∧
  CLS.Chapter02.NormalFans.IsFan (cones n) ∧
  ProjectiveCoordinatePoints.comparisonStatement (n+1) ∧
  (∃ (fan : FiniteRationalFan n) (_hc : (fan.cones : Set (Cone n)) = cones n)
    (h : HasColimit (chartDiagram ℂ fan)), ToricAmbientVarieties.Geometry fan h) ∧
  ∀ (fan : FiniteRationalFan n) (_hc : (fan.cones : Set (Cone n)) = cones n)
    (h : HasColimit (chartDiagram ℂ fan)) (_G : ToricAmbientVarieties.Geometry fan h),
    ∃ (hmax : ∀ j : Fin (n+1), maximalCone n j ∈ fan.cones) (hm : membershipStatement n),
      affineStatement n hm ∧
      ∃ e : gluedFanScheme ℂ fan h ≅ ProjectiveGeometry.projectiveSpace ℂ n,
        e.hom ≫ ProjectiveGeometry.projectiveProjection ℂ n = gluedStructureMap ℂ fan h ∧
        (∃ hb : FanOverBase n fan h e,
          Function.Bijective (toFanPoint n fan h e hb) ∧
          @Topology.IsOpenEmbedding _ _
            (inferInstance : TopologicalSpace (ProjectiveCoordinatePoints.Points (n+1)))
            (ComplexFanPoints.classicalTopology fan h) (toFanPoint n fan h e hb) ∧
          @Topology.IsOpenEmbedding _ _ (zariskiTopology n)
            (ComplexFanPoints.zariskiTopology fan h) (toFanPoint n fan h e hb)) ∧
        ToricBoundaryStatements.fanTorusInclusion ℂ fan h ≫ e.hom =
          ProjectiveMonomialSchemes.ambientMap (vertex n) (Nat.succ_pos n) ∧
        ∀ j : Fin (n+1),
          Set.range (chartInclusion ℂ fan h (chartIndex n fan hmax j) ≫ e.hom) =
            (Proj.basicOpen (ProjectiveGeometry.projectiveGrading ℂ n) (MvPolynomial.X j)).carrier ∧
          ∀ p : ChartPoints n j,
            OneParameterLimits.pointMorphism (maximalCone n j)
              (fan.rational (chartIndex n fan hmax j).val (chartIndex n fan hmax j).property) p ≫
                chartInclusion ℂ fan h (chartIndex n fan hmax j) ≫ e.hom =
                  ProjectiveCoordinatePoints.point (chartPoint n hm j p)


end Toric.FullBook.StandardProjectiveSpaces
