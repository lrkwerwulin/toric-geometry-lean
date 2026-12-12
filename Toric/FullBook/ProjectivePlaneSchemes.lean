module

public import Toric.FullBook.ProjectivePlaneOrbits
public import Toric.FullBook.OrbitConeCorrespondence
public import Toric.CLS.Chapter02.NormalFans

/-! # ORIGINAL P2 Proj, printed affine characters, native fan scheme and orbit schemes -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.ConeMorphismStatements Toric.FanSchemeStatements

namespace Toric.FullBook.ProjectivePlaneSchemes

attribute [local instance] MvPolynomial.gradedAlgebra

open ProjectivePlaneData ProjectivePlaneOrbits

/-- [source] CLS2011 [locator] ORIGINAL P2 inExamples3.1.9/3.2.1; Stacks projective space.
[relation] ACTUAL Proj of SAME standard graded C[X0,X1,X2].
[status] definition reuse [scope] fixed original scalars/coordinate order. -/
abbrev space : Scheme := ProjectiveGeometry.projectiveSpace ℂ 2

/-- [source] CLS2011 [locator] original complex projective plane structure,3.1.9/3.2.1.
[relation] SAME native original degree-zero/scalar structure map toSpecC.
[status] construction reuse [scope] not an arbitrary complex structure on an isomorphic scheme. -/
def base : space ⟶ Spec (CommRingCat.of ℂ) := ProjectiveGeometry.projectiveProjection ℂ 2

/-- [source] CLS2011 [locator] FIRST assertion ofExample3.1.9, referring toExample2.3.4.
[relation] the ACTUAL normal fan of SAME original convex hull(0,e1,e2) is EXACT original seven-cone collection.
[status] statement; unproved [scope] native inward-facet-normal/nonempty-face normal fan used; not silently inferred from an unrelated projective scheme isomorphism. -/
def simplexFanStatement : Prop :=
  Toric.CLS.Chapter02.NormalFans.normalFan (Toric.CLS.Chapter02.Polytopes.standardSimplex 2) =
    Set.range cone

/-- [source] CLS2011 [locator] original diagonal action underlyingExample3.2.1.
[relation] ACTUAL invertible matrix diag(1,s,t), with exact inverse complex-unit coefficients.
[status] construction [scope] fixed original T_N; no free GL change of coordinates. -/
def diagonal (t : Torus ℂ 2) : Matrix.GeneralLinearGroup (Fin 3) ℂ where
  val := Matrix.diagonal (fun j => (actionWeights t j : ℂ))
  inv := Matrix.diagonal (fun j => (((actionWeights t j)⁻¹ : ℂˣ) : ℂ))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    exact congrArg (fun a : ℂˣ => (a : ℂ)) (mul_inv_cancel (actionWeights t j))
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    exact congrArg (fun a : ℂˣ => (a : ℂ)) (inv_mul_cancel (actionWeights t j))

/-- [source] CLS2011 [locator] ACTUAL original scheme translation onP2,Example3.2.1.
[relation] native Proj morphism of SAME original diagonal polynomial substitution.
[status] construction [scope] morphism/inverse laws supplied by native original matrix construction, not a chosen point action extension. -/
def translation (t : Torus ℂ 2) : space ⟶ space := ProjectiveMatrixMaps.map ℂ (diagonal t)

/-- [source] CLS2011 [locator] original homogeneous quotient points as original scheme points,3.2.1.
[relation] SAME constructed polynomial-Proj C-point morphism evaluated at actual unique prime of C.
[status] construction [scope] exact canonical P0 isomorphism witness is an OUTPUT of full source statement. -/
def supportPoint (h0 : IsIso (ProjectiveGeometry.projectiveProjection ℂ 0)) (p : Points) : space :=
  ProjectivePointSchemes.point h0 p ComplexFanPoints.basePoint

/-- [source] CLS2011 [locator] Zariski topology of SAME original P2 in3.2.1/3.2.6 illustration.
[relation] native original Proj-point map induces topology on SAME homogeneous quotient points.
[status] construction [scope] not identified with ordinary complex quotient topology; actual canonical comparison witnesses are outputs. -/
@[instance_reducible] def zariskiTopology (h0 : IsIso (ProjectiveGeometry.projectiveProjection ℂ 0)) :
    TopologicalSpace Points := TopologicalSpace.induced (supportPoint h0) inferInstance

/-- [source] CLS2011 [locator] printed ORIGINAL maximal affine charts,Example3.1.9.
[relation] actual positive hull of SAME two original cocharacter rays in each printed sigma_i.
[status] construction [scope] maximal chart indices0,1,2 fixed by original homogeneous coordinate normalization. -/
def chartCone (j : Fin 3) : Cone 2 := coneOf (maximalRay j)

/-- [source] CLS2011 [locator] printed original maximal cones,Example3.1.9.
[relation] actual original integral finite two-generator presentation.
[status] proved [scope] no desired projective comparison assumed. -/
theorem chart_rational (j : Fin 3) : RationalPolyhedral (chartCone j) := ⟨2,maximalRay j,rfl⟩

/-- [source] CLS2011 [locator] EXACT original C[x,y],C[x^-1,x^-1*y],C[x*y^-1,y^-1],Example3.1.9.
[relation] original two CHARACTER generators in precisely the printed order for each chart.
[status] construction [scope] third chart homogeneous normalization must reverse these two displayed values; original x=x1/x0,y=x2/x0 fixed. -/
def chartGenerator : Fin 3 → Fin 2 → Lattice 2 :=
  ![![![1,0],![0,1]], ![![-1,0],![-1,1]], ![![1,-1],![0,-1]]]

/-- [source] CLS2011 [locator] actual original affine chart characters,Example3.1.9.
[relation] ALL six original characters belong to SAME original native chart dual semigroups.
[status] proved [scope] original entire positive hull tested, no semigroup-basis/coordinate-isomorphism certificate as a premise. -/
theorem chartGenerator_mem : ∀ (j : Fin 3) (k : Fin 2),
    chartGenerator j k ∈ dualSemigroup (chartCone j) := by
  intro j k
  change realize (chartGenerator j k) ∈ dualCone (chartCone j)
  apply (mem_dualCone (chartCone j) _).mpr
  intro x hx
  rcases (mem_coneOf_iff (maximalRay j) x).mp hx with ⟨c,hc,he⟩
  rw [← he]
  fin_cases j <;> fin_cases k <;>
    norm_num [chartGenerator, maximalRay, ray, realize, Fin.sum_univ_succ,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> linarith [hc 0,hc 1]

/-- [source] CLS2011 [locator] original six affine characters,Example3.1.9.
[relation] SAME printed lattice exponent in SAME actual chart semigroup.
[status] construction [scope] actual membership proved, not supplied by a model field. -/
def chartExponent (j : Fin 3) (k : Fin 2) : dualSemigroup (chartCone j) :=
  ⟨chartGenerator j k,chartGenerator_mem j k⟩

/-- [source] CLS2011 [locator] actual original affine chart coordinate algebra,Example3.1.9.
[relation] FIXED polynomial map sends EACH original displayed generator variable to SAME actual original monomial.
[status] construction [scope] bijection/generation are separate conclusions. -/
def chartPolynomialMap (j : Fin 3) :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] AddMonoidAlgebra ℂ (dualSemigroup (chartCone j)) :=
  MvPolynomial.aeval (fun k => chi (chartExponent j k))

/-- [source] CLS2011 [locator] six sides of the THREE printed gluing identifications,Example3.1.9.
[relation] original chart index for each localization, paired0/1,0/2,1/2.
[status] construction [scope] no pair omitted or relabeled. -/
def glueChart : Fin 6 → Fin 3 := ![0,1,0,2,1,2]

/-- [source] CLS2011 [locator] original gluing invertible characters x,x^-1,y,y^-1,x^-1*y,x*y^-1.
[relation] exact generator position inside SAME original printed chart generator table.
[status] construction [scope] inversion character preserved, not an arbitrary localization. -/
def glueGenerator : Fin 6 → Fin 2 := ![0,0,1,1,1,0]

/-- [source] CLS2011 [locator] actual original intersections inExample3.1.9.
[relation] original common rays e2,e1,-e1-e2 for paired chart intersections.
[status] construction [scope] every pair has SAME original common face. -/
def glueFace : Fin 6 → Fin 7 := ![1,1,2,2,3,3]

/-- [source] CLS2011 [locator] FULL original affine coordinate rings and principal gluing equations,Example3.1.9.
[relation] EVERY original semigroup element has its UNIQUE nonnegative two-generator expression, fixed polynomial maps are bijective, and ALL six actual localization maps have the specified original common faces.
[status] statement; unproved [scope] native faceAlgebraMap and actual IsLocalization.Away reused with original exponent, not abstract ring equinumerosity or a free algebra structure. -/
def affineStatement : Prop :=
  (∀ (j : Fin 3) (m : dualSemigroup (chartCone j)), ∃! a : Fin 2 → ℕ,
    (∑ k, a k • chartGenerator j k) = m.val) ∧
  (∀ j : Fin 3, Function.Bijective (chartPolynomialMap j)) ∧
  ∀ r : Fin 6,
    supportingFace (chartCone (glueChart r)) (chartExponent (glueChart r) (glueGenerator r)) =
      cone (glueFace r) ∧
    faceAlgebraLocalizationStatement ℂ (chartCone (glueChart r))
      (chartExponent (glueChart r) (glueGenerator r))

/-- [source] CLS2011 [locator] ORIGINAL normalized homogeneous chart points,Example3.1.9.
[relation] native original semigroup-point character values.
[status] definition reuse [scope] no arbitrary chart replacement. -/
abbrev ChartPoints (j : Fin 3) := AffineMonomialLimits.Points (chartCone j)

/-- [source] CLS2011 [locator] original displayed affine coordinate values,Example3.1.9.
[relation] actual SAME original point evaluates SAME two printed character generators.
[status] construction [scope] original generator order fixed. -/
def chartValues (j : Fin 3) (p : ChartPoints j) : Fin 2 → ℂ :=
  fun k => p (Multiplicative.ofAdd (chartExponent j k))

/-- [source] CLS2011 [locator] x=x1/x0,y=x2/x0 and ORIGINAL normalized U_i,Example3.1.9.
[relation] EXACT(1,x,y),(x^-1,1,x^-1*y),(y^-1,x*y^-1,1).
[status] construction [scope] third row deliberately places printed generator1 before generator0 to retain original x0,x1,x2; no torus/coordinate permutation. -/
def chartVector (j : Fin 3) (p : ChartPoints j) : Fin 3 → ℂ :=
  ![![1,chartValues j p 0,chartValues j p 1],
    ![chartValues j p 0,1,chartValues j p 1],
    ![chartValues j p 1,chartValues j p 0,1]] j

/-- [source] CLS2011 [locator] actual nonzero original chart vectors,Example3.1.9.
[relation] original normalized coordinate j is exactlyONE.
[status] proved [scope] native projective quotient constructor is never given zero. -/
theorem chartVector_ne_zero (j : Fin 3) (p : ChartPoints j) : chartVector j p ≠ 0 := by
  have hj : chartVector j p j = 1 := by fin_cases j <;> rfl
  intro h
  have he := congrFun h j
  rw [hj] at he
  exact one_ne_zero he

/-- [source] CLS2011 [locator] actual original affine-to-projective point map,Example3.1.9.
[relation] native projective class of SAME original normalized character-value vector.
[status] construction [scope] fixed before source-fan/P2 scheme isomorphism result. -/
def chartPoint (j : Fin 3) (p : ChartPoints j) : Points :=
  Projectivization.mk ℂ (chartVector j p) (chartVector_ne_zero j p)

/-- [source] CLS2011 [locator] SAME original seven cones as members of original finite fan,3.1.9/3.2.1.
[relation] literal original cone membership in a fan with EXACT original cone collection.
[status] construction [scope] matching fan presentation is a main OUTPUT; no desired geometric comparison is part of this membership proof. -/
def coneIndex (fan : FiniteRationalFan 2) (hc : (fan.cones : Set (Cone 2)) = Set.range cone)
    (i : Fin 7) : ConeIndex fan :=
  ⟨cone i,(Set.ext_iff.mp hc (cone i)).mpr ⟨i,rfl⟩⟩

/-- [source] CLS2011 [locator] ORIGINAL sigma0,sigma1,sigma2 in the finite fan,Example3.1.9.
[relation] native index with EXACT original chart cone, avoiding arbitrary chart reindexing.
[status] construction [scope] chart membership derived from SAME original seven-cone collection. -/
def maximalIndex (fan : FiniteRationalFan 2) (hc : (fan.cones : Set (Cone 2)) = Set.range cone)
    (j : Fin 3) : ConeIndex fan :=
  ⟨chartCone j,(Set.ext_iff.mp hc (chartCone j)).mpr ⟨![4,5,6] j, by fin_cases j <;> rfl⟩⟩

/-- [source] CLS2011 [locator] ACTUAL algebraic original O_i inside native P2,3.2.1.
[relation] original entire-annihilator group-algebra orbit inclusion in ORIGINAL fan scheme, followed by SAME actual projective comparison.
[status] construction conditional on actual source model/isomorphism [scope] all these source/model/exact-isomorphism witnesses are conclusions of modelStatement. -/
def orbitMorphism (fan : FiniteRationalFan 2) (hc : (fan.cones : Set (Cone 2)) = Set.range cone)
    (h : HasColimit (chartDiagram ℂ fan)) (e : gluedFanScheme ℂ fan h ≅ space) (i : Fin 7) :
    ConeOrbitTensorIdentification.characterScheme (cone i) ⟶ space :=
  OrbitConeCorrespondence.orbitMorphism fan h (coneIndex fan hc i) ≫ e.hom

/-- [source] CLS2011 [locator] SAME complex points under original P2/fan comparison,3.1.9/3.2.1.
[relation] actual original canonical Proj point followed by SAME scheme isomorphism inverse is over original fan's C-base.
[status] statement; unproved [scope] base compatibility is an OUTPUT in modelStatement, not a freely chosen point map. -/
def FanOverBase (h0 : IsIso (ProjectiveGeometry.projectiveProjection ℂ 0))
    (fan : FiniteRationalFan 2) (h : HasColimit (chartDiagram ℂ fan))
    (e : gluedFanScheme ℂ fan h ≅ space) : Prop :=
  ∀ p : Points, (ProjectivePointSchemes.point h0 p ≫ e.inv) ≫ gluedStructureMap ℂ fan h = 𝟙 _

/-- [source] CLS2011 [locator] original homogeneous P2 points as SAME native fan C-points,3.1.9/3.2.1.
[relation] actual fixed canonical Proj point and SAME original scheme comparison inverse.
[status] construction conditional on actual base compatibility [scope] that exact base witness/bijection/BOTH topology comparisons are main OUTPUTS. -/
def toFanPoint (h0 : IsIso (ProjectiveGeometry.projectiveProjection ℂ 0))
    (fan : FiniteRationalFan 2) (h : HasColimit (chartDiagram ℂ fan))
    (e : gluedFanScheme ℂ fan h ≅ space) (hb : FanOverBase h0 fan h e) (p : Points) :
    ComplexFanPoints.Points fan h := ⟨ProjectivePointSchemes.point h0 p ≫ e.inv,hb p⟩

/-- [source] CLS2011 [locator] ACTUAL original algebraic P2 action and homogeneous-coordinate action,3.2.1.
[relation] SAME original native diagonal Proj maps preserve C, agree with ALL original homogeneous points, and come from one actual joint regular scheme action.
[status] statement; unproved [scope] regular action/base/point comparisons are OUTPUTS; no arbitrary action extension or point-only group structure substituted. -/
def actionStatement (h0 : IsIso (ProjectiveGeometry.projectiveProjection ℂ 0)) : Prop :=
  (∀ t : Torus ℂ 2, translation t ≫ base = base) ∧
  (∀ (t : Torus ℂ 2) (p : Points),
    ProjectivePointSchemes.point h0 (act t p) = ProjectivePointSchemes.point h0 p ≫ translation t) ∧
  ∃ A : TorusSchemeActions.Data (n := 2) base,
    ∀ t : Torus ℂ 2, TorusSchemeActions.translation base A t = translation t

/-- [source] CLS2011 [locator] FULL original P2 fan/Proj comparison3.1.9 and distinguished-point/orbit identification3.2.1/Exercise3.2.1(c).
[relation] EVERY native presentation of SAME original seven-cone fan/colimit/geometry has a C/original-torus/original-affine-coordinate-preserving projective scheme isomorphism; actual original orbit schemes and dimensions fixed.
[status] statement; unproved [scope] nonempty native source existence and ALL desired geometry/isomorphisms/comparisons are OUTPUTS, never source-model fields. Dimension is of ACTUAL schemes and full-prime images, not T1 closed-point subsets. -/
def modelStatement (h0 : IsIso (ProjectiveGeometry.projectiveProjection ℂ 0)) : Prop :=
  (∃ (fan : FiniteRationalFan 2) (_hc : (fan.cones : Set (Cone 2)) = Set.range cone)
    (h : HasColimit (chartDiagram ℂ fan)), ToricAmbientVarieties.Geometry fan h) ∧
  ∀ (fan : FiniteRationalFan 2) (hc : (fan.cones : Set (Cone 2)) = Set.range cone)
    (h : HasColimit (chartDiagram ℂ fan)) (_G : ToricAmbientVarieties.Geometry fan h),
    ∃ e : gluedFanScheme ℂ fan h ≅ space,
      e.hom ≫ base = gluedStructureMap ℂ fan h ∧
      (∃ hb : FanOverBase h0 fan h e,
        Function.Bijective (toFanPoint h0 fan h e hb) ∧
        @Topology.IsOpenEmbedding _ _ (inferInstance : TopologicalSpace Points)
          (ComplexFanPoints.classicalTopology fan h) (toFanPoint h0 fan h e hb) ∧
        @Topology.IsOpenEmbedding _ _ (zariskiTopology h0)
          (ComplexFanPoints.zariskiTopology fan h) (toFanPoint h0 fan h e hb)) ∧
      (∀ t : Torus ℂ 2, FanTorusAction.translation fan h t ≫ e.hom = e.hom ≫ translation t) ∧
      (∀ (j : Fin 3) (p : ChartPoints j),
        OneParameterLimits.pointMorphism (chartCone j)
          (fan.rational (maximalIndex fan hc j).val (maximalIndex fan hc j).property) p ≫
          chartInclusion ℂ fan h (maximalIndex fan hc j) ≫ e.hom =
            ProjectivePointSchemes.point h0 (chartPoint j p)) ∧
      (∀ j : Fin 3, Set.range (chartInclusion ℂ fan h (maximalIndex fan hc j) ≫ e.hom) =
        (Proj.basicOpen (ProjectiveGeometry.projectiveGrading ℂ 2) (MvPolynomial.X j)).carrier) ∧
      ∀ i : Fin 7,
        (GlobalFanOrbits.distinguished fan h (coneIndex fan hc i)).val ≫ e.hom =
          ProjectivePointSchemes.point h0 (gamma i) ∧
        IsImmersion (orbitMorphism fan hc h e i) ∧
        supportPoint h0 '' orbit (gamma i) =
          Set.range (orbitMorphism fan hc h e i) ∩ Set.range (supportPoint h0) ∧
        topologicalKrullDim (ConeOrbitTensorIdentification.characterScheme (cone i)) =
          ((2 - coneDimension i : ℕ) : WithBot ℕ∞) ∧
        topologicalKrullDim (Set.range (orbitMorphism fan hc h e i)) =
          ((2 - coneDimension i : ℕ) : WithBot ℕ∞) ∧
        ∀ t : Torus ℂ 2,
          ConeOrbitTensorIdentification.characterPoint (cone i)
            (Additive.ofMul (ConeOrbitTensorIdentification.ambientRestriction (cone i) t)) ≫
            orbitMorphism fan hc h e i = ProjectivePointSchemes.point h0 (act t (gamma i))

/-- [source] CLS2011 [locator] FULL original P2 reconstruction,Example3.1.9; seven actual orbits/limits/distinguished points,Example3.2.1/Exercise3.2.1.
[relation] SAME original polynomial Proj, native homogeneous quotient/topology, printed affine characters/localizations and original fixed T_N action.
[status] statement; unproved [scope] all desired canonical P0/base/point bijection/regular action/source model/orbit-scheme comparisons are conclusions; no arbitrary P2 model, free GL change or desired classification field. -/
def originalInputStatement : Prop := ProjectivePlaneOrbits.originalInputStatement ∧
  ProjectivePointSchemes.comparisonStatement 2 ∧ simplexFanStatement ∧ affineStatement ∧
  ∀ h0 : IsIso (ProjectiveGeometry.projectiveProjection ℂ 0), actionStatement h0 ∧ modelStatement h0

end Toric.FullBook.ProjectivePlaneSchemes
