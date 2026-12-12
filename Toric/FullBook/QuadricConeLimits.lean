module

public import Toric.FullBook.QuadricConeData
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! # The ORIGINAL V(xy-zw): all one-parameter limits, ten actual orbits and self-duality -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory AlgebraicGeometry Filter
open Toric.FanoMirrorStatements Toric.ConeMorphismStatements
open scoped Topology

namespace Toric.FullBook.QuadricConeLimits

open QuadricConeData

/-- [source] CLS2011 [locator] ORIGINAL V(xy-zw),Example3.2.3.
[relation] literal binomial in the ORIGINAL ordered x,y,z,w polynomial coordinates.
[status] construction [scope] signs and coordinate labels fixed. -/
def relation : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 * MvPolynomial.X 3

/-- [source] CLS2011 [locator] ORIGINAL equation ideal ofV(xy-zw),Example3.2.3.
[relation] actual principal binomial ideal, not an arbitrary isomorphic quadric.
[status] construction [scope] scheme/point comparisons use this SAME ideal. -/
def ideal : Ideal (MvPolynomial (Fin 4) ℂ) := Ideal.span {relation}

/-- [source] CLS2011 [locator] coordinate ring of ORIGINAL V(xy-zw),Example3.2.3.
[relation] actual original polynomial quotient by the specified binomial ideal.
[status] construction [scope] complex scalars and all original coordinate classes retained. -/
abbrev CoordinateRing := MvPolynomial (Fin 4) ℂ ⧸ ideal

/-- [source] CLS2011 [locator] ORIGINAL affine quadric scheme,Example3.2.3.
[relation] ACTUAL Spec of the original binomial coordinate ring.
[status] construction [scope] no arbitrary replacement scheme or set-only model. -/
abbrev space : Scheme := Spec (CommRingCat.of CoordinateRing)

/-- [source] CLS2011 [locator] original complex structure ofV(xy-zw),Example3.2.3.
[relation] actual Spec of the original complex scalar map.
[status] construction [scope] same base in all native regular-action assertions. -/
def base : space ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ CoordinateRing))

/-- [source] CLS2011 [locator] ORIGINAL complex zero locus inExample3.2.3.
[relation] literal x*y=z*w subspace of ordinary C^4.
[status] definition [scope] ordinary inherited complex topology, actual equation; not a desired orbit/limit predicate. -/
abbrev Points := {p : Fin 4 → ℂ // p 0 * p 1 = p 2 * p 3}

/-- [source] CLS2011 [locator] actual coordinate evaluation of original V(xy-zw),Example3.2.3.
[relation] SAME original polynomial evaluation descends to SAME actual quotient C-algebra.
[status] construction [scope] descent follows from the literal quadric equation, not supplied as a point certificate beyond membership. -/
def evaluation (p : Points) : CoordinateRing →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ ideal (MvPolynomial.aeval p.val) (by
    have hk : ideal ≤ RingHom.ker (MvPolynomial.aeval p.val).toRingHom := by
      change Ideal.span {relation} ≤ _
      apply Ideal.span_le.mpr
      intro f hf
      have he : f = relation := Set.mem_singleton_iff.mp hf
      subst f
      change MvPolynomial.aeval p.val relation = 0
      simp [relation, p.property]
    intro f hf
    exact hk hf)

/-- [source] CLS2011 [locator] EVERY original x,y,z,w coordinate inExample3.2.3.
[relation] actual quotient evaluation keeps SAME original complex coordinate value.
[status] proved [scope] actual map, not merely an abstract quotient-ring isomorphism. -/
@[simp] theorem evaluation_coordinate (p : Points) (j : Fin 4) :
    evaluation p (Ideal.Quotient.mk ideal (MvPolynomial.X j)) = p.val j := by
  change MvPolynomial.aeval p.val (MvPolynomial.X j) = _
  simp

/-- [source] CLS2011 [locator] actual complex point of original quadric,Example3.2.3.
[relation] native Spec of SAME original coordinate C-algebra evaluation.
[status] construction [scope] actual scalar-preserving scheme morphism, not a chosen prime. -/
def pointMorphism (p : Points) : Spec (CommRingCat.of ℂ) ⟶ space :=
  Spec.map (CommRingCat.ofHom (evaluation p).toRingHom)

/-- [source] CLS2011 [locator] original scheme point underlying complex quadric point,Example3.2.3.
[relation] ACTUAL prime kernel of the SAME original C-algebra evaluation.
[status] construction [scope] Zariski topology and scheme-image comparisons use this fixed map. -/
def schemePoint (p : Points) : space :=
  ⟨RingHom.ker (evaluation p).toRingHom, RingHom.ker_isPrime (evaluation p).toRingHom⟩

/-- [source] CLS2011 [locator] original Zariski closure in the3.2.3 orbit-cone example.
[relation] topology induced from SAME original binomial scheme on SAME quadric C-points.
[status] construction [scope] not silently equated to ordinary complex topology. -/
@[instance_reducible] def zariskiTopology : TopologicalSpace Points :=
  TopologicalSpace.induced schemePoint inferInstance

/-- [source] CLS2011 [locator] original torus embedding equation3.2.2.
[relation] SAME original characters at x,y,z,w; their literal exponent relation proves membership in SAME quadric.
[status] construction [scope] not an arbitrary torus parametrization or desired affine isomorphism. -/
def torusPoint (t : Torus ℂ 3) : Points :=
  ⟨fun j => (character (generator j) t : ℂ), by
    have he : character (generator 0) t * character (generator 1) t =
        character (generator 2) t * character (generator 3) t := by
      rw [← character_add, ← character_add, generator_relation]
    exact congrArg (fun z : ℂˣ => (z : ℂ)) he⟩

/-- [source] CLS2011 [locator] EXACT original coordinates(t1,t2,t3,t1*t2/t3),equation3.2.2.
[relation] canonical original character map has precisely the printed four complex coordinates.
[status] proved [scope] every original torus point, no reordering or free GL transformation. -/
theorem torusPoint_values (t : Torus ℂ 3) : (torusPoint t).val =
    ![(t 0 : ℂ), (t 1 : ℂ), (t 2 : ℂ), ((t 0*t 1*(t 2)⁻¹ : ℂˣ) : ℂ)] := by
  ext j
  fin_cases j <;> simp [torusPoint, generator, character, Fin.prod_univ_succ, mul_assoc]

/-- [source] CLS2011 [locator] original affine toric monomial coordinates,Example3.2.3.
[relation] actual original native semigroup point maps to original x,y,z,w coordinates.
[status] construction [scope] SAME native exponent relation proves the literal equation. -/
def coordinates (p : AffineMonomialLimits.Points primal) : Points :=
  ⟨fun j => AffineMonomialLimits.values primal p (exponent j), by
    change p (Multiplicative.ofAdd (exponent 0)) * p (Multiplicative.ofAdd (exponent 1)) =
      p (Multiplicative.ofAdd (exponent 2)) * p (Multiplicative.ofAdd (exponent 3))
    calc
      _ = p (Multiplicative.ofAdd (exponent 0 + exponent 1)) := (p.map_mul _ _).symm
      _ = p (Multiplicative.ofAdd (exponent 2 + exponent 3)) :=
        congrArg (fun m => p (Multiplicative.ofAdd m)) exponent_relation
      _ = _ := p.map_mul _ _⟩

/-- [source] CLS2011 [locator] SAME original one-parameter subgroup inV, equation3.2.3.
[relation] original torus embedding of SAME original lambda^u; actual punctured-filter convention inherited.
[status] construction [scope] auxiliary argument zero does not determine the actual limit. -/
def path (u : Lattice 3) (z : ℂ) : Points :=
  torusPoint (AffineMonomialLimits.extend (oneParameter u) z)

/-- [source] CLS2011 [locator] SAME original affine and quadric one-parameter path,Example3.2.3.
[relation] original native semigroup path maps to EXACT same original quadric path.
[status] proved [scope] every u and argument, not an arbitrary point bijection. -/
theorem path_coordinates (u : Lattice 3) (z : ℂ) :
    coordinates (OneParameterLimits.parameter primal u z) = path u z := by
  apply Subtype.ext
  rfl

/-- [source] CLS2011 [locator] EVERY original exponent in equation3.2.3.
[relation] original quadric coordinate at every nonzero argument is z to SAME original character/cocharacter pairing.
[status] proved [scope] all original u/characters/arguments. -/
theorem path_value (u : Lattice 3) (z : ℂ) (hz : z ≠ 0) (j : Fin 4) :
    (path u z).val j = z ^ pairing (generator j) u :=
  OneParameterLimits.parameter_value primal u z hz (exponent j)

/-- [source] CLS2011 [locator] EXACT printed four powers inExample3.2.3 equation3.2.3.
[relation] SAME original path has coordinates(z^a,z^b,z^c,z^(a+b-c)) for EVERY original u=(a,b,c) and nonzero argument.
[status] proved [scope] all original powers/signs/labels fixed explicitly. -/
theorem path_values (u : Lattice 3) (z : ℂ) (hz : z ≠ 0) : (path u z).val =
    ![z ^ u 0, z ^ u 1, z ^ u 2, z ^ (u 0+u 1-u 2)] := by
  ext j
  rw [path_value u z hz j]
  fin_cases j <;> simp [pairing, generator, Fin.sum_univ_succ, sub_eq_add_neg, add_assoc]

/-- [source] CLS2011 [locator] EXACT original nonnegative inequalities inExample3.2.3.
[relation] original a,b,c>=0 and a+b>=c for u=(a,b,c).
[status] definition [scope] real-cone equivalence is a separate conclusion. -/
def Condition (u : Lattice 3) : Prop :=
  0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 ∧ u 2 ≤ u 0+u 1

/-- [source] CLS2011 [locator] EXACT original strict inequalities inExample3.2.3.
[relation] original a,b,c>0 and a+b>c, keeping the original basis.
[status] definition [scope] relative-interior equivalence separately targeted. -/
def StrictCondition (u : Lattice 3) : Prop :=
  0 < u 0 ∧ 0 < u 1 ∧ 0 < u 2 ∧ u 2 < u 0+u 1

/-- [source] CLS2011 [locator] full-cone original limit point gamma_sigma,Example3.2.3.
[relation] actual original origin of SAME quadric.
[status] construction [scope] literal four-zero point, not an arbitrary distinguished point. -/
def origin : Points := ⟨0, by simp⟩

/-- [source] CLS2011 [locator] ALL original limits inExercise3.2.3(b).
[relation] exact original ten zero/one points derived from the original ten-face enumeration.
[status] construction [scope] actual original binomial equation checked for every point. -/
def gamma (i : Fin 10) : Points := ⟨fun j => (gammaValues i j : ℂ), by
  fin_cases i <;> norm_num [gammaValues]⟩

/-- [source] CLS2011 [locator] original torus action onV inExercise3.2.3(b).
[relation] ACTUAL diagonal scaling by SAME original four lattice characters.
[status] construction [scope] no replacement action parameter or desired orbit equivalence. -/
def act (t : Torus ℂ 3) (p : Points) : Points :=
  ⟨fun j => (torusPoint t).val j * p.val j, by
    calc
      ((torusPoint t).val 0*p.val 0)*((torusPoint t).val 1*p.val 1) =
        ((torusPoint t).val 0*(torusPoint t).val 1)*(p.val 0*p.val 1) := by ring
      _ = ((torusPoint t).val 2*(torusPoint t).val 3)*(p.val 2*p.val 3) := by
        rw [(torusPoint t).property, p.property]
      _ = _ := by ring⟩

/-- [source] CLS2011 [locator] actual action identity,Exercise3.2.3(b).
[relation] same original diagonal action fixes every actual quadric point at the original torus identity.
[status] proved [scope] no orbit classification assumed. -/
theorem act_one (p : Points) : act 1 p = p := by
  apply Subtype.ext
  funext j
  simp [act, torusPoint]

/-- [source] CLS2011 [locator] actual action law,Exercise3.2.3(b).
[relation] multiplication of SAME original torus parameters agrees with SAME original point action.
[status] proved [scope] all actual quadric points and all original torus points. -/
theorem act_mul (t s : Torus ℂ 3) (p : Points) : act (t*s) p = act t (act s p) := by
  apply Subtype.ext
  funext j
  simp [act, torusPoint, map_mul, mul_assoc]

/-- [source] CLS2011 [locator] original T_N ACTION inExercise3.2.3(b).
[relation] native group-action structure with SAME actual original diagonal map and its proved laws.
[status] construction [scope] no alternative action or orbit partition supplied. -/
@[instance_reducible] def pointAction : MulAction (Torus ℂ 3) Points where
  smul := act
  one_smul := act_one
  mul_smul := act_mul

/-- [source] CLS2011 [locator] ALL actual orbits inExercise3.2.3(b).
[relation] literal range of SAME original diagonal torus action on the specified actual quadric point.
[status] construction [scope] orbit is not defined by the desired nonzero pattern. -/
def orbit (p : Points) : Set Points := Set.range (fun t : Torus ℂ 3 => act t p)

/-- [source] CLS2011 [locator] SAME classical orbit closures inExercise3.2.3(b)/Theorem3.2.6.
[relation] native closure in ordinary inherited complex C^4 topology.
[status] construction [scope] actual original equation subspace. -/
def classicalClosure (i : Fin 10) : Set Points := closure (orbit (gamma i))

/-- [source] CLS2011 [locator] SAME Zariski orbit closures inExercise3.2.3(b)/Theorem3.2.6.
[relation] native closure under original coordinate-scheme induced topology.
[status] construction [scope] classical equality is a conclusion. -/
def zariskiClosure (i : Fin 10) : Set Points :=
  @closure _ zariskiTopology (orbit (gamma i))

/-- [source] CLS2011 [locator] original polynomial-to-semigroup coordinate map inExample3.2.3.
[relation] SAME x,y,z,w map to SAME actual four original exponent monomials.
[status] construction [scope] kernel/isomorphism are conclusions, not map fields. -/
def coordinateMap : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] AddMonoidAlgebra ℂ (dualSemigroup primal) :=
  MvPolynomial.aeval (fun j => chi (exponent j))

/-- [source] CLS2011 [locator] original normal toric quadric identification,Example3.2.3.
[relation] conditional native Spec isomorphism of SAME original binomial quotient and SAME original affine cone algebra.
[status] construction conditional on actual algebra isomorphism [scope] every original coordinate formula and actual iso existence are main outputs. -/
def schemeComparison (e : CoordinateRing ≃ₐ[ℂ] AddMonoidAlgebra ℂ (dualSemigroup primal)) :
    space ≅ coneScheme ℂ primal_rational :=
  (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).symm

/-- [source] CLS2011 [locator] SAME original dense open torus ofV(xy-zw),Example3.2.3.
[relation] ACTUAL native original Laurent-torus inclusion followed by SAME fixed coordinate scheme comparison.
[status] construction conditional on actual algebra comparison [scope] dense/open and all original torus C-point formulas are outputs, not a free torus embedding. -/
def torusMorphism (e : CoordinateRing ≃ₐ[ℂ] AddMonoidAlgebra ℂ (dualSemigroup primal)) :
    Spec (CommRingCat.of (AddMonoidAlgebra ℂ (Lattice 3))) ⟶ space :=
  torusInclusion (k := ℂ) primal_rational.dualAffineSemigroup ≫ (schemeComparison e).inv

/-- [source] CLS2011 [locator] algebraic orbit torus for each ORIGINAL face,Exercise3.2.3(b).
[relation] actual original face-closure semigroup maps into ENTIRE original annihilator lattice.
[status] construction [scope] not a chosen rank-only group or set-only model. -/
def faceSemigroupToAnn (i : Fin 10) : OrbitConeStatements.orbitClosureSemigroup primal (face i) →+
    OrbitConeStatements.annihilatorLattice (face i) where
  toFun u := ⟨u.val, u.property.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- [source] CLS2011 [locator] ACTUAL locally closed orbit inclusion for the original quadric,Exercise3.2.3(b).
[relation] native original zero-extension/annihilator group algebra followed by SAME fixed source coordinate scheme comparison.
[status] construction conditional on actual source algebra comparison and original face containment [scope] both witnesses concluded by main statement; no arbitrary orbit embedding. -/
def faceOrbitMorphism (e : CoordinateRing ≃ₐ[ℂ] AddMonoidAlgebra ℂ (dualSemigroup primal))
    (i : Fin 10) (hi : face i ≤ primal) :
    ConeOrbitTensorIdentification.characterScheme (face i) ⟶ space :=
  Spec.map (CommRingCat.ofHom (((algebraMapOf (k := ℂ) (faceSemigroupToAnn i)).comp
    (OrbitConeStatements.orbitClosureProjection ℂ hi)).toRingHom)) ≫ (schemeComparison e).inv

/-- [source] CLS2011 [locator] FULL original coordinate-ring/normal toric variety comparison inExample3.2.3.
[relation] actual SAME-scalar quotient algebra isomorphism fixes EVERY original coordinate, ALL complex points and SAME original native affine point morphisms.
[status] statement; unproved [scope] all actual algebra/point/geometry witnesses are conclusions; no arbitrary quadric or abstract equinumerosity. -/
def presentationStatement : Prop :=
  ∃ e : CoordinateRing ≃ₐ[ℂ] AddMonoidAlgebra ℂ (dualSemigroup primal),
    (∀ j : Fin 4, e (Ideal.Quotient.mk ideal (MvPolynomial.X j)) = chi (exponent j)) ∧
    RingHom.ker coordinateMap.toRingHom = ideal ∧ Function.Surjective coordinateMap ∧
    Function.Bijective coordinates ∧
    (∀ p : AffineMonomialLimits.Points primal,
      pointMorphism (coordinates p) ≫ (schemeComparison e).hom =
        OneParameterLimits.pointMorphism primal primal_rational p) ∧
    IsOpenImmersion (torusMorphism e) ∧ DenseRange (torusMorphism e) ∧
    (∀ t : Torus ℂ 3,
      Spec.map (CommRingCat.ofHom (evaluateLaurent t).toRingHom) ≫ torusMorphism e =
        pointMorphism (torusPoint t)) ∧
    ∀ i : Fin 10, ∃ hi : face i ≤ primal,
      IsImmersion (faceOrbitMorphism e i hi) ∧
      coordinates (OrbitConeStatements.orbitDistinguishedPoint ℂ hi) = gamma i ∧
      (∀ χ : QuotientTensorTorus.Characters (face i),
        ConeOrbitTensorIdentification.characterPoint (face i) χ ≫ faceOrbitMorphism e i hi =
          pointMorphism (coordinates (OrbitConeStatements.orbitPointOfCharacter ℂ hi χ.toMul))) ∧
      schemePoint '' orbit (gamma i) = Set.range (faceOrbitMorphism e i hi) ∩ Set.range schemePoint ∧
      topologicalKrullDim (ConeOrbitTensorIdentification.characterScheme (face i)) =
        ((3 - faceDimension i : ℕ) : WithBot ℕ∞) ∧
      topologicalKrullDim (Set.range (faceOrbitMorphism e i hi)) =
        ((3 - faceDimension i : ℕ) : WithBot ℕ∞)

/-- [source] CLS2011 [locator] ORIGINAL V is normal of dimension3 and original torus parametrization inExample3.2.3.
[relation] actual binomial ring normality/finite type/dimension, exact original torus image and dense original torus C-points.
[status] statement; unproved [scope] native algebraic scheme dimension, not T1 C-point subset dimension; actual original torus parameter fixed. -/
def normalTorusStatement : Prop :=
  (∃ hD : IsDomain CoordinateRing, letI := hD
    IsIntegrallyClosed CoordinateRing ∧ Algebra.FiniteType ℂ CoordinateRing) ∧
  topologicalKrullDim space = (3 : WithBot ℕ∞) ∧
  Function.Injective torusPoint ∧
  Set.range torusPoint = {p : Points | ∀ j : Fin 4, p.val j ≠ 0} ∧ DenseRange torusPoint ∧
  ∃ A : TorusSchemeActions.Data (n := 3) base,
    ∀ (t : Torus ℂ 3) (p : Points),
      pointMorphism p ≫ TorusSchemeActions.translation base A t = pointMorphism (act t p)

/-- [source] CLS2011 [locator] FULLExample3.2.3 limit criterion/interior limit and ALL one-parameter limits inExercise3.2.3(b).
[relation] native actual complex convergence of SAME original curve, exact original nonnegative/strict conditions and ALL ten original distinguished points by original relative-interior faces.
[status] statement; unproved [scope] all original integral u, explicit nontrivial punctured filter, no arbitrary limit predicate or preselected successful stratum. -/
def limitStatement : Prop := ∀ u : Lattice 3,
  (Condition u ↔ realize u ∈ primal) ∧
  (StrictCondition u ↔ realize u ∈ Toric.CLS.Chapter01.Cones.relativeInterior primal) ∧
  ((∃ p : Points, Tendsto (path u) AffineMonomialLimits.atZero (𝓝 p)) ↔ Condition u) ∧
  (StrictCondition u → Tendsto (path u) AffineMonomialLimits.atZero (𝓝 origin)) ∧
  (Condition u → ∃! i : Fin 10,
    realize u ∈ Toric.CLS.Chapter01.Cones.relativeInterior (face i) ∧
      Tendsto (path u) AffineMonomialLimits.atZero (𝓝 (gamma i)))

/-- [source] CLS2011 [locator] ALL ten original limit points inExercise3.2.3(b).
[relation] EACH listed original face/zero-one point actually occurs for an integral cocharacter, and EVERY integral relative-interior cocharacter has exactly its original monomial limit values.
[status] statement; unproved [scope] stratum occurrence/nonnegativity/ALL coordinate formulas and actual convergence are OUTPUTS, not assumed labels or merely some successful cocharacters. -/
def stratumLimitStatement : Prop := ∀ i : Fin 10,
  (∃ u : Lattice 3, realize u ∈ Toric.CLS.Chapter01.Cones.relativeInterior (face i) ∧
    Condition u ∧ Tendsto (path u) AffineMonomialLimits.atZero (𝓝 (gamma i))) ∧
  ∀ u : Lattice 3, realize u ∈ Toric.CLS.Chapter01.Cones.relativeInterior (face i) →
    Condition u ∧ Tendsto (path u) AffineMonomialLimits.atZero (𝓝 (gamma i)) ∧
    ∀ j : Fin 4, 0 ≤ pairing (generator j) u ∧
      (gamma i).val j = if pairing (generator j) u = 0 then 1 else 0

/-- [source] CLS2011 [locator] FULL orbit-cone description requested inExercise3.2.3(b).
[relation] actual original ten action orbits have exact original coordinate supports, unique classification and BOTH closure orders/unions.
[status] statement; unproved [scope] orbits defined by action BEFORE support criterion; actual native orbit schemes/dimensions independently specified in presentationStatement. -/
def orbitStatement : Prop :=
  (∀ i : Fin 10, orbit (gamma i) =
    {p : Points | ∀ j : Fin 4, p.val j ≠ 0 ↔ (gamma i).val j ≠ 0}) ∧
  (∀ p : Points, ∃! i : Fin 10, p ∈ orbit (gamma i)) ∧
  (∀ i j : Fin 10,
    (Toric.CLS.Chapter01.Cones.IsFace (face i) (face j) ↔ orbit (gamma j) ⊆ classicalClosure i) ∧
    (Toric.CLS.Chapter01.Cones.IsFace (face i) (face j) ↔ orbit (gamma j) ⊆ zariskiClosure i)) ∧
  ∀ i : Fin 10,
    classicalClosure i = {p | ∃ j : Fin 10,
      Toric.CLS.Chapter01.Cones.IsFace (face i) (face j) ∧ p ∈ orbit (gamma j)} ∧
    zariskiClosure i = {p | ∃ j : Fin 10,
      Toric.CLS.Chapter01.Cones.IsFace (face i) (face j) ∧ p ∈ orbit (gamma j)}

/-- [source] CLS2011 [locator] Exercise3.2.3(c),(d), exact original matrix and inverse.
[relation] native toric SCHEME isomorphism has EXACT printed A as primal-to-dual map and EXACT inverse B in the reverse direction, preserving original tori.
[status] statement; unproved [scope] original reviewed-TeX wrong direction explicitly SOURCE-ONLY/EXCLUDED in imported data module; all original cone-compatibility/actual isomorphism witnesses concluded, not supplied. -/
def selfDualityStatement : Prop :=
  ∃ (hA : PreservesCone mapA primal dualGenerated) (hB : PreservesCone mapB dualGenerated primal)
    (e : coneScheme ℂ primal_rational ≅ coneScheme ℂ dual_rational),
    e.hom = coneSchemeMorphism ℂ mapA primal_rational dual_rational hA ∧
    e.inv = coneSchemeMorphism ℂ mapB dual_rational primal_rational hB ∧
    ExtendsTorusMorphism ℂ mapA primal_rational dual_rational e.hom ∧
    ExtendsTorusMorphism ℂ mapB dual_rational primal_rational e.inv

/-- [source] CLS2011 [locator] FULLExample3.2.3 andExercise3.2.3(a),(b),(c),(d) with explicit raw-direction exclusion.
[relation] SAME original quadric/torus/cocharacters/cones/ten faces/actual schemes and original printed/inverse matrix maps.
[status] statement; unproved [scope] all desired algebraic/geometric/analytic/classification/duality identifications are outputs. No false raw matrix direction accepted or generic arbitrary replacement model. -/
def originalInputStatement : Prop := QuadricConeData.originalInputStatement ∧
  OneParameterLimits.originalInputStatement primal ∧ presentationStatement ∧ normalTorusStatement ∧
    limitStatement ∧ stratumLimitStatement ∧ orbitStatement ∧ selfDualityStatement

end Toric.FullBook.QuadricConeLimits
