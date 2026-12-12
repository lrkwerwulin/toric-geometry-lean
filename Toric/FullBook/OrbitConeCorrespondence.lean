module

public import Toric.FullBook.GlobalFanOrbits
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Limits

/-! # FULL3.2.6: actual orbit schemes, dimensions and BOTH original closures -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ConeMorphismStatements

namespace Toric.FullBook.OrbitConeCorrespondence

open ComplexFanPoints GlobalFanOrbits

variable {n : ℕ} (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram ℂ fan))
  (H : FanTorusAction.overBaseStatement fan h)

/-- [source] CLS2011 [locator] ALGEBRAIC torus O(sigma) in3.2.6(a),(b).
[relation] actual Spec of C[ENTIRE original annihilator lattice], via original3.2.5 exponent isomorphism.
[status] definition reuse [scope] dimension is of this actual algebraic scheme, not a T1 subset of closed complex points. -/
abbrev orbitTorus (σ : ConeIndex fan) := ConeOrbitTensorIdentification.characterScheme σ.val

/-- [source] CLS2011 [locator] ORIGINAL locally closed orbit inclusion in3.2.6.
[relation] fixed original group-algebra torus map into U_sigma followed by SAME original native chart inclusion.
[status] construction [scope] fixed before immersion/image/dimension claims, no arbitrary variety isomorphism. -/
def orbitMorphism (σ : ConeIndex fan) : orbitTorus fan σ ⟶ gluedFanScheme ℂ fan h :=
  ConeOrbitTensorIdentification.torusInclusion σ.val (fan.rational σ.val σ.property) ≫
    chartInclusion ℂ fan h σ

/-- [source] CLS2011 [locator] algebraic locally closed orbit in3.2.6(a),(b).
[relation] range of the actual original orbit SCHEME morphism, including nonclosed primes.
[status] construction [scope] distinct from the independently constructed original complex action orbit. -/
def schemeImage (σ : ConeIndex fan) : Set (gluedFanScheme ℂ fan h) := Set.range (orbitMorphism fan h σ)

/-- [source] CLS2011 [locator] ACTUAL algebraic torus identification in3.2.6(a).
[relation] native immersion, SAME complex-point evaluation, original base/scalars and exact original orbit-image comparison.
[status] statement; unproved [scope] no set-only dimension or unrelated scheme model replaces the original action orbit. -/
def orbitSchemeStatement : Prop := ∀ σ : ConeIndex fan,
  IsImmersion (orbitMorphism fan h σ) ∧
  orbitMorphism fan h σ ≫ gluedStructureMap ℂ fan h =
    Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (AddMonoidAlgebra ℂ (ConeQuotientPairing.CharacterLattice σ.val)))) ∧
  (∀ χ : QuotientTensorTorus.Characters σ.val,
    (characterParameter fan h σ χ).val =
      ConeOrbitTensorIdentification.characterPoint σ.val χ ≫ orbitMorphism fan h σ) ∧
  supportPoint fan h '' coneOrbitSet fan h H σ =
    schemeImage fan h σ ∩ Set.range (supportPoint fan h)

/-- [source] CLS2011 [locator] FULL3.2.6(b).
[relation] dimension of the SAME original algebraic orbit torus and its actual locally closed native image is n-dim(sigma).
[status] statement; unproved [scope] original cone dimension and ambient rank used, including zero and full-dimensional cones; bound prevents truncated-subtraction ambiguity. -/
def dimensionStatement : Prop := ∀ σ : ConeIndex fan,
  ConeFaceStatements.coneDimension σ.val ≤ n ∧
  topologicalKrullDim (orbitTorus fan σ) =
    ((n - ConeFaceStatements.coneDimension σ.val : ℕ) : WithBot ℕ∞) ∧
  topologicalKrullDim (schemeImage fan h σ) =
    ((n - ConeFaceStatements.coneDimension σ.val : ℕ) : WithBot ℕ∞)

/-- [source] CLS2011 [locator] CLASSICAL closure of ACTUAL O(tau) in3.2.6(d).
[relation] native closure for the constructed ORIGINAL complex affine-chart topology.
[status] construction [scope] same actual overC point set as zariskiClosure, no free closure predicate. -/
def classicalClosure (τ : ConeIndex fan) : Set (Points fan h) :=
  @closure _ (classicalTopology fan h) (coneOrbitSet fan h H τ)

/-- [source] CLS2011 [locator] ZARISKI closure of ACTUAL O(tau) in3.2.6(d).
[relation] native closure for the topology induced from original scheme points.
[status] construction [scope] not silently identified with classical closure. -/
def zariskiClosure (τ : ConeIndex fan) : Set (Points fan h) :=
  @closure _ (zariskiTopology fan h) (coneOrbitSet fan h H τ)

/-- [source] CLS2011 [locator] FULL first assertion of3.2.6(d), in BOTH topologies.
[relation] ORIGINAL face order iff the SAME original orbit is contained in the SAME actual closure.
[status] statement; unproved [scope] quantifies every ordered pair of original cones. -/
def closureOrderStatement : Prop := ∀ τ σ : ConeIndex fan,
  (Toric.CLS.Chapter01.Cones.IsFace τ.val σ.val ↔
    coneOrbitSet fan h H σ ⊆ classicalClosure fan h H τ) ∧
  (Toric.CLS.Chapter01.Cones.IsFace τ.val σ.val ↔
    coneOrbitSet fan h H σ ⊆ zariskiClosure fan h H τ)

/-- [source] CLS2011 [locator] FULL union and BOTH closure assertions of3.2.6(d).
[relation] literal union of original action orbits indexed by all cones containing tau as a face.
[status] statement; unproved [scope] classical/Zariski equality is an OUTPUT, not an assumed topology bridge. -/
def closureUnionStatement : Prop := ∀ τ : ConeIndex fan,
  classicalClosure fan h H τ =
    {p | ∃ σ : ConeIndex fan, Toric.CLS.Chapter01.Cones.IsFace τ.val σ.val ∧
      p ∈ coneOrbitSet fan h H σ} ∧
  zariskiClosure fan h H τ =
    {p | ∃ σ : ConeIndex fan, Toric.CLS.Chapter01.Cones.IsFace τ.val σ.val ∧
      p ∈ coneOrbitSet fan h H σ} ∧
  classicalClosure fan h H τ = zariskiClosure fan h H τ

/-- [source] CLS2011 [locator] original V(tau),3.2.6(d),3.2.7 and required generic-prime bridge.
[relation] SAME complex closure and SAME locally closed scheme image recover the independently defined ORIGINAL reduced orbit support.
[status] statement; unproved [scope] complex points, generic monomial-kernel primes, all chart pullbacks and actual scheme orbit are separately constructed. -/
def schemeClosureStatement : Prop := ∀ τ : ConeIndex fan,
  zariskiClosure fan h H τ =
    (supportPoint fan h) ⁻¹' (GlobalOrbitClosures.support fan h τ : Set (gluedFanScheme ℂ fan h)) ∧
  closure (schemeImage fan h τ) =
    (GlobalOrbitClosures.support fan h τ : Set (gluedFanScheme ℂ fan h)) ∧
  closure (supportPoint fan h '' coneOrbitSet fan h H τ) =
    (GlobalOrbitClosures.support fan h τ : Set (gluedFanScheme ℂ fan h)) ∧
  GlobalOrbitClosures.genericChartCompatibilityStatement fan h τ ∧
  GlobalOrbitClosures.complexOrbitClosureStatement fan h τ ∧
  GlobalOrbitClosures.chartPullbackStatement fan h τ

/-- [source] CLS2011 [locator] Exercise3.2.6(b), original closure invariance used in3.2.6(d).
[relation] ACTUAL original translations preserve BOTH independently defined orbit closures.
[status] statement; unproved [scope] equality of actual point-set images, for ALL original torus points. -/
def closureInvariantStatement : Prop := ∀ (τ : ConeIndex fan) (t : Torus ℂ n),
  translate fan h H t '' classicalClosure fan h H τ = classicalClosure fan h H τ ∧
  translate fan h H t '' zariskiClosure fan h H τ = zariskiClosure fan h H τ

/-- [source] CLS2011 [locator] equation3.2.7 and actual affine orbit-closure intersections.
[relation] actual original nonannihilating-monomial ideal on containing charts; unit ideal on disjoint charts.
[status] construction [scope] retains corrected actual exponent complement from the existing source review; no reverse-index proof rendering used as a definition. -/
def chartClosureIdeal (τ σ : ConeIndex fan) : Ideal (AddMonoidAlgebra ℂ (dualSemigroup σ.val)) :=
  letI := Classical.propDecidable
  if Toric.CLS.Chapter01.Cones.IsFace τ.val σ.val then
    OrbitConeStatements.orbitMonomialIdeal ℂ σ.val τ.val else ⊤

/-- [source] CLS2011 [locator] ORIGINAL variety of ideal I in equation3.2.7/Exercise3.2.6(c).
[relation] simultaneous zeros of EVERY actual ideal element under SAME original C-algebra evaluation.
[status] construction [scope] not an uninterpreted vanishing predicate or arbitrary scheme replacement. -/
def idealZeroLocus (τ σ : ConeIndex fan) : Set (AffinePoints fan σ) :=
  {p | ∀ f ∈ chartClosureIdeal fan τ σ, pointEquiv p f = 0}

/-- [source] CLS2011 [locator] Exercise3.2.6(c) and original affine-closure calculation in3.2.6(d).
[relation] EVERY actual affine chart preimage of BOTH original closures equals the actual specified ideal zero locus.
[status] statement; unproved [scope] containing and disjoint chart cases explicit; no false unconditional monomial ideal for noncontaining cones. -/
def chartClosureStatement : Prop := ∀ τ σ : ConeIndex fan,
  (chartPoint fan h σ) ⁻¹' classicalClosure fan h H τ = idealZeroLocus fan τ σ ∧
  (chartPoint fan h σ) ⁻¹' zariskiClosure fan h H τ = idealZeroLocus fan τ σ

/-- [source] CLS2011 [locator] Exercise3.2.6(a), original nonzero-support face in proof3.2.6(a).
[relation] EVERY original semigroup point has EXACT support equal to all lattice exponents on an actual face of the original dual cone.
[status] statement; unproved [scope] the face and its equality are conclusions, not input support certificates. -/
def supportFaceStatement : Prop := ∀ (σ : ConeIndex fan) (p : AffinePoints fan σ),
  ∃ Γ : Cone n, Toric.CLS.Chapter01.Cones.IsFace Γ (dualCone σ.val) ∧
    ∀ u : dualSemigroup σ.val,
      p (Multiplicative.ofAdd u) ≠ 0 ↔ realize (u : Lattice n) ∈ Γ

/-- [source] CLS2011 [locator] FULL3.2.6(a)-(d) and explicitly listed required proof/exercise statements.
[relation] actual original action/cone map, actual algebraic orbit dimensions and BOTH original topological closures.
[status] statement; unproved [scope] all desired comparisons are outputs, uniformly in every original colimit and native geometry; nonempty existence prevents vacuity. -/
def originalInputStatement : Prop :=
  (∃ (h : HasColimit (chartDiagram ℂ fan)), ToricAmbientVarieties.Geometry fan h ∧
    FanTorusAction.overBaseStatement fan h) ∧
  supportFaceStatement fan ∧
  ∀ (h : HasColimit (chartDiagram ℂ fan)) (_G : ToricAmbientVarieties.Geometry fan h)
    (H : FanTorusAction.overBaseStatement fan h),
    ComplexFanPoints.chartComparisonStatement fan h ∧
    ComplexFanPoints.finiteCoordinateComparisonStatement fan ∧
    GlobalFanOrbits.classificationStatement fan h H ∧ GlobalFanOrbits.chartUnionStatement fan h H ∧
    orbitSchemeStatement fan h H ∧ dimensionStatement fan h ∧
    closureOrderStatement fan h H ∧ closureUnionStatement fan h H ∧
    schemeClosureStatement fan h H ∧ closureInvariantStatement fan h H ∧ chartClosureStatement fan h H ∧
    ∀ σ : ConeIndex fan, ConeOrbitTensorIdentification.originalInputStatement σ.val

/-- [source] CLS2011 [locator] literal empty-collection convention ofDefinition3.1.2, boundary case of3.2.6.
[relation] ACTUAL empty affine scheme Spec of the zero ring.
[status] construction [scope] empty-fan extension only; not asserted to be a nonempty integral toric variety. -/
abbrev emptyScheme : Scheme := Spec (CommRingCat.of PUnit)

/-- [source] CLS2011 [locator] empty chart collection boundary case of3.2.6.
[relation] SAME Spec0 is the categorical colimit of the empty scheme diagram.
[status] proved construction reuse [scope] native initial scheme, not an arbitrary replacement of an empty fan. -/
def emptyInitial : IsInitial emptyScheme := AlgebraicGeometry.specPUnitIsInitial

/-- [source] CLS2011 [locator] complex base of the empty fan scheme,3.2.6 boundary case.
[relation] actual scalar homomorphism C -> zero ring.
[status] construction [scope] unique scalar map, every value fixed by subsingleton codomain. -/
def emptyScalar : ℂ →+* PUnit where
  toFun _ := PUnit.unit
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- [source] CLS2011 [locator] empty fan scheme over the original complex base.
[relation] actual contravariant Spec of the unique complex scalar map.
[status] construction [scope] no arbitrary coefficient field endomorphism. -/
def emptyBase : emptyScheme ⟶ Spec (CommRingCat.of ℂ) := Spec.map (CommRingCat.ofHom emptyScalar)

/-- [source] CLS2011 [locator] complex points of empty X_Sigma in3.2.6 boundary case.
[relation] actual overC morphisms SpecC -> Spec0.
[status] definition [scope] this set is proved empty below. -/
abbrev EmptyPoints := {p : Spec (CommRingCat.of ℂ) ⟶ emptyScheme // p ≫ emptyBase = 𝟙 _}

/-- [source] CLS2011 [locator] empty-fan boundary case of3.2.6.
[relation] zero ring has NO prime ideals, so the actual Spec0 has no points.
[status] proved [scope] no empty point set is postulated. -/
theorem no_empty_scheme_point (p : emptyScheme) : False :=
  p.isPrime.ne_top (Subsingleton.elim _ _)

/-- [source] CLS2011 [locator] empty-fan boundary case of3.2.6(a).
[relation] an actual SpecC morphism would send the actual prime of C to a nonexistent prime of zero.
[status] proved [scope] actual scheme morphisms, not a separately declared empty type. -/
theorem no_empty_complex_point (p : EmptyPoints) : False :=
  no_empty_scheme_point (p.val ComplexFanPoints.basePoint)

/-- [source] CLS2011 [locator] actual empty-fan torus orbit in3.2.6(a).
[relation] range of the UNIQUE identity action on the ACTUAL empty scheme complex points.
[status] construction [scope] all scheme translations of the empty initial scheme are its identity; there are no source points. -/
def emptyOrbit (n : ℕ) (p : EmptyPoints) : Set EmptyPoints :=
  Set.range (fun _t : Torus ℂ n => p)

/-- [source] CLS2011 [locator] ALL actual empty-fan orbits,3.2.6(a).
[relation] every orbit would have to originate at an actual overC Spec0 point.
[status] definition [scope] not assumed empty; emptiness follows from no_empty_complex_point. -/
abbrev EmptyOrbits (n : ℕ) := {O : Set EmptyPoints // ∃ p : EmptyPoints, O = emptyOrbit n p}

/-- [source] CLS2011 [locator] specified cone-to-orbit map for the literal empty collection,3.2.6(a).
[relation] the unique actual map from the empty cone subtype to actual empty-fan orbits.
[status] construction [scope] native finite collection and actual scheme points used. -/
def emptyConeToOrbit (n : ℕ) : ↥(∅ : Finset (Cone n)) → EmptyOrbits n :=
  fun σ => False.elim ((Finset.notMem_empty σ.val) σ.property)

/-- [source] CLS2011 [locator] empty-fan boundary case of3.2.6(a)-(d).
[relation] actual specified map is bijective; every cone-indexed dimension/union/closure clause has empty index set.
[status] proved [scope] no nonexistent nonempty toric-variety geometry is asserted for the empty collection. -/
theorem empty_bijective (n : ℕ) : Function.Bijective (emptyConeToOrbit n) := by
  constructor
  · intro σ
    exact False.elim ((Finset.notMem_empty σ.val) σ.property)
  · intro O
    rcases O.property with ⟨p, _⟩
    exact False.elim (no_empty_complex_point p)

/-- [source] CLS2011 [locator] literalDefinition3.1.2 finite collections and FULL3.2.6(a)-(d).
[relation] EVERY literal nonempty fan has its native zero-cone-containing presentation and ALL such presentations satisfy the original full targets; empty collection has its actual Spec0 orbit correspondence.
[status] statement; unproved [scope] structural nonempty-fan bridge and all main nonempty conclusions are outputs, not a silent restriction to an arbitrary native fan family. Empty correspondence is independently proved. -/
def allCollectionsStatement (n : ℕ) : Prop := ∀ S : Finset (Cone n),
  FanGeometry.IsFanCollection (S : Set (Cone n)) →
    (S.Nonempty → (∃ fan : FiniteRationalFan n, fan.cones = S) ∧
      ∀ fan : FiniteRationalFan n, fan.cones = S → originalInputStatement fan) ∧
    (S = ∅ → Function.Bijective (emptyConeToOrbit n))

end Toric.FullBook.OrbitConeCorrespondence
