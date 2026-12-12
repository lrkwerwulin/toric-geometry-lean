module

public import Toric.FullBook.GlobalOrbitClosures
public import Toric.FullBook.ConeOrbitTensorIdentification
public import Mathlib.Topology.Order
public import Mathlib.Analysis.Complex.Basic

/-! # The ORIGINAL complex points and both topologies of the fan scheme -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ConeMorphismStatements

namespace Toric.FullBook.ComplexFanPoints

variable {n : ℕ} (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram ℂ fan))

/-- [source] CLS2011 [locator] ORIGINAL complex points of X_Sigma in Theorem3.2.6.
[relation] actual morphisms SpecC -> X_Sigma OVER the fixed original complex base.
[status] definition [scope] excludes arbitrary field endomorphisms; not all scheme primes or an arbitrary replacement point set. -/
abbrev Points := {p : Spec (CommRingCat.of ℂ) ⟶ gluedFanScheme ℂ fan h //
  p ≫ gluedStructureMap ℂ fan h = 𝟙 _}

/-- [source] CLS2011 [locator] complex semigroup points of the ORIGINAL U_sigma, section3.2.
[relation] native original semigroup homomorphisms into the complex multiplicative monoid.
[status] definition reuse [scope] all original lattice exponents retained. -/
abbrev AffinePoints (σ : ConeIndex fan) := SemigroupPoint ℂ (dualSemigroup σ.val)

/-- [source] CLS2011 [locator] evaluation point of U_sigma used in3.2.6.
[relation] actual Spec of the canonical C-algebra evaluation of the SAME semigroup point.
[status] construction [scope] neither a chosen scheme point nor only its prime ideal. -/
def affineMorphism (σ : ConeIndex fan) (p : AffinePoints fan σ) :
    Spec (CommRingCat.of ℂ) ⟶ (chartDiagram ℂ fan).obj σ :=
  Spec.map (CommRingCat.ofHom (pointEquiv p).toRingHom)

/-- [source] CLS2011 [locator] original chart/base compatibility preceding3.2.6.
[relation] actual colimit inclusion commutes with the prescribed original affine complex structure.
[status] proved [scope] follows from the SAME original colimit cocone. -/
theorem chart_over (σ : ConeIndex fan) :
    chartInclusion ℂ fan h σ ≫ gluedStructureMap ℂ fan h =
      (fan.rational σ.val σ.property).dualAffineSemigroup.structureMap ℂ := by
  let := h
  simp [chartInclusion, gluedStructureMap, baseCocone]

/-- [source] CLS2011 [locator] original evaluation C-points in3.2.6.
[relation] SAME evaluation and SAME original chart map are over SpecC.
[status] proved [scope] all complex constants are fixed by the actual algebra homomorphism. -/
theorem affine_over (σ : ConeIndex fan) (p : AffinePoints fan σ) :
    (affineMorphism fan σ p ≫ chartInclusion ℂ fan h σ) ≫
      gluedStructureMap ℂ fan h = 𝟙 _ := by
  rw [Category.assoc, chart_over]
  change Spec.map (CommRingCat.ofHom (pointEquiv p).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ (dualSemigroup σ.val)))) = _
  rw [← Spec.map_comp]
  have hc : (pointEquiv p).toRingHom.comp
      (algebraMap ℂ (AddMonoidAlgebra ℂ (dualSemigroup σ.val))) = RingHom.id ℂ := by
    ext z
    exact (pointEquiv p).commutes z
  change Spec.map (CommRingCat.ofHom ((pointEquiv p).toRingHom.comp
    (algebraMap ℂ (AddMonoidAlgebra ℂ (dualSemigroup σ.val))))) = _
  rw [hc]
  simp

/-- [source] CLS2011 [locator] ORIGINAL complex affine chart inclusion in3.2.6(c).
[relation] the specified evaluation morphism followed by the specified native colimit inclusion.
[status] construction [scope] actual complex base compatibility proved, not assumed as a result field. -/
def chartPoint (σ : ConeIndex fan) (p : AffinePoints fan σ) : Points fan h :=
  ⟨affineMorphism fan σ p ≫ chartInclusion ℂ fan h σ, affine_over fan h σ p⟩

/-- [source] CLS2011 [locator] passage from complex points to original scheme points in3.2.6.
[relation] the unique prime of the original complex coefficient field.
[status] construction [scope] no arbitrary chosen point of SpecC. -/
def basePoint : Spec (CommRingCat.of ℂ) := ⟨⊥, inferInstance⟩

/-- [source] CLS2011 [locator] underlying original point of X_Sigma in3.2.6.
[relation] evaluation of the SAME overC morphism at the unique prime of C.
[status] construction [scope] injectivity is separately targeted, never built into Points. -/
def supportPoint (p : Points fan h) : gluedFanScheme ℂ fan h := p.val basePoint

/-- [source] CLS2011 [locator] affine classical topology used in3.2.6(d).
[relation] ALL original monomial values give the ordinary complex product-coordinate topology.
[status] construction [scope] finite-generator embedding comparisons are explicit separate targets. -/
@[instance_reducible] def affineClassicalTopology (σ : ConeIndex fan) : TopologicalSpace (AffinePoints fan σ) :=
  TopologicalSpace.induced (fun p : AffinePoints fan σ =>
    fun u : dualSemigroup σ.val => p (Multiplicative.ofAdd u)) inferInstance

/-- [source] CLS2011 [locator] affine Zariski topology used in3.2.6(d).
[relation] actual original evaluation-prime map induces the topology from U_sigma.
[status] construction [scope] not the ordinary complex product topology. -/
@[instance_reducible] def affineZariskiTopology (σ : ConeIndex fan) : TopologicalSpace (AffinePoints fan σ) :=
  TopologicalSpace.induced
    (OrbitConeStatements.schemePointOfSemigroupPoint ℂ (fan.rational σ.val σ.property)) inferInstance

/-- [source] CLS2011 [locator] CLASSICAL topology of original X_Sigma in3.2.6(d).
[relation] final topology from ALL original complex affine charts with ordinary complex monomial coordinates.
[status] construction [scope] Mathlib orders topologies by reverse inclusion; iSup is the final topology making every chart map continuous. -/
@[instance_reducible] def classicalTopology : TopologicalSpace (Points fan h) :=
  ⨆ σ : ConeIndex fan, TopologicalSpace.coinduced (chartPoint fan h σ)
    (affineClassicalTopology fan σ)

/-- [source] CLS2011 [locator] ZARISKI topology of original X_Sigma in3.2.6(d).
[relation] topology induced by actual underlying original scheme point.
[status] construction [scope] both closures are defined on the SAME actual overC point set. -/
@[instance_reducible] def zariskiTopology : TopologicalSpace (Points fan h) :=
  TopologicalSpace.induced (supportPoint fan h) inferInstance

/-- [source] CLS2011 [locator] original U_sigma subset X_Sigma in3.2.6(c).
[relation] range of the actual original complex chart inclusion.
[status] construction [scope] equality with the native scheme-chart locus is targeted separately. -/
def chartImage (σ : ConeIndex fan) : Set (Points fan h) := Set.range (chartPoint fan h σ)

/-- [source] CLS2011 [locator] classical chart continuity used in3.2.6(d).
[relation] every SAME original chart map is continuous for the constructed final topology.
[status] proved [scope] no desired orbit classification or closure identity assumed. -/
theorem chart_classical_continuous (σ : ConeIndex fan) :
    @Continuous _ _ (affineClassicalTopology fan σ) (classicalTopology fan h)
      (chartPoint fan h σ) := by
  apply continuous_iff_coinduced_le.mpr
  exact le_iSup (fun τ : ConeIndex fan => TopologicalSpace.coinduced
    (chartPoint fan h τ) (affineClassicalTopology fan τ)) σ

/-- [source] CLS2011 [locator] actual affine/complex/scheme chart bridges required in3.2.6.
[relation] actual C-point coverage, injective underlying-point map and BOTH original topological chart embeddings.
[status] statement; unproved [scope] every bridge is an OUTPUT, not a source-data field or arbitrary topology identification. -/
def chartComparisonStatement : Prop :=
  Function.Surjective (fun p : (σ : ConeIndex fan) × AffinePoints fan σ => chartPoint fan h p.1 p.2) ∧
  Function.Injective (supportPoint fan h) ∧
  ∀ σ : ConeIndex fan,
    chartImage fan h σ = (supportPoint fan h) ⁻¹' Set.range (chartInclusion ℂ fan h σ) ∧
    @Topology.IsOpenEmbedding _ _ (affineClassicalTopology fan σ) (classicalTopology fan h)
      (chartPoint fan h σ) ∧
    @Topology.IsOpenEmbedding _ _ (affineZariskiTopology fan σ) (zariskiTopology fan h)
      (chartPoint fan h σ)

/-- [source] CLS2011 [locator] ordinary finite-dimensional affine complex topology in3.2.6(d).
[relation] ALL finite original semigroup generating lists recover exactly the constructed monomial-coordinate topology.
[status] statement; unproved [scope] existence of a generating list AND every finite-coordinate embedding are conclusions. -/
def finiteCoordinateComparisonStatement : Prop := ∀ σ : ConeIndex fan,
  (∃ (r : ℕ) (u : Fin r → dualSemigroup σ.val), AddSubmonoid.closure (Set.range u) = ⊤) ∧
  ∀ (r : ℕ) (u : Fin r → dualSemigroup σ.val), AddSubmonoid.closure (Set.range u) = ⊤ →
    @Topology.IsEmbedding _ _ (affineClassicalTopology fan σ) inferInstance
      (fun p : AffinePoints fan σ => fun i : Fin r => p (Multiplicative.ofAdd (u i)))

/-- [source] CLS2011 [locator] ORIGINAL X_Sigma/C-point/topology setup of3.2.6.
[relation] actual colimit and geometry together with all original point and topology comparisons.
[status] statement; unproved [scope] all existence and desired chart comparisons concluded; no completeness/projectivity assumption. -/
def originalInputStatement : Prop := ∃ h : HasColimit (chartDiagram ℂ fan),
  ToricAmbientVarieties.Geometry fan h ∧ chartComparisonStatement fan h ∧
    finiteCoordinateComparisonStatement fan

end Toric.FullBook.ComplexFanPoints
