module
public import Toric.PrzyjalkowskiRelativeMonodromyStatements
public import Toric.PrzyjalkowskiMonodromyStatements
public import Mathlib.LinearAlgebra.Dual.Defs

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

/-!
# Actual relative cochains and monodromy Hodge numbers

The cohomology groups here are the homology of the linear dual of the actual
relative singular chain complex.  The Kronecker comparison is specified by
evaluation on actual cycles and cocycles, and its existence and uniqueness
are stated as a universal-coefficient target over a field.  Hence transporting
dual monodromy through that comparison does not allow an arbitrary isomorphism.
The resulting H and N are plugged directly into the explicit weight-filtration
construction in PrzyjalkowskiMonodromyStatements.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace Toric.PrzyjalkowskiRelativeCohomologyStatements

open PrzyjalkowskiRelativeMonodromyStatements PrzyjalkowskiMonodromyStatements
variable (R : Type) [CommRing R]

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, dual cohomology sequence; Module.Dual and LinearMap.dualMap
[relation] The actual dual cochain complex Hom_R(C_*,R) of a chain complex.
[status] definition
[scope] The coboundary is precomposition with the chain differential.
-/
def dualCochainComplex (C : ChainComplex (ModuleCat.{0} R) ℕ) :
    CochainComplex (ModuleCat.{0} R) ℕ where
  X i := ModuleCat.of R (Module.Dual R (C.X i))
  d i j := ModuleCat.ofHom (C.d j i).hom.dualMap
  shape i j hij := by
    rw [C.shape j i hij]
    apply ModuleCat.hom_ext
    ext f x
    simp
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    change (C.d k j).hom.dualMap.comp (C.d j i).hom.dualMap = 0
    rw [LinearMap.dualMap_comp_dualMap]
    have hz := congrArg ModuleCat.Hom.hom (C.d_comp_d k j i)
    rw [ModuleCat.hom_comp, ModuleCat.hom_zero] at hz
    rw [hz]
    ext f x
    simp

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, relative cohomology
[relation] Actual relative singular cochains, dual to the actual quotient chain complex.
[status] definition
[scope] C^i(X,A;R) consists of R-linear functionals on relative singular i-chains.
-/
def relativeCochains (P : TopologicalPair) : CochainComplex (ModuleCat.{0} R) ℕ :=
  dualCochainComplex R (relativeChains R P)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1; HomologicalComplex.homology
[relation] Actual relative singular cohomology H^i of the dual cochain complex.
[status] definition
[scope] This is a quotient of actual cocycles by actual coboundaries.
-/
def relativeCohomology (P : TopologicalPair) (i : ℕ) : ModuleCat.{0} R :=
  (relativeCochains R P).homology i

/--
[source] Mathlib401d
[locator] LinearMap.dualMap; HomologicalComplex.Hom
[relation] The actual contravariant dual of a chain map.
[status] definition
[scope] The cochain-map identity is inherited from the chain-map identity.
-/
def dualCochainMap {C D : ChainComplex (ModuleCat.{0} R) ℕ} (φ : C ⟶ D) :
    dualCochainComplex R D ⟶ dualCochainComplex R C where
  f i := ModuleCat.ofHom (φ.f i).hom.dualMap
  comm' i j _ := by
    apply ModuleCat.hom_ext
    change (C.d j i).hom.dualMap.comp (φ.f i).hom.dualMap =
      (φ.f j).hom.dualMap.comp (D.d j i).hom.dualMap
    rw [LinearMap.dualMap_comp_dualMap, LinearMap.dualMap_comp_dualMap]
    have hc := congrArg ModuleCat.Hom.hom (φ.comm j i)
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at hc
    exact congrArg LinearMap.dualMap hc.symm

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Corollary 6.25, contravariant relative cohomology maps
[relation] Actual cohomology pullback induced by a continuous map of pairs.
[status] definition
[scope] The morphism is constructed first on relative chains and then on dual cochains.
-/
def relativeCohomologyMap {P Q : TopologicalPair} (φ : PairMap P Q) (i : ℕ) :
    relativeCohomology R Q i ⟶ relativeCohomology R P i :=
  HomologicalComplex.homologyMap (dualCochainMap R (relativeChainsMap R φ)) i

/--
[source] Mathlib401d
[locator] Module.Dual, evaluation of a relative cochain
[relation] The identity identification of an actual cochain with its linear functional.
[status] definition
[scope] Exposes the concrete evaluation map of the dual cochain construction.
-/
def relativeCochainEvaluation (P : TopologicalPair) (i : ℕ) :
    (relativeCochains R P).X i →ₗ[R] Module.Dual R ((relativeChains R P).X i) :=
  LinearMap.id

/--
[source] Przyjalkowski2018v2; Hatcher2002; Mathlib401d
[locator] Section VI.2.1, duality between relative homology and cohomology; Hatcher Section 3.1, Theorem 3.2 and pages 198--199
[relation] Evaluation on actual cocycles and cycles characterizes the Kronecker isomorphism.
[status] definition
[scope] This equation rules out an arbitrary unexplained cohomology-dual identification.
-/
def IsKroneckerComparison (P : TopologicalPair) (i : ℕ)
    (e : relativeCohomology R P i ≅ ModuleCat.of R (Module.Dual R (relativeHomology R P i))) :
    Prop :=
  ∀ (z : (relativeCochains R P).cycles i) (c : (relativeChains R P).cycles i),
    e.hom ((relativeCochains R P).homologyπ i z)
      ((relativeChains R P).homologyπ i c) =
      relativeCochainEvaluation R P i ((relativeCochains R P).iCycles i z)
        ((relativeChains R P).iCycles i c)

variable (K : Type) [Field K]

/--
[source] Przyjalkowski2018v2; Hatcher2002; Mathlib401d
[locator] Section VI.2.1, cohomology obtained by duality; field-coefficient universal coefficients; Hatcher Section 3.1, Theorem 3.2 and pages 198--199
[relation] Existence and uniqueness of the evaluation-compatible Kronecker isomorphism.
[status] statement
[scope] Field coefficients are required; the unrestricted integral version is not asserted.
-/
def kroneckerComparisonStatement (P : TopologicalPair) (i : ℕ) : Prop :=
  ∃! e : relativeCohomology K P i ≅ ModuleCat.of K (Module.Dual K (relativeHomology K P i)),
    IsKroneckerComparison K P i e

/--
[source] Przyjalkowski2018v2; Hatcher2002; Mathlib401d
[locator] Section VI.2.1, duality of homology and cohomology; Hatcher Section 3.1, Theorem 3.2 and pages 198--199
[relation] The unique comparison characterized by its explicit cycle-cocycle evaluation.
[status] definition
[scope] The named universal-coefficient statement is an explicit proof argument.
-/
def kroneckerComparison (P : TopologicalPair) (i : ℕ)
    (h : kroneckerComparisonStatement K P i) :
    relativeCohomology K P i ≅ ModuleCat.of K (Module.Dual K (relativeHomology K P i)) :=
  Classical.choose h

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definition 6.24, monodromy action on relative cohomology by duality
[relation] The actual transpose of homological monodromy transported by the canonical comparison.
[status] definition
[scope] Both the underlying cohomology and the homological monodromy are constructed objects.
-/
def relativeCohomologyMonodromy (A : TopCat.{0}) (T : A ≃ₜ A)
    (h : mappingTorusFiberEmbeddingStatement A T)
    (hs : canonicalSweepingWellDefinedStatement (R := K) A T h)
    (E : PairExtension (mappingTorusPair A T h)) (i : ℕ)
    (hu : kroneckerComparisonStatement K (extendedPair _ E) i) :
    Module.End K (relativeCohomology K (extendedPair _ E) i) :=
  ((kroneckerComparison K _ i hu).hom ≫
    ModuleCat.ofHom (extendedRelativeMonodromy A T h hs E i).hom.dualMap ≫
    (kroneckerComparison K _ i hu).inv).hom

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definitions 6.23 and 6.24, rational-coefficient specialization
[relation] Packages topological spaces and the explicit well-definedness proofs for sweeping.
[status] definition
[scope] There are no independent homology groups, logarithms, or linear monodromy operators.
-/
structure RationalSweepingModel where
  fiber : TopCat.{0}
  fiberTransport : fiber ≃ₜ fiber
  fiberEmbedding : mappingTorusFiberEmbeddingStatement fiber fiberTransport
  sweepingWellDefined : canonicalSweepingWellDefinedStatement (R := ℚ)
    fiber fiberTransport fiberEmbedding
  extension : PairExtension (mappingTorusPair fiber fiberTransport fiberEmbedding)
  kronecker : ∀ i, kroneckerComparisonStatement ℚ (extendedPair _ extension) i

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.1.2, H^k(Y,Y_b)
[relation] The actual pair underlying a rational sweeping model.
[status] definition
[scope] It is determined by the model's ambient extension and unchanged fibre.
-/
def modelPair (S : RationalSweepingModel) : TopologicalPair :=
  extendedPair _ S.extension

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definition 6.24 and Section VI.1.2
[relation] Actual rational cohomological monodromy of the packaged topological model.
[status] definition
[scope] It is the transpose of the canonical swept relative homology operator.
-/
def modelCohomologyMonodromy (S : RationalSweepingModel) (i : ℕ) :
    Module.End ℚ (relativeCohomology ℚ (modelPair S) i) :=
  relativeCohomologyMonodromy ℚ S.fiber S.fiberTransport S.fiberEmbedding
    S.sweepingWellDefined S.extension i (S.kronecker i)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.1.2, graded relative cohomology
[relation] The actual relative cohomology in nonnegative degrees, extended by zero below zero.
[status] definition
[scope] The zero module is concretely the functions from Fin 0 to the rational numbers.
-/
def gradedRelativeCohomology (S : RationalSweepingModel) : ℤ → ModuleCat.{0} ℚ
  | .ofNat i => relativeCohomology ℚ (modelPair S) i
  | .negSucc _ => ModuleCat.of ℚ (Fin 0 → ℚ)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.1.2, monodromy on graded relative cohomology
[relation] Actual cohomological monodromy extended by identity on the zero negative degrees.
[status] definition
[scope] The integral grading is required by the shifts n+a in Definition 6.9.
-/
def gradedRelativeMonodromy (S : RationalSweepingModel) :
    (i : ℤ) → Module.End ℚ (gradedRelativeCohomology S i)
  | .ofNat i => modelCohomologyMonodromy S i
  | .negSucc _ => LinearMap.id

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.1.2, unipotence before taking N = log T
[relation] A positive finite cutoff witnessing unipotence of the actual graded operator.
[status] definition
[scope] Only a numerical cutoff and proofs are additional data; T itself was already constructed.
-/
structure RelativeMonodromyUnipotence (S : RationalSweepingModel) where
  cutoff : ℕ
  positive : 0 < cutoff
  vanishes : ∀ i, (gradedRelativeMonodromy S i - 1) ^ cutoff = 0

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.1.2, N = log T; finiteMonodromyLog
[relation] Actual finite logarithm of the actual cohomological monodromy.
[status] definition
[scope] The supplied unipotence witness makes the finite sum a true logarithm.
-/
def relativeMonodromyLog (S : RationalSweepingModel) (U : RelativeMonodromyUnipotence S)
    (i : ℤ) : Module.End ℚ (gradedRelativeCohomology S i) :=
  finiteMonodromyLog (gradedRelativeMonodromy S i) U.cutoff

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.1.2, independence of the truncation in log T
[relation] The actual logarithm does not depend on which valid positive cutoff is supplied.
[status] statement
[scope] Both cutoffs include unipotence proofs for the constructed graded monodromy.
-/
def relativeMonodromyLogIndependentStatement (S : RationalSweepingModel)
    (U V : RelativeMonodromyUnipotence S) (i : ℤ) : Prop :=
  relativeMonodromyLog S U i = relativeMonodromyLog S V i

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definition 6.8, properties (i) and (ii)
[relation] The paper's exact nilpotency condition on the actual relative H^(n+a).
[status] definition
[scope] Degree a is explicit; this does not silently impose nonvanishing on zero cohomology groups.
-/
def RelativeFanoTypeInDegree (S : RationalSweepingModel) (U : RelativeMonodromyUnipotence S)
    (n : ℕ) (a : ℤ) : Prop :=
  HasFanoNilpotency (relativeMonodromyLog S U ((n : ℤ) + a)) n a

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definitions 6.8 and 6.9, finite-dimensional relative cohomology
[relation] The precise finite-dimensionality premise for the actual relative cohomology groups.
[status] definition
[scope] Establishing this from a finite-type algebraic model is a separate comparison theorem.
-/
def HasFiniteRelativeCohomology (S : RationalSweepingModel) : Prop :=
  ∀ i, FiniteDimensional ℚ (relativeCohomology ℚ (modelPair S) i)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definition 6.9, formula for h^(p,n-q)
[relation] The explicit kernel-image weight construction evaluated on actual relative H and log T.
[status] definition
[scope] The arguments are the paper's p,q; the output is h^(p,n-q), with finite-dimensionality explicit.
-/
def hodgeNumberFromRelativeMonodromy (S : RationalSweepingModel)
    (U : RelativeMonodromyUnipotence S) (_hf : HasFiniteRelativeCohomology S)
    (n : ℕ) (p q : ℤ) : ℕ :=
  hodgeNumberFromMonodromy (fun i => (gradedRelativeCohomology S i : Type))
    (relativeMonodromyLog S U) n p q

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definition 6.9, h^(p,q) with its usual two displayed indices
[relation] Reindexes the paper's h^(p,n-q) formula to return h^(p,q).
[status] definition
[scope] Actual relative cohomology and its constructed monodromy remain the input objects.
-/
def relativeLandauGinzburgHodgeNumber (S : RationalSweepingModel)
    (U : RelativeMonodromyUnipotence S) (hf : HasFiniteRelativeCohomology S)
    (n : ℕ) (p q : ℤ) : ℕ :=
  hodgeNumberFromRelativeMonodromy S U hf n p ((n : ℤ) - q)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definition 6.9, canonical monodromy-weight filtration
[relation] Well-definedness target: the explicit weight formula has the required monodromy property.
[status] statement
[scope] Finite-dimensionality and the exact degreewise Fano nilpotency condition are explicit.
-/
def relativeMonodromyWeightStatement (S : RationalSweepingModel)
    (U : RelativeMonodromyUnipotence S) (_hf : HasFiniteRelativeCohomology S)
    (n : ℕ) (a : ℤ) (_ha : RelativeFanoTypeInDegree S U n a) : Prop :=
  let N := relativeMonodromyLog S U ((n : ℤ) + a)
  IsMonodromyWeightFiltration N ((n : ℤ) - a.natAbs)
    (kernelImageWeightPiece N (n - a.natAbs + 1) ((n : ℤ) - a.natAbs))

end Toric.PrzyjalkowskiRelativeCohomologyStatements
