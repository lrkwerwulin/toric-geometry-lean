module
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Topology.Category.TopCat.EpiMono
public import Mathlib.Topology.Constructions

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

/-!
# Relative singular homology and sweeping monodromy

The relative groups below are the homology of the actual cokernel of the
singular-chain map of a topological embedding.  Their connecting maps are
mathlib's maps from the short exact sequence of these chain complexes.
Sweeping is constructed from the chain homotopy of an actual continuous
homotopy, not supplied as an arbitrary linear map.  The mapping torus and its
canonical homotopy use an actual topological quotient.

This is the topological layer of Przyjalkowski, Section VI.2.1.  Identification
with the analytic spaces of an algebraic Landau--Ginzburg model still requires
the analytification and Ehresmann comparison specified separately.  No
algebraic scheme is silently assigned its Zariski topology for this purpose.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace Toric.PrzyjalkowskiRelativeMonodromyStatements

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, pairs (M,V_b) and (V,V_b); Topology.IsEmbedding
[relation] An actual topological pair with its specified inclusion.
[status] definition
[scope] The topology is part of the input; no use of Zariski topology is implicit.
-/
structure TopologicalPair where
  ambient : TopCat.{0}
  subspace : TopCat.{0}
  inclusion : subspace ⟶ ambient
  isEmbedding : Topology.IsEmbedding inclusion

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, map of pairs inducing gamma_i
[relation] Actual continuous maps making the inclusion square commute.
[status] definition
[scope] No induced homology map is supplied as independent data.
-/
structure PairMap (P Q : TopologicalPair) where
  ambientMap : P.ambient ⟶ Q.ambient
  subspaceMap : P.subspace ⟶ Q.subspace
  commutes : P.inclusion ≫ ambientMap = subspaceMap ≫ Q.inclusion

/--
[source] Mathlib401d
[locator] TopCat.mono_iff_injective
[relation] Embeddings give categorical monomorphisms by their actual injectivity.
[status] definition
[scope] Used to obtain the short exact sequence of relative chain complexes.
-/
instance pairInclusionMono (P : TopologicalPair) : Mono P.inclusion :=
  (TopCat.mono_iff_injective _).mpr P.isEmbedding.injective

variable (R : Type) [CommRing R]

/--
[source] Mathlib401d
[locator] AlgebraicTopology.singularChainComplexFunctor
[relation] The actual singular chain functor with coefficients in R.
[status] definition
[scope] Integral coefficients recover the default convention of the article.
-/
def singularChainsFunctor : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} R) ℕ :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj
    (ModuleCat.of R R)

/--
[source] Mathlib401d
[locator] AlgebraicTopology.singularChainComplexFunctor
[relation] The actual singular chain complex of the specified topological space.
[status] definition
[scope] Chain degree is a natural number and the differential lowers degree.
-/
def singularChains (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} R) ℕ :=
  (singularChainsFunctor R).obj X

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, relative homology; CategoryTheory.Limits.cokernel
[relation] The quotient chain complex C_*(ambient;R)/C_*(subspace;R).
[status] definition
[scope] This is an actual categorical cokernel of the inclusion chain map.
-/
def relativeChains (P : TopologicalPair) : ChainComplex (ModuleCat.{0} R) ℕ :=
  cokernel ((singularChainsFunctor R).map P.inclusion)

/--
[source] Mathlib401d
[locator] CategoryTheory.Limits.cokernel.π
[relation] Actual quotient chain map from absolute to relative chains.
[status] definition
[scope] All homology projections below are induced by this chain map.
-/
def relativeProjection (P : TopologicalPair) :
    singularChains R P.ambient ⟶ relativeChains R P :=
  cokernel.π ((singularChainsFunctor R).map P.inclusion)

/--
[source] Mathlib401d
[locator] CategoryTheory.ShortComplex.cokernelSequence
[relation] The actual short complex of subspace, ambient and relative chains.
[status] definition
[scope] Its zero composite is the cokernel universal property.
-/
def relativeChainSequence (P : TopologicalPair) :
    ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ) :=
  ShortComplex.cokernelSequence ((singularChainsFunctor R).map P.inclusion)

/--
[source] Mathlib401d
[locator] singularChainComplexFunctor.PreservesMonomorphisms; cokernelSequence_exact
[relation] Actual short exactness certificate for the sequence of chain complexes.
[status] proved
[scope] It follows from embedding injectivity and the singular functor preserving monos.
-/
theorem relativeChainSequenceShortExact (P : TopologicalPair) :
    (relativeChainSequence R P).ShortExact := by
  have : (singularChainsFunctor R).PreservesMonomorphisms := by
    dsimp [singularChainsFunctor]
    infer_instance
  refine { exact := ShortComplex.cokernelSequence_exact _, mono_f := ?_, epi_g := ?_ }
  · change Mono ((singularChainsFunctor R).map P.inclusion)
    infer_instance
  · change Epi (cokernel.π ((singularChainsFunctor R).map P.inclusion))
    infer_instance

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1; HomologicalComplex.homology
[relation] Actual absolute singular homology module.
[status] definition
[scope] The coefficient ring is explicit.
-/
def absoluteHomology (X : TopCat.{0}) (i : ℕ) : ModuleCat.{0} R :=
  (singularChains R X).homology i

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1; HomologicalComplex.homology
[relation] Actual relative singular homology module of the quotient chain complex.
[status] definition
[scope] It is never an independent vector-space parameter.
-/
def relativeHomology (P : TopologicalPair) (i : ℕ) : ModuleCat.{0} R :=
  (relativeChains R P).homology i

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Equation (VI.20), alpha_i
[relation] Absolute homology map induced by the actual inclusion.
[status] definition
[scope] This gives H_i(subspace) to H_i(ambient).
-/
def absoluteInclusion (P : TopologicalPair) (i : ℕ) :
    absoluteHomology R P.subspace i ⟶ absoluteHomology R P.ambient i :=
  HomologicalComplex.homologyMap ((singularChainsFunctor R).map P.inclusion) i

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Equation (VI.20), beta_i
[relation] Homology map induced by the actual quotient of singular chains.
[status] definition
[scope] This gives H_i(ambient) to H_i(ambient,subspace).
-/
def absoluteToRelative (P : TopologicalPair) (i : ℕ) :
    absoluteHomology R P.ambient i ⟶ relativeHomology R P i :=
  HomologicalComplex.homologyMap (relativeProjection R P) i

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Equation (VI.20), partial_(i+1); ShortComplex.ShortExact.δ
[relation] Actual connecting map obtained from the short exact chain sequence.
[status] definition
[scope] Degree i+1 maps to degree i; there is no truncated predecessor at zero.
-/
def relativeBoundary (P : TopologicalPair) (i : ℕ) :
    relativeHomology R P (i + 1) ⟶ absoluteHomology R P.subspace i :=
  (relativeChainSequenceShortExact R P).δ (i + 1) i rfl

/--
[source] Mathlib401d
[locator] CategoryTheory.Limits.cokernel.map
[relation] Actual chain map induced by a commuting square of topological pairs.
[status] definition
[scope] Its descent equation follows from functoriality on continuous maps.
-/
def relativeChainsMap {P Q : TopologicalPair} (φ : PairMap P Q) :
    relativeChains R P ⟶ relativeChains R Q :=
  cokernel.map ((singularChainsFunctor R).map P.inclusion)
    ((singularChainsFunctor R).map Q.inclusion)
    ((singularChainsFunctor R).map φ.subspaceMap)
    ((singularChainsFunctor R).map φ.ambientMap)
    (by simpa only [← Functor.map_comp] using
      congrArg (singularChainsFunctor R).map φ.commutes)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, gamma_i
[relation] Actual relative homology morphism induced by the map of pairs.
[status] definition
[scope] The ambient inclusion into V is supplied at the level of spaces.
-/
def relativeHomologyMap {P Q : TopologicalPair} (φ : PairMap P Q) (i : ℕ) :
    relativeHomology R P i ⟶ relativeHomology R Q i :=
  HomologicalComplex.homologyMap (relativeChainsMap R φ) i

variable {R}

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Lemma 6.21; TopCat.Homotopy.singularChainComplexFunctorObjMap
[relation] The actual prism chain homotopy derived from a continuous sweeping homotopy.
[status] definition
[scope] The orientation is from inclusion composed with T to inclusion.
-/
def sweepingPrism (P : TopologicalPair) (T : P.subspace ⟶ P.subspace)
    (H : TopCat.Homotopy (T ≫ P.inclusion) P.inclusion) (i : ℕ) :
    (singularChains R P.subspace).X i ⟶ (singularChains R P.ambient).X (i + 1) :=
  (H.singularChainComplexFunctorObjMap (ModuleCat.of R R)).hom i (i + 1)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Lemma 6.21, swept prism modulo the fibre
[relation] The actual prism applied to absolute cycles, then projected to relative chains.
[status] definition
[scope] Cycle closure and descent are stated explicitly below.
-/
def sweptCycles (P : TopologicalPair) (T : P.subspace ⟶ P.subspace)
    (H : TopCat.Homotopy (T ≫ P.inclusion) P.inclusion) (i : ℕ) :
    (singularChains R P.subspace).cycles i ⟶ (relativeChains R P).X (i + 1) :=
  (singularChains R P.subspace).iCycles i ≫ sweepingPrism P T H i ≫
    (relativeProjection R P).f (i + 1)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Lemma 6.21, prism-boundary computation
[relation] Well-definedness target: a swept cycle has zero relative boundary.
[status] statement
[scope] This is an equality of actual morphisms of chain modules.
-/
def sweepingCycleClosureStatement (P : TopologicalPair) (T : P.subspace ⟶ P.subspace)
    (H : TopCat.Homotopy (T ≫ P.inclusion) P.inclusion) (i : ℕ) : Prop :=
  sweptCycles (R := R) P T H i ≫ (relativeChains R P).d (i + 1) i = 0

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Lemma 6.21; HomologicalComplex.liftCycles'
[relation] Actual factorization of swept cycles through relative cycles.
[status] definition
[scope] Requires exactly the stated cycle-closure proof.
-/
def sweptRelativeCycles (P : TopologicalPair) (T : P.subspace ⟶ P.subspace)
    (H : TopCat.Homotopy (T ≫ P.inclusion) P.inclusion) (i : ℕ)
    (h : sweepingCycleClosureStatement (R := R) P T H i) :
    (singularChains R P.subspace).cycles i ⟶ (relativeChains R P).cycles (i + 1) :=
  (relativeChains R P).liftCycles' (sweptCycles P T H i) i rfl h

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Lemma 6.21, independence of the representing cycle
[relation] Well-definedness target: swept boundaries have zero relative homology class.
[status] statement
[scope] This is the precise cokernel relation needed for descent to H_i.
-/
def sweepingBoundaryDescentStatement (P : TopologicalPair) (T : P.subspace ⟶ P.subspace)
    (H : TopCat.Homotopy (T ≫ P.inclusion) P.inclusion) (i : ℕ)
    (h : sweepingCycleClosureStatement (R := R) P T H i) : Prop :=
  ((singularChains R P.subspace).sc i).toCycles ≫
    (sweptRelativeCycles P T H i h ≫ (relativeChains R P).homologyπ (i + 1)) = 0

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Lemma 6.21, L_i; ShortComplex.descHomology
[relation] Actual sweeping map obtained by descending the canonical prism chain homotopy.
[status] definition
[scope] Both well-definedness conditions are explicit proof arguments, not axioms.
-/
def sweepingMap (P : TopologicalPair) (T : P.subspace ⟶ P.subspace)
    (H : TopCat.Homotopy (T ≫ P.inclusion) P.inclusion) (i : ℕ)
    (h : sweepingCycleClosureStatement (R := R) P T H i)
    (h' : sweepingBoundaryDescentStatement (R := R) P T H i h) :
    absoluteHomology R P.subspace i ⟶ relativeHomology R P (i + 1) :=
  ((singularChains R P.subspace).sc i).descHomology
    (sweptRelativeCycles P T H i h ≫ (relativeChains R P).homologyπ (i + 1)) h'

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Lemma 6.21, partial_(i+1) L_i = T_i - identity
[relation] The boundary formula for the actual swept homology class.
[status] statement
[scope] Categorical composition is written left-to-right.
-/
def sweepingBoundaryFormulaStatement (P : TopologicalPair) (T : P.subspace ⟶ P.subspace)
    (H : TopCat.Homotopy (T ≫ P.inclusion) P.inclusion) (i : ℕ)
    (h : sweepingCycleClosureStatement (R := R) P T H i)
    (h' : sweepingBoundaryDescentStatement (R := R) P T H i h) : Prop :=
  sweepingMap P T H i h h' ≫ relativeBoundary R P i =
    HomologicalComplex.homologyMap ((singularChainsFunctor R).map T) i -
      𝟙 (((singularChainsFunctor R).obj P.subspace).homology i)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, M = V_b times [0,1] modulo (a,0) = (T(a),1)
[relation] The actual generating endpoint relation for the mapping torus.
[status] definition
[scope] The topological monodromy is a specified homeomorphism of the fibre.
-/
def mappingTorusRelation (A : TopCat.{0}) (T : A ≃ₜ A)
    (p q : A × unitInterval) : Prop :=
  p.2 = 0 ∧ q.2 = 1 ∧ q.1 = T p.1

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, mapping-torus presentation; Relation.EqvGen.setoid
[relation] The actual quotient topological space of the cylinder by endpoint gluing.
[status] definition
[scope] Equivalence closure and quotient topology are mathlib constructions.
-/
def mappingTorus (A : TopCat.{0}) (T : A ≃ₜ A) : TopCat.{0} :=
  TopCat.of (Quotient (Relation.EqvGen.setoid (mappingTorusRelation A T)))

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, inclusion of the distinguished fibre in M
[relation] Actual continuous inclusion a maps to the class of (a,1).
[status] definition
[scope] Choosing endpoint one makes the canonical prism boundary equal T minus identity.
-/
def mappingTorusFiberInclusion (A : TopCat.{0}) (T : A ≃ₜ A) : A ⟶ mappingTorus A T :=
  TopCat.ofHom {
    toFun := fun a => Quotient.mk _ (a, (1 : unitInterval))
    continuous_toFun := continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const) }

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, mapping-torus fibre
[relation] Well-definedness target identifying the distinguished fibre as an embedded subspace.
[status] statement
[scope] This is a claim about the actual quotient topology, not a free embedding parameter.
-/
def mappingTorusFiberEmbeddingStatement (A : TopCat.{0}) (T : A ≃ₜ A) : Prop :=
  Topology.IsEmbedding (mappingTorusFiberInclusion A T)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, pair (M,V_b)
[relation] The actual mapping-torus pair once its fibre embedding has been established.
[status] definition
[scope] Requires the named quotient-topology embedding theorem.
-/
def mappingTorusPair (A : TopCat.{0}) (T : A ≃ₜ A)
    (h : mappingTorusFiberEmbeddingStatement A T) : TopologicalPair where
  ambient := mappingTorus A T
  subspace := A
  inclusion := mappingTorusFiberInclusion A T
  isEmbedding := h

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, topological monodromy on the fibre
[relation] The actual continuous map underlying the given fibre homeomorphism.
[status] definition
[scope] It is a geometric map of spaces before applying singular homology.
-/
def fiberMonodromy (A : TopCat.{0}) (T : A ≃ₜ A) : A ⟶ A :=
  TopCat.ofHom ⟨T, T.continuous⟩

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Lemma 6.21, image of the prism z times [0,1]
[relation] Actual canonical homotopy through the quotient classes of (a,t).
[status] definition
[scope] At zero it equals inclusion composed with T; at one it equals inclusion.
-/
def mappingTorusSweepingHomotopy (A : TopCat.{0}) (T : A ≃ₜ A) :
    TopCat.Homotopy (fiberMonodromy A T ≫ mappingTorusFiberInclusion A T)
      (mappingTorusFiberInclusion A T) where
  toFun p := Quotient.mk _ (p.2, p.1)
  continuous_toFun := continuous_quotient_mk'.comp (continuous_snd.prodMk continuous_fst)
  map_zero_left _a := Quotient.sound (Relation.EqvGen.rel _ _ ⟨rfl, rfl, rfl⟩)
  map_one_left _ := rfl

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Lemma 6.21, construction of L_i
[relation] Both precise well-definedness assertions for the canonical mapping-torus prism.
[status] statement
[scope] Quantifies over every degree and the actual canonical continuous homotopy.
-/
def canonicalSweepingWellDefinedStatement (A : TopCat.{0}) (T : A ≃ₜ A)
    (h : mappingTorusFiberEmbeddingStatement A T) : Prop :=
  ∀ i, ∃ hc : sweepingCycleClosureStatement (R := R) (mappingTorusPair A T h)
    (fiberMonodromy A T) (mappingTorusSweepingHomotopy A T) i,
    sweepingBoundaryDescentStatement (R := R) (mappingTorusPair A T h)
      (fiberMonodromy A T) (mappingTorusSweepingHomotopy A T) i hc

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Lemma 6.21, canonical L_i
[relation] Actual sweeping map constructed from the canonical quotient homotopy.
[status] definition
[scope] Classical choice selects only proofs of the two explicit descent propositions.
-/
def canonicalSweepingMap (A : TopCat.{0}) (T : A ≃ₜ A)
    (h : mappingTorusFiberEmbeddingStatement A T)
    (hs : canonicalSweepingWellDefinedStatement (R := R) A T h) (i : ℕ) :
    absoluteHomology R A i ⟶ relativeHomology R (mappingTorusPair A T h) (i + 1) :=
  sweepingMap (mappingTorusPair A T h) (fiberMonodromy A T)
    (mappingTorusSweepingHomotopy A T) i (Classical.choose (hs i))
    (Classical.choose_spec (hs i))

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Proposition 6.22, cited there as [LP18, Proposition 13]
[relation] Injectivity of the actual canonical sweeping homomorphism.
[status] statement
[scope] Restricted to a mapping torus; this is not asserted for an arbitrary homotopy.
-/
def canonicalSweepingInjectiveStatement (A : TopCat.{0}) (T : A ≃ₜ A)
    (h : mappingTorusFiberEmbeddingStatement A T)
    (hs : canonicalSweepingWellDefinedStatement (R := R) A T h) (i : ℕ) : Prop :=
  Function.Injective (canonicalSweepingMap A T h hs i)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definition 6.23, T = identity + L_(i-1) partial_i
[relation] Actual relative monodromy on the singular homology of the mapping-torus pair.
[status] definition
[scope] Degree zero is explicitly identity; positive degrees use the derived connecting map.
-/
def mappingTorusRelativeMonodromy (A : TopCat.{0}) (T : A ≃ₜ A)
    (h : mappingTorusFiberEmbeddingStatement A T)
    (hs : canonicalSweepingWellDefinedStatement (R := R) A T h) :
    (i : ℕ) → (relativeHomology R (mappingTorusPair A T h) i ⟶
      relativeHomology R (mappingTorusPair A T h) i)
  | 0 => 𝟙 _
  | i + 1 => 𝟙 _ + relativeBoundary R (mappingTorusPair A T h) i ≫
      canonicalSweepingMap A T h hs i

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, inclusion (M,V_b) into (V,V_b)
[relation] An ambient extension of a topological pair retaining exactly the same fibre.
[status] definition
[scope] Both inclusions are actual embeddings and the ambient map commutes with them.
-/
structure PairExtension (P : TopologicalPair) where
  ambient : TopCat.{0}
  inclusion : P.subspace ⟶ ambient
  isEmbedding : Topology.IsEmbedding inclusion
  ambientMap : P.ambient ⟶ ambient
  ambientIsEmbedding : Topology.IsEmbedding ambientMap
  commutes : P.inclusion ≫ ambientMap = inclusion

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, pair (V,V_b)
[relation] The actual extended pair, with the fibre unchanged.
[status] definition
[scope] All homology groups are determined by the extension's topological spaces.
-/
def extendedPair (P : TopologicalPair) (E : PairExtension P) : TopologicalPair where
  ambient := E.ambient
  subspace := P.subspace
  inclusion := E.inclusion
  isEmbedding := E.isEmbedding

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Section VI.2.1, morphism inducing gamma_i
[relation] The actual commuting map from the mapping-torus pair to the extended pair.
[status] definition
[scope] Its fibre map is identity.
-/
def extensionPairMap (P : TopologicalPair) (E : PairExtension P) :
    PairMap P (extendedPair P E) where
  ambientMap := E.ambientMap
  subspaceMap := 𝟙 _
  commutes := by
    change P.inclusion ≫ E.ambientMap = 𝟙 P.subspace ≫ E.inclusion
    simpa only [Category.id_comp] using E.commutes

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definition 6.24, T = identity + gamma_i L_(i-1) partial_i
[relation] Actual relative monodromy of the ambient extension, formed from actual induced maps.
[status] definition
[scope] The degree-zero operator is identity and no homology operator is supplied freely.
-/
def extendedRelativeMonodromy (A : TopCat.{0}) (T : A ≃ₜ A)
    (h : mappingTorusFiberEmbeddingStatement A T)
    (hs : canonicalSweepingWellDefinedStatement (R := R) A T h)
    (E : PairExtension (mappingTorusPair A T h)) :
    (i : ℕ) → (relativeHomology R (extendedPair _ E) i ⟶
      relativeHomology R (extendedPair _ E) i)
  | 0 => 𝟙 _
  | i + 1 => 𝟙 _ + relativeBoundary R (extendedPair _ E) i ≫
      canonicalSweepingMap A T h hs i ≫
      relativeHomologyMap R (extensionPairMap _ E) (i + 1)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definitions 6.23 and 6.24, automorphisms called monodromy
[relation] Well-definedness target that the constructed relative operator is invertible.
[status] statement
[scope] This is about the operator produced by the canonical prism and actual connecting map.
-/
def extendedMonodromyAutomorphismStatement (A : TopCat.{0}) (T : A ≃ₜ A)
    (h : mappingTorusFiberEmbeddingStatement A T)
    (hs : canonicalSweepingWellDefinedStatement (R := R) A T h)
    (E : PairExtension (mappingTorusPair A T h)) (i : ℕ) : Prop :=
  IsIso (extendedRelativeMonodromy A T h hs E i)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Corollary 6.25, equivariance of the relative long exact sequence
[relation] Fibre inclusion, boundary, absolute-to-relative and pair-inclusion maps intertwine actual monodromy.
[status] statement
[scope] Monodromy on absolute ambient homology is the identity specified by Definition 6.24.
-/
def relativeMonodromyEquivarianceStatement (A : TopCat.{0}) (T : A ≃ₜ A)
    (h : mappingTorusFiberEmbeddingStatement A T)
    (hs : canonicalSweepingWellDefinedStatement (R := R) A T h)
    (E : PairExtension (mappingTorusPair A T h)) (i : ℕ) : Prop :=
  HomologicalComplex.homologyMap ((singularChainsFunctor R).map (fiberMonodromy A T)) i ≫
      absoluteInclusion R (extendedPair _ E) i =
    absoluteInclusion R (extendedPair _ E) i ∧
  extendedRelativeMonodromy A T h hs E (i + 1) ≫
      relativeBoundary R (extendedPair _ E) i =
    relativeBoundary R (extendedPair _ E) i ≫
      HomologicalComplex.homologyMap ((singularChainsFunctor R).map (fiberMonodromy A T)) i ∧
  absoluteToRelative R (extendedPair _ E) i ≫
      extendedRelativeMonodromy A T h hs E i =
    absoluteToRelative R (extendedPair _ E) i ∧
  mappingTorusRelativeMonodromy A T h hs i ≫
      relativeHomologyMap R (extensionPairMap _ E) i =
    relativeHomologyMap R (extensionPairMap _ E) i ≫
      extendedRelativeMonodromy A T h hs E i

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Proposition 6.26(i), invariant classes
[relation] Actual fixed submodule, defined as the kernel of T minus identity.
[status] definition
[scope] The operator acts on an explicitly constructed relative homology module.
-/
def monodromyFixedSubmodule {V : ModuleCat.{0} R} (T : V ⟶ V) : Submodule R V :=
  LinearMap.ker (T.hom - LinearMap.id)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Proposition 6.26(i)
[relation] Under gamma injectivity, invariant relative classes are exactly the absolute image.
[status] statement
[scope] The actual canonical sweeping injectivity is also an explicit hypothesis.
-/
def absoluteImageEqualsInvariantsStatement (A : TopCat.{0}) (T : A ≃ₜ A)
    (h : mappingTorusFiberEmbeddingStatement A T)
    (hs : canonicalSweepingWellDefinedStatement (R := R) A T h)
    (E : PairExtension (mappingTorusPair A T h)) (i : ℕ)
    (_hL : canonicalSweepingInjectiveStatement (R := R) A T h hs i)
    (_hγ : Function.Injective
      (relativeHomologyMap R (extensionPairMap _ E) (i + 1))) : Prop :=
  LinearMap.range (absoluteToRelative R (extendedPair _ E) (i + 1)).hom =
    monodromyFixedSubmodule (extendedRelativeMonodromy A T h hs E (i + 1))

end Toric.PrzyjalkowskiRelativeMonodromyStatements
