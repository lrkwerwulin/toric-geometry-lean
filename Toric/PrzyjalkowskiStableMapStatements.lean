module
public import Toric.PrzyjalkowskiSheafCohomologyStatements
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.KrullDimension

/-!
# Genus-zero marked maps: genuine geometric point objects

Definition 2.1 in Przyjalkowski is a moduli STACK, not a set of arbitrary
numbers. This file supplies genuine complex geometric-point objects as a
first part of that construction: a proper reduced connected nodal curve,
actual right-derived H^1(O) = 0, distinct smooth marked points, a scheme map,
and finiteness of its actual automorphism set. Arithmetic genus zero is not
represented by a freely chosen integer. A node is characterized by its
completed local complex algebra C[[u,v]]/(uv).

The moduli problem over general base schemes, homology degree beta, the
Deligne--Mumford representability theorem, universal curve, cotangent LINE
BUNDLE on that stack, virtual fundamental class and intersection pairing
are still separate dependencies. A pointwise cotangent space below is not
silently identified with the global psi class of Definition 2.2.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace Toric.PrzyjalkowskiStableMapStatements

/-- The base scheme Spec C.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] Actual complex geometric-point data; this is not yet the relative moduli stack or its virtual fundamental class.
-/
abbrev complexBase : Scheme :=
  Spec (CommRingCat.of ℂ)

/-- The unique point of the complex base scheme.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] Actual complex geometric-point data; this is not yet the relative moduli stack or its virtual fundamental class.
-/
def complexBasePoint : complexBase :=
  IsLocalRing.closedPoint ℂ

/-- The actual map from complex scalars to global functions.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] Actual complex geometric-point data; this is not yet the relative moduli stack or its virtual fundamental class.
-/
def complexGlobalScalarMap {C : Scheme} (s : C ⟶ complexBase) : ℂ →+* Γ(C,⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ s.appTop).hom

/-- The actual scalar homomorphism into a local ring.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] Actual complex geometric-point data; this is not yet the relative moduli stack or its virtual fundamental class.
-/
def complexStalkScalarMap {C : Scheme} (s : C ⟶ complexBase) (x : C) : ℂ →+* C.presheaf.stalk x :=
  (C.presheaf.germ ⊤ x (by trivial)).hom.comp (complexGlobalScalarMap s)

/-- The structure sheaf with its additive group structure retained.

[source] Mathlib401d
[locator] Mathlib CategoryTheory.Sites.Whiskering.sheafCompose and AlgebraicGeometry.Scheme.sheaf.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] A genuine sheaf on the Zariski topology; no arbitrary cohomology type is supplied.
-/
def additiveStructureSheaf (C : Scheme.{0}) : TopCat.Sheaf AddCommGrpCat.{0} C.carrier :=
  (sheafCompose (Opens.grothendieckTopology C.carrier)
    ((forget₂ CommRingCat RingCat) ⋙ (forget₂ RingCat AddCommGrpCat))).obj C.sheaf

/-- The actual Ext-defined Zariski sheaf cohomology group.

[source] Mathlib401d
[locator] Mathlib CategoryTheory.Sites.SheafCohomology.Basic, Sheaf.H; HasExt.standard.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] Canonical derived-category construction from the actual additive structure sheaf.
-/
abbrev structureSheafCohomology (C : Scheme.{0}) (i : ℕ) : Type 1 :=
  letI := CategoryTheory.HasExt.standard (TopCat.Sheaf AddCommGrpCat.{0} C.carrier)
  CategoryTheory.Sheaf.H.{1} (additiveStructureSheaf C) i

/-- The nodal equation uv in the two-variable formal power-series ring.

[source] Stacks0C46
[locator] Stacks 0C46, Section 53.19, opening completed-local-ring characterization.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] Actual complex geometric-point data; this is not yet the relative moduli stack or its virtual fundamental class.
-/
def splitNodeIdeal : Ideal (MvPowerSeries (Fin 2) ℂ) :=
  Ideal.span {MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2)}

/-- The actual complete nodal algebra C[[u,v]]/(uv).

[source] Stacks0C46
[locator] Stacks 0C46, Section 53.19.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] Actual complex geometric-point data; this is not yet the relative moduli stack or its virtual fundamental class.
-/
abbrev SplitNodeRing : Type :=
  MvPowerSeries (Fin 2) ℂ ⧸ splitNodeIdeal

/-- The maximal-ideal-adic completion of the actual local ring.

[source] Stacks0C46; Mathlib401d
[locator] Stacks 0C46; Mathlib RingTheory.AdicCompletion.Algebra.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] Actual complex geometric-point data; this is not yet the relative moduli stack or its virtual fundamental class.
-/
abbrev CompletedLocalRing (C : Scheme) (x : C) : Type :=
  AdicCompletion (IsLocalRing.maximalIdeal (C.presheaf.stalk x)) (C.presheaf.stalk x)

/-- A split node is a complex-algebra isomorphism of completed local rings.

[source] Stacks0C46
[locator] Stacks 0C46, Section 53.19; Lemma 53.19.3.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] The isomorphism is over C, not merely an abstract ring isomorphism.
-/
def IsSplitNode {C : Scheme} (s : C ⟶ complexBase) (x : C) : Prop :=
  letI : Algebra ℂ (C.presheaf.stalk x) := (complexStalkScalarMap s x).toAlgebra
  Nonempty (CompletedLocalRing C x ≃ₐ[ℂ] SplitNodeRing)

/-- The local formal smoothness condition at a curve point.

[source] Mathlib401d
[locator] Mathlib AlgebraicGeometry.Morphisms.Smooth, Scheme.Hom.smoothLocus.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] For a finite-presentation curve over C, this is membership in the actual smooth locus.
-/
def IsSmoothCurvePoint {C : Scheme} (s : C ⟶ complexBase) (x : C) : Prop :=
  (s.stalkMap x).hom.FormallySmooth

/-- Every closed point is smooth or an ordinary double point.

[source] Stacks0C46
[locator] Stacks Definition 53.19.1 (tag 0C46).
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] The closed-point restriction agrees with the source definition; C is algebraically closed.
-/
def HasAtWorstNodalSingularities {C : Scheme} (s : C ⟶ complexBase) : Prop :=
  ∀ x : C, IsClosed ({x} : Set C) → IsSmoothCurvePoint s x ∨ IsSplitNode s x

/-- A proper connected reduced nodal curve with actual arithmetic genus zero.

[source] FultonPandharipande1997; Stacks0BY6; Stacks0C46
[locator] FultonPandharipande1997 Section 1.1; Stacks 0BY6 Definition 53.8.1; Stacks 0C46.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] H^0(O)=C and H^1(O)=0 are explicit. Reducible nodal trees are allowed; irreducibility is not imposed.
-/
def IsGenusZeroPrestableCurve {C : Scheme} (s : C ⟶ complexBase) : Prop :=
  IsProper s ∧ IsReduced C ∧ ConnectedSpace C ∧
    topologicalKrullDim C = 1 ∧ LocallyOfFinitePresentation s ∧
    Function.Bijective (complexGlobalScalarMap s) ∧
    Subsingleton (PrzyjalkowskiSheafCohomologyStatements.structureModuleCohomology s 1) ∧
      HasAtWorstNodalSingularities s

/-- The actual data of a genus-zero marked map to a fixed complex scheme.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] Actual complex geometric-point data; this is not yet the relative moduli stack or its virtual fundamental class.
-/
structure PrestableMap {X : Scheme} (sX : X ⟶ complexBase) (n : ℕ) where
  curve : Scheme
  structureMap : curve ⟶ complexBase
  curve_condition : IsGenusZeroPrestableCurve structureMap
  mark : Fin n → (complexBase ⟶ curve)
  mark_over : ∀ i, mark i ≫ structureMap = 𝟙 complexBase
  marks_distinct : Function.Injective (fun i => mark i complexBasePoint)
  marks_smooth : ∀ i, IsSmoothCurvePoint structureMap (mark i complexBasePoint)
  map : curve ⟶ X
  map_over : map ≫ sX = structureMap

/-- Automorphisms of the marked map, as actual scheme isomorphisms.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] Both the map to X and every marking must be preserved; finiteness is not an arbitrary certificate on a different type.
-/
abbrev StableMapAutomorphism {X : Scheme} {sX : X ⟶ complexBase} {n : ℕ}
    (M : PrestableMap sX n) : Type :=
  {e : M.curve ≅ M.curve // e.hom ≫ M.map = M.map ∧
    ∀ i, M.mark i ≫ e.hom = M.mark i}

/-- Stability means finiteness of the actual marked-map automorphism set.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] Actual complex geometric-point data; this is not yet the relative moduli stack or its virtual fundamental class.
-/
def IsStableMap {X : Scheme} {sX : X ⟶ complexBase} {n : ℕ}
    (M : PrestableMap sX n) : Prop :=
  Finite (StableMapAutomorphism M)

/-- The type of actual stable geometric-point maps.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] Actual complex geometric-point data; this is not yet the relative moduli stack or its virtual fundamental class.
-/
abbrev StableMap {X : Scheme} (sX : X ⟶ complexBase) (n : ℕ) : Type _ :=
  {M : PrestableMap sX n // IsStableMap M}

/-- Evaluation is composition of the marking with the actual map.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] Actual complex geometric-point data; this is not yet the relative moduli stack or its virtual fundamental class.
-/
def stableEvaluation {X : Scheme} {sX : X ⟶ complexBase} {n : ℕ}
    (M : PrestableMap sX n) (i : Fin n) : complexBase ⟶ X :=
  M.mark i ≫ M.map

/-- Isomorphisms between marked maps, retaining the two commutative diagrams.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] Actual complex geometric-point data; this is not yet the relative moduli stack or its virtual fundamental class.
-/
structure StableMapIso {X : Scheme} {sX : X ⟶ complexBase} {n : ℕ}
    (M N : PrestableMap sX n) where
  iso : M.curve ≅ N.curve
  map_comm : iso.hom ≫ N.map = M.map
  mark_comm : ∀ i, M.mark i ≫ iso.hom = N.mark i

/-- The identity marked-map isomorphism.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] Construction proof only; no literature theorem is proved.
-/
def stableMapIsoRefl {X : Scheme} {sX : X ⟶ complexBase} {n : ℕ}
    (M : PrestableMap sX n) : StableMapIso M M :=
  ⟨Iso.refl _, by simp, by intro i; simp⟩

/-- Composition of the actual curve isomorphisms.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] Construction proof only; the map and markings commute by associativity.
-/
def stableMapIsoTrans {X : Scheme} {sX : X ⟶ complexBase} {n : ℕ}
    {M N P : PrestableMap sX n} (e : StableMapIso M N) (f : StableMapIso N P) : StableMapIso M P :=
  ⟨e.iso ≪≫ f.iso, by simpa only [Iso.trans_hom, Category.assoc, f.map_comm] using e.map_comm,
    by intro i; simpa only [Iso.trans_hom, ← Category.assoc, e.mark_comm] using f.mark_comm i⟩

/-- Invert the actual scheme isomorphism and both diagrams.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] Construction proof only.
-/
def stableMapIsoSymm {X : Scheme} {sX : X ⟶ complexBase} {n : ℕ}
    {M N : PrestableMap sX n} (e : StableMapIso M N) : StableMapIso N M :=
  ⟨e.iso.symm, by rw [← e.map_comm]; simp,
    by intro i; rw [← e.mark_comm i]; simp⟩

/-- The genuine equivalence relation of isomorphic stable geometric points.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] Actual complex geometric-point data; this is not yet the relative moduli stack or its virtual fundamental class.
-/
def stableMapSetoid {X : Scheme} (sX : X ⟶ complexBase) (n : ℕ) : Setoid (StableMap sX n) :=
  { r := fun M N => Nonempty (StableMapIso M.val N.val)
    iseqv := ⟨fun M => ⟨stableMapIsoRefl M.val⟩,
      fun ⟨e⟩ => ⟨stableMapIsoSymm e⟩, fun ⟨e⟩ ⟨f⟩ => ⟨stableMapIsoTrans e f⟩⟩ }

/-- Isomorphism classes of stable complex point maps.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] A quotient set of point objects, not a Deligne--Mumford stack or a coarse moduli scheme.
-/
abbrev StableMapClasses {X : Scheme} (sX : X ⟶ complexBase) (n : ℕ) : Type _ :=
  Quotient (stableMapSetoid sX n)

/-- Evaluation is independent of an isomorphism of marked maps.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] statement; proposition defined, no proof supplied.
[scope] Actual complex geometric-point data; this is not yet the relative moduli stack or its virtual fundamental class.
-/
def evaluationInvariantStatement {X : Scheme} {sX : X ⟶ complexBase} {n : ℕ}
    (M N : PrestableMap sX n) (e : StableMapIso M N) (i : Fin n) : Prop :=
  stableEvaluation M i = stableEvaluation N i

/-- The exact quotient-respectfulness proposition for evaluation on point classes.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] statement; proposition defined, no proof supplied.
[scope] Actual complex geometric-point data; this is not yet the relative moduli stack or its virtual fundamental class.
-/
def evaluationDescentStatement {X : Scheme} (sX : X ⟶ complexBase) (n : ℕ) (i : Fin n) : Prop :=
  ∀ M N : StableMap sX n, Nonempty (StableMapIso M.val N.val) →
    stableEvaluation M.val i = stableEvaluation N.val i

/-- Evaluation descends to the actual quotient once its respectfulness theorem is supplied.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] Actual complex geometric-point data; this is not yet the relative moduli stack or its virtual fundamental class.
-/
def stableClassEvaluation {X : Scheme} (sX : X ⟶ complexBase) (n : ℕ) (i : Fin n)
    (h : evaluationDescentStatement sX n i) : StableMapClasses sX n → (complexBase ⟶ X) :=
  Quotient.lift (fun M => stableEvaluation M.val i) h

/-- The actual cotangent space m_x/m_x^2, with scalars restricted from the local ring.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1, cotangent fiber of L_i; Mathlib IsLocalRing.CotangentSpace.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] This is a fiber vector space. A global line bundle and its first Chern class require the relative moduli stack.
-/
def markedCotangentSpace {C : Scheme} (s : C ⟶ complexBase) (x : C) : ModuleCat ℂ :=
  letI : Module ℂ (IsLocalRing.CotangentSpace (C.presheaf.stalk x)) :=
    Module.compHom (IsLocalRing.CotangentSpace (C.presheaf.stalk x)) (complexStalkScalarMap s x)
  ModuleCat.of ℂ (IsLocalRing.CotangentSpace (C.presheaf.stalk x))

/-- The actual cotangent fiber at the i-th marking.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] definition; actual mathematical object.
[scope] Actual complex geometric-point data; this is not yet the relative moduli stack or its virtual fundamental class.
-/
def stableMarkedCotangentSpace {X : Scheme} {sX : X ⟶ complexBase} {n : ℕ}
    (M : PrestableMap sX n) (i : Fin n) : ModuleCat ℂ :=
  markedCotangentSpace M.structureMap (M.mark i complexBasePoint)

/-- Smooth marked points on the one-dimensional curve have one-dimensional cotangent space.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] statement; proposition defined, no proof supplied.
[scope] Actual complex geometric-point data; this is not yet the relative moduli stack or its virtual fundamental class.
-/
def markedCotangentDimensionStatement {X : Scheme} {sX : X ⟶ complexBase} {n : ℕ}
    (M : PrestableMap sX n) (i : Fin n) : Prop :=
  Module.finrank ℂ (stableMarkedCotangentSpace M i) = 1

/-- Finite-dimensionality is separately stated so finrank is not used vacuously.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] statement; proposition defined, no proof supplied.
[scope] Actual complex geometric-point data; this is not yet the relative moduli stack or its virtual fundamental class.
-/
def markedCotangentFiniteStatement {X : Scheme} {sX : X ⟶ complexBase} {n : ℕ}
    (M : PrestableMap sX n) (i : Fin n) : Prop :=
  Module.Finite ℂ (stableMarkedCotangentSpace M i)

/-- Conjugation by a marked-map isomorphism preserves finiteness of automorphisms.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] statement; proposition defined, no proof supplied.
[scope] Actual complex geometric-point data; this is not yet the relative moduli stack or its virtual fundamental class.
-/
def stabilityIsomorphismInvariantStatement {X : Scheme} {sX : X ⟶ complexBase} {n : ℕ}
    (M N : PrestableMap sX n) (e : StableMapIso M N) : Prop :=
  IsStableMap M ↔ IsStableMap N

/-- There is an equivalence of the actual automorphism sets under isomorphism.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] statement; proposition defined, no proof supplied.
[scope] Actual complex geometric-point data; this is not yet the relative moduli stack or its virtual fundamental class.
-/
def automorphismConjugationStatement {X : Scheme} {sX : X ⟶ complexBase} {n : ℕ}
    (M N : PrestableMap sX n) (e : StableMapIso M N) : Prop :=
  Nonempty (StableMapAutomorphism M ≃ StableMapAutomorphism N)

/-- The pointwise cotangent spaces are invariant under marked-map isomorphism.

[source] Przyjalkowski2018v2; FultonPandharipande1997
[locator] Definition 2.1; Fulton--Pandharipande, Notes on Stable Maps and Quantum Cohomology, Section 1.1, pp.10-12.
[relation] explicit_geometric_foundation
[status] statement; proposition defined, no proof supplied.
[scope] Actual complex geometric-point data; this is not yet the relative moduli stack or its virtual fundamental class.
-/
def cotangentIsomorphismInvariantStatement {X : Scheme} {sX : X ⟶ complexBase} {n : ℕ}
    (M N : PrestableMap sX n) (e : StableMapIso M N) (i : Fin n) : Prop :=
  Nonempty (stableMarkedCotangentSpace M i ≃ₗ[ℂ] stableMarkedCotangentSpace N i)

/-- The module-valued and additive Ext constructions compute the same structure-sheaf cohomology.
[source] AxiomStacksF56a316; Mathlib401d; Stacks0BY6
[locator] Curves/GenusCurve/Basic.lean; Mathlib SheafCohomology.Basic and Abelian.RightDerived.
[relation] well_definedness_comparison
[status] statement; proposition defined, no proof supplied.
[scope] Both sides are constructed from the same actual scheme. The comparison is an additive equivalence, not an assumed equality of ranks.
-/
def structureCohomologyComparisonStatement {C : Scheme.{0}}
    (s : C ⟶ complexBase) (i : ℕ) : Prop :=
  letI := CategoryTheory.HasExt.standard (TopCat.Sheaf AddCommGrpCat.{0} C.carrier)
  Nonempty ((PrzyjalkowskiSheafCohomologyStatements.structureModuleCohomology s i) ≃+
    structureSheafCohomology C i)

/-- The actual arithmetic genus of a prestable curve is zero.
[source] Stacks0BY6; AxiomStacksF56a316
[locator] Stacks Definition 53.8.1; Curves/GenusCurve/Basic.lean, genus.
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Uses actual right-derived structure-sheaf cohomology with its C-module structure.
-/
def prestableArithmeticGenusZeroStatement {C : Scheme.{0}} (s : C ⟶ complexBase)
    (_h : IsGenusZeroPrestableCurve s) : Prop :=
  PrzyjalkowskiSheafCohomologyStatements.curveGenus s = 0

/-- Actual H^1 of a proper complex curve is finite dimensional.
[source] Stacks02O3; AxiomStacksF56a316
[locator] Stacks Lemma 30.19.2; Curves/GenusCurve/Basic.lean.
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] This explicitly justifies use of finrank for the arithmetic genus.
-/
def prestableCohomologyFiniteStatement {C : Scheme.{0}} (s : C ⟶ complexBase)
    (_h : IsGenusZeroPrestableCurve s) (i : ℕ) : Prop :=
  Module.Finite ℂ (PrzyjalkowskiSheafCohomologyStatements.structureModuleCohomology s i)

/-- Stability is independent of which of the two actual H^1 constructions is used.
[source] Mathlib401d; AxiomStacksF56a316
[locator] SheafCohomology.Basic; Curves/GenusCurve/Basic.lean.
[relation] well_definedness_comparison
[status] statement; proposition defined, no proof supplied.
[scope] A comparison target for actual vanishing, without reducing infinite-dimensional spaces to finrank zero.
-/
def genusZeroCohomologyComparisonStatement {C : Scheme.{0}} (s : C ⟶ complexBase) : Prop :=
  Subsingleton (PrzyjalkowskiSheafCohomologyStatements.structureModuleCohomology s 1) ↔
    Subsingleton (structureSheafCohomology C 1)

end Toric.PrzyjalkowskiStableMapStatements
