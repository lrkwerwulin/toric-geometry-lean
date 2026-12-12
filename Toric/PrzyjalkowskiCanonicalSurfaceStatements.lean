module
public import Toric.PrzyjalkowskiStableMapStatements
public import Toric.PrzyjalkowskiPositivityStatements
public import Toric.PrzyjalkowskiK3PicardStatements
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Canonical surface singularities and singular del Pezzo surfaces
Over C, canonical surface singularities are precisely Du Val singularities.
We use their actual completed local C-algebras from Reid's Table 1. The canonical
sheaf is the actual pushforward of top forms from the actual smooth locus.
Its local rank one, the existence of Cartier representatives and the crepant
resolution comparison are all separate stated obligations. Thus Definition 4.2
does not silently restrict to smooth surfaces and does not use a free predicate
called "canonical" or an assigned anticanonical degree.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Toric.PrzyjalkowskiCanonicalSurfaceStatements
open PrzyjalkowskiStableMapStatements PrzyjalkowskiPositivityStatements
open CartierDivisorStatements CartierSheafStatements CartierAmplenessStatements
open GlobalDifferentialStatements FanoPairStatements PrzyjalkowskiK3PicardStatements

/-- The ADE types with the genuine admissible index ranges.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Definition 4.2 and its preceding canonical/Du Val identification; Reid, Table 1 and Theorem 2.1.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] definition
[scope] Complex surfaces; completed local algebras and scheme morphisms are actual Lean objects.
-/
inductive DuValType where
  | A (n : ℕ) (positive : 1 ≤ n)
  | D (n : ℕ) (atLeastFour : 4 ≤ n)
  | E6
  | E7
  | E8

/-- The three-variable completed regular local algebra.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Reid, Table 1, equations in three local coordinates.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] definition
[scope] Complex surfaces; completed local algebras and scheme morphisms are actual Lean objects.
-/
abbrev FormalSurfaceAmbient := MvPowerSeries (Fin 3) ℂ

/-- The ADE equations as actual power series.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Reid, Table 1, printed p.5.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] definition
[scope] Complex surfaces; completed local algebras and scheme morphisms are actual Lean objects.
-/
def duValEquation : DuValType → FormalSurfaceAmbient
  | .A n _ => MvPowerSeries.X 0 ^ 2 + MvPowerSeries.X 1 ^ 2 + MvPowerSeries.X 2 ^ (n+1)
  | .D n _ => MvPowerSeries.X 0 ^ 2 + MvPowerSeries.X 1 ^ 2 * MvPowerSeries.X 2 +
      MvPowerSeries.X 2 ^ (n-1)
  | .E6 => MvPowerSeries.X 0 ^ 2 + MvPowerSeries.X 1 ^ 3 + MvPowerSeries.X 2 ^ 4
  | .E7 => MvPowerSeries.X 0 ^ 2 + MvPowerSeries.X 1 ^ 3 +
      MvPowerSeries.X 1 * MvPowerSeries.X 2 ^ 3
  | .E8 => MvPowerSeries.X 0 ^ 2 + MvPowerSeries.X 1 ^ 3 + MvPowerSeries.X 2 ^ 5

/-- The actual defining principal ideal of an ADE complete local algebra.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Definition 4.2 and its preceding canonical/Du Val identification; Reid, Table 1 and Theorem 2.1.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] definition
[scope] Complex surfaces; completed local algebras and scheme morphisms are actual Lean objects.
-/
def duValIdeal (t : DuValType) : Ideal FormalSurfaceAmbient :=
  Ideal.span {duValEquation t}

/-- The actual quotient C[[x,y,z]]/(ADE equation).
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Definition 4.2 and its preceding canonical/Du Val identification; Reid, Table 1 and Theorem 2.1.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] definition
[scope] Complex surfaces; completed local algebras and scheme morphisms are actual Lean objects.
-/
abbrev DuValCompleteRing (t : DuValType) := FormalSurfaceAmbient ⧸ duValIdeal t

/-- A Du Val point via an actual C-algebra isomorphism of completed local rings.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Definition 4.2 and its preceding canonical/Du Val identification; Reid, Table 1 and Theorem 2.1.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] definition
[scope] Used at closed points of finite-type complex surfaces, where the residue field is C. Abstract ring isomorphism is insufficient; C-algebra compatibility is required.
-/
def IsDuValPoint {X : Scheme.{0}} (s : X ⟶ complexBase) (x : X) : Prop :=
  letI : Algebra ℂ (X.presheaf.stalk x) := (complexStalkScalarMap s x).toAlgebra
  ∃ t : DuValType, Nonempty (CompletedLocalRing X x ≃ₐ[ℂ] DuValCompleteRing t)

/-- A surface with at worst Du Val singularities.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Definition 4.2 and its preceding canonical/Du Val identification; Reid, Table 1 and Theorem 2.1.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] definition
[scope] Complex surfaces; completed local algebras and scheme morphisms are actual Lean objects.
-/
def IsDuValSurface {X : Scheme.{0}} (s : X ⟶ complexBase) : Prop :=
  topologicalKrullDim X = 2 ∧ ∀ x : X, IsClosed ({x} : Set X) →
    (s.stalkMap x).hom.FormallySmooth ∨ IsDuValPoint s x

/-- Canonical surface singularities using the classified complex ADE characterization.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Definition 4.2 and its preceding canonical/Du Val identification; Reid, Table 1 and Theorem 2.1.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] definition
[scope] This is a stated choice of the equivalent ADE definition in characteristic zero, with normality explicit. The crepant-resolution equivalence below is a separate proposition; canonical is not conflated with Gorenstein alone.
-/
def IsCanonicalSurface {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ complexBase) [LocallyOfFinitePresentation s] : Prop :=
  IsDuValSurface s ∧ ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)

/-- The canonical module sheaf obtained by extension from the actual smooth locus.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Definition 4.2 and its preceding canonical/Du Val identification; Reid, Table 1 and Theorem 2.1.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] definition
[scope] On a normal finite-type surface this is the reflexive canonical sheaf. On arbitrary schemes this construction is still a module sheaf; its canonical interpretation and local freeness require the hypotheses in the targets below.
-/
def canonicalSurfaceSheaf {X : Scheme.{0}} (s : X ⟶ complexBase)
    [LocallyOfFinitePresentation s] : X.Modules :=
  (Scheme.Modules.pushforward s.smoothLocus.ι).obj
    (relativeFormsSheaf (s.smoothLocus.ι ≫ s) 2)

/-- An actual positive anticanonical Cartier representative on a singular surface.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Definition 4.2 and its preceding canonical/Du Val identification; Reid, Table 1 and Theorem 2.1.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] definition
[scope] Complex surfaces; completed local algebras and scheme morphisms are actual Lean objects.
-/
def IsSurfaceAnticanonicalDivisor {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ complexBase) [LocallyOfFinitePresentation s] (D : CartierDivisor X) : Prop :=
  Nonempty (cartierSheaf X (-D) ≅ canonicalSurfaceSheaf s)

/-- Definition 4.2, including actual canonical singularities.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Definition 4.2 and its preceding canonical/Du Val identification; Reid, Table 1 and Theorem 2.1.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] definition
[scope] Complex surfaces; completed local algebras and scheme morphisms are actual Lean objects.
-/
def IsDelPezzoSurface {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ complexBase) [LocallyOfFinitePresentation s] : Prop :=
  IsProper s ∧ IsCanonicalSurface s ∧ ∃ D : CartierDivisor X,
    IsSurfaceAnticanonicalDivisor s D ∧ CartierAffineBasisAmple X D

/-- The weak version with genuine nefness and asymptotic bigness.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Definition 4.2 and its preceding canonical/Du Val identification; Reid, Table 1 and Theorem 2.1.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] definition
[scope] Nefness uses all ample perturbations; bigness uses actual section growth. The existing projective positivity comparisons and projectivity of weak del Pezzo surfaces are explicit dependencies.
-/
def IsWeakDelPezzoSurface {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ complexBase) [LocallyOfFinitePresentation s] : Prop :=
  IsProper s ∧ IsCanonicalSurface s ∧ ∃ D : CartierDivisor X,
    IsSurfaceAnticanonicalDivisor s D ∧ IsNefCartier X D ∧ IsBigCartier X s 2 D

/-- The actual anticanonical degree from Euler intersection on the surface.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] After Definition 4.2: d=(-K_S)^2; surface Riemann–Roch second difference.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] definition
[scope] The integer is derived from actual cohomology of O(D), O(2D), O. Hilbert-polynomial comparison and representative independence are stated separately; d is not supplied as a numerical certificate.
-/
def HasDelPezzoDegree {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ complexBase) [LocallyOfFinitePresentation s] (d : ℕ) : Prop :=
  ∃ D : CartierDivisor X, IsSurfaceAnticanonicalDivisor s D ∧
    cartierSurfaceEulerCharacteristic X s (D+D) -
      2 * cartierSurfaceEulerCharacteristic X s D + cartierSurfaceEulerCharacteristic X s 0 = (d : ℤ)

/-- A resolution given by a proper map which is an isomorphism above a dense open.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Definition 4.2 and its preceding canonical/Du Val identification; Reid, Table 1 and Theorem 2.1.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] definition
[scope] Birationality belongs to this specific morphism f via an actual dense-open pullback isomorphism, rather than merely an unrelated birational equivalence of X and Y.
-/
def IsSurfaceResolution {X Y : Scheme.{0}}
    (s : X ⟶ complexBase) (f : Y ⟶ X) : Prop :=
  IsIntegral Y ∧ IsProper f ∧ SmoothOfRelativeDimension 2 (f ≫ s) ∧
    ∃ U : X.Opens, Dense (U : Set X) ∧ IsIso (pullback.snd f U.ι)

/-- A crepant surface resolution in terms of actual pullback canonical sheaves.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Definition 4.2 and its preceding canonical/Du Val identification; Reid, Table 1 and Theorem 2.1.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] definition
[scope] Complex surfaces; completed local algebras and scheme morphisms are actual Lean objects.
-/
def IsCrepantSurfaceResolution {X Y : Scheme.{0}}
    (s : X ⟶ complexBase) [LocallyOfFinitePresentation s] (f : Y ⟶ X) : Prop :=
  IsSurfaceResolution s f ∧ Nonempty
    ((Scheme.Modules.pullback f).obj (canonicalSurfaceSheaf s) ≅ relativeFormsSheaf (f ≫ s) 2)

/-- A locally free canonical sheaf and an actual crepant resolution.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Definition 4.2 and its preceding canonical/Du Val identification; Reid, Table 1 and Theorem 2.1.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] definition
[scope] Complex surfaces; completed local algebras and scheme morphisms are actual Lean objects.
-/
def HasCrepantSurfaceResolution {X : Scheme.{0}}
    (s : X ⟶ complexBase) [LocallyOfFinitePresentation s] : Prop :=
  (∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty
    ((canonicalSurfaceSheaf s).restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)) ∧
    ∃ Y : Scheme.{0}, ∃ f : Y ⟶ X, IsCrepantSurfaceResolution s f

/-- Normality follows from the actual excellent ADE completed local rings.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Definition 4.2 and its preceding canonical/Du Val identification; Reid, Table 1 and Theorem 2.1.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] statement
[scope] Complex surfaces; completed local algebras and scheme morphisms are actual Lean objects.
-/
def duValNormalStatement {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ complexBase) [LocallyOfFinitePresentation s] (_h : IsDuValSurface s) : Prop :=
  ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)

/-- The canonical sheaf is locally free of rank one at a Du Val surface.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Definition 4.2 and its preceding canonical/Du Val identification; Reid, Table 1 and Theorem 2.1.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] statement
[scope] Complex surfaces; completed local algebras and scheme morphisms are actual Lean objects.
-/
def duValCanonicalLocallyFreeStatement {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ complexBase) [LocallyOfFinitePresentation s] (_h : IsCanonicalSurface s) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty
    ((canonicalSurfaceSheaf s).restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)

/-- Existence of actual Cartier representatives for the anticanonical sheaf.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Definition 4.2 and its preceding canonical/Du Val identification; Reid, Table 1 and Theorem 2.1.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] statement
[scope] Complex surfaces; completed local algebras and scheme morphisms are actual Lean objects.
-/
def surfaceAnticanonicalExistsStatement {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ complexBase) [LocallyOfFinitePresentation s] (_h : IsCanonicalSurface s) : Prop :=
  ∃ D : CartierDivisor X, IsSurfaceAnticanonicalDivisor s D

/-- The ADE/crepant equivalence needed for the canonical-singularity interpretation.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Reid, Theorem 2.1(2), printed p.6; Stacks rational double point resolution.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] statement
[scope] The global existence assertion requires quasi-compactness; this hypothesis is explicitly included below. The formal-to-algebraic resolution comparison is not assumed proved.
-/
def duValCrepantEquivalenceStatement {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ complexBase) [LocallyOfFinitePresentation s]
    (_hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (_hd : topologicalKrullDim X = 2) (_hqc : QuasiCompact s) : Prop :=
  IsCanonicalSurface s ↔ HasCrepantSurfaceResolution s

/-- On a smooth surface the extension is the actual top differential sheaf.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Definition 4.2 and its preceding canonical/Du Val identification; Reid, Table 1 and Theorem 2.1.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] statement
[scope] Complex surfaces; completed local algebras and scheme morphisms are actual Lean objects.
-/
def smoothCanonicalSheafComparisonStatement {X : Scheme.{0}}
    (s : X ⟶ complexBase) [LocallyOfFinitePresentation s]
    (_hs : SmoothOfRelativeDimension 2 s) : Prop :=
  Nonempty (canonicalSurfaceSheaf s ≅ relativeFormsSheaf s 2)

/-- Comparison with the previously defined smooth del Pezzo specialization.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Definition 4.2 and its preceding canonical/Du Val identification; Reid, Table 1 and Theorem 2.1.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] statement
[scope] Complex surfaces; completed local algebras and scheme morphisms are actual Lean objects.
-/
def smoothDelPezzoComparisonStatement {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ complexBase) [LocallyOfFinitePresentation s]
    [SmoothOfRelativeDimension 2 s] : Prop :=
  IsDelPezzoSurface s ↔ IsSmoothDelPezzo X s

/-- Comparison with the smooth weak del Pezzo specialization.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Definition 4.2 and its preceding canonical/Du Val identification; Reid, Table 1 and Theorem 2.1.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] statement
[scope] Complex surfaces; completed local algebras and scheme morphisms are actual Lean objects.
-/
def smoothWeakDelPezzoComparisonStatement {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ complexBase) [LocallyOfFinitePresentation s]
    [SmoothOfRelativeDimension 2 s] : Prop :=
  IsWeakDelPezzoSurface s ↔ IsSmoothWeakDelPezzo X s

/-- Anticanonical representatives give the same actual surface degree.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Definition 4.2 and its preceding canonical/Du Val identification; Reid, Table 1 and Theorem 2.1.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] statement
[scope] Complex surfaces; completed local algebras and scheme morphisms are actual Lean objects.
-/
def surfaceAnticanonicalDegreeIndependentStatement {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ complexBase) [LocallyOfFinitePresentation s]
    (d e : ℕ) (_hd : HasDelPezzoDegree s d) (_he : HasDelPezzoDegree s e) : Prop := d=e

/-- The complete canonical del Pezzo degree range.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Remark 4.3 and the degree discussion following Definition 4.2.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] statement
[scope] Complex surfaces; completed local algebras and scheme morphisms are actual Lean objects.
-/
def canonicalDelPezzoDegreeRangeStatement {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ complexBase) [LocallyOfFinitePresentation s]
    (_h : IsWeakDelPezzoSurface s) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ 9 ∧ HasDelPezzoDegree s d

/-- The actual canonical surface singular set is finite for a complete surface.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Definition 4.2 and its preceding canonical/Du Val identification; Reid, Table 1 and Theorem 2.1.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] statement
[scope] Complex surfaces; completed local algebras and scheme morphisms are actual Lean objects.
-/
def canonicalSurfaceSingularSetFiniteStatement {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ complexBase) [LocallyOfFinitePresentation s]
    (_hp : IsProper s) (_h : IsCanonicalSurface s) : Prop :=
  Set.Finite {x : X | ¬ (s.stalkMap x).hom.FormallySmooth}

/-- All the ADE formal equations generate proper nonzero ideals.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Reid, Table 1; power-series order and constant coefficient.
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] statement
[scope] Complex surfaces; completed local algebras and scheme morphisms are actual Lean objects.
-/
def duValEquationProperStatement (t : DuValType) : Prop :=
  duValEquation t ≠ 0 ∧ duValIdeal t ≠ ⊤

/-- The actual ADE complete algebras have dimension two.
[source] Przyjalkowski2018v2; ReidDuVal; Stacks0BGB; Mathlib401d
[locator] Reid, Table 1; hypersurface dimension in C[[x,y,z]].
[relation] completed_local_algebra_and_canonical_sheaf_construction
[status] statement
[scope] Complex surfaces; completed local algebras and scheme morphisms are actual Lean objects.
-/
def duValCompleteDimensionStatement (t : DuValType) : Prop :=
  ringKrullDim (DuValCompleteRing t) = 2

end Toric.PrzyjalkowskiCanonicalSurfaceStatements
