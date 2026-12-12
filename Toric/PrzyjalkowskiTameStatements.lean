module
public import Toric.PrzyjalkowskiLogCompactificationStatements
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# Algebraic Landau--Ginzburg models and tame compactifications

Definitions 6.1 and 6.3 use actual complex schemes, morphisms, critical closed
subschemes, ideal sheaves and normal-crossings coordinates.  Properness of the
critical subscheme is the algebraic interpretation of compactness over C.
Normal crossings is expressed etale locally by the squarefree equation
x1 ... xr = 0, and is not replaced by a Boolean certificate or arbitrary set.
The horizontal divisors are distinct smooth integral closed subschemes with
flat maps to P1; the vertical divisor is the full scheme-theoretic pole fiber.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.PrzyjalkowskiTameStatements

open PrzyjalkowskiGeometryStatements PrzyjalkowskiLogCompactificationStatements
open ProjectiveLineGeometryStatements ProjectiveLineCoordinateStatements
open GlobalDifferentialStatements
attribute [local instance] MvPolynomial.gradedAlgebra

/--
[source] Stacks01ND; Mathlib401d
[locator] Definition 27.13.2; MvPolynomial.homogeneousSubmodule
[relation] The standard grading used to construct projective N-space.
[status] definition
[scope] N+1 homogeneous variables over C.
-/
abbrev projectiveSpaceGrading (N : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ

/--
[source] Stacks01ND; Mathlib401d
[locator] Definition 27.13.2; AlgebraicGeometry.Proj
[relation] Actual projective N-space as a Proj scheme.
[status] definition
[scope] No abstract projective-space type is supplied as a parameter.
-/
def complexProjectiveSpace (N : ℕ) : Scheme.{0} := Proj (projectiveSpaceGrading N)

/--
[source] Mathlib401d
[locator] MvPolynomial.isHomogeneous_C; homogeneous degree zero
[relation] Actual coefficient homomorphism to the degree-zero ring.
[status] definition
[scope] Ring laws are elementary construction proofs.
-/
def projectiveConstantMap (N : ℕ) : ℂ →+* projectiveSpaceGrading N 0 where
  toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin (N + 1)) c⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (MvPolynomial.C : ℂ →+* MvPolynomial (Fin (N + 1)) ℂ)
  map_mul' a b := by
    apply Subtype.ext
    exact map_mul (MvPolynomial.C : ℂ →+* MvPolynomial (Fin (N + 1)) ℂ) a b
  map_zero' := by
    apply Subtype.ext
    exact map_zero (MvPolynomial.C : ℂ →+* MvPolynomial (Fin (N + 1)) ℂ)
  map_add' a b := by
    apply Subtype.ext
    exact map_add (MvPolynomial.C : ℂ →+* MvPolynomial (Fin (N + 1)) ℂ) a b

/--
[source] Mathlib401d; Stacks01ND
[locator] Proj.toSpecZero; Definition 27.13.2
[relation] Structural morphism of actual projective space.
[status] definition
[scope] Composite with the specified degree-zero coefficient map.
-/
def projectiveSpaceStructureMap (N : ℕ) :
    complexProjectiveSpace N ⟶ Spec (CommRingCat.of ℂ) :=
  Proj.toSpecZero (projectiveSpaceGrading N) ≫
    Spec.map (CommRingCat.ofHom (projectiveConstantMap N))

/--
[source] Stacks04L0
[locator] Section 33.26, projective varieties
[relation] Projectivity over C witnessed by an actual closed immersion in projective space.
[status] definition
[scope] The immersion commutes with the specified coefficient structure map.
-/
def IsProjectiveOverComplex {Z : Scheme.{0}} (s : Z ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  ∃ N : ℕ, ∃ i : Z ⟶ complexProjectiveSpace N,
    IsClosedImmersion i ∧ i ≫ projectiveSpaceStructureMap N = s

/--
[source] Stacks01VV; Stacks04L0
[locator] Section 29.41; Section 33.26
[relation] Quasi-projectivity by an actual quasi-compact immersion in projective space.
[status] definition
[scope] Includes finite type through quasi-compactness of the immersion.
-/
def IsQuasiProjectiveOverComplex {Z : Scheme.{0}} (s : Z ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  ∃ N : ℕ, ∃ i : Z ⟶ complexProjectiveSpace N,
    IsImmersion i ∧ QuasiCompact i ∧ i ≫ projectiveSpaceStructureMap N = s

/--
[source] Stacks01ND; Mathlib401d
[locator] Standard affine charts; AlgebraicGeometry.Spec
[relation] Actual affine n-space for normal-crossings coordinates.
[status] definition
[scope] Fixed ordered coordinates indexed by Fin n.
-/
abbrev coordinateAffineSpace (n : ℕ) : Scheme.{0} :=
  Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ))

/--
[source] Mathlib401d
[locator] AlgebraicGeometry.Spec.map; MvPolynomial algebraMap
[relation] Structural map of affine coordinate space.
[status] definition
[scope] Actual map over C.
-/
def coordinateAffineStructureMap (n : ℕ) :
    coordinateAffineSpace n ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ)))

/--
[source] Stacks0CBN; Stacks0BI9
[locator] Section 41.21; Definition 41.21.1
[relation] Squarefree coordinate equation for a local normal-crossings divisor.
[status] definition
[scope] r=0 gives the unit equation and hence the empty divisor.
-/
def coordinateBoundaryEquation (n r : ℕ) (hr : r ≤ n) : MvPolynomial (Fin n) ℂ :=
  ∏ i : Fin r, MvPolynomial.X ⟨i.val, lt_of_lt_of_le i.isLt hr⟩

/--
[source] Stacks0CBN; Mathlib401d
[locator] Section 41.21; Ideal.span
[relation] Principal ideal of the squarefree coordinate equation.
[status] definition
[scope] Each of the first r coordinates occurs exactly once.
-/
def coordinateBoundaryRingIdeal (n r : ℕ) (hr : r ≤ n) :
    Ideal (MvPolynomial (Fin n) ℂ) :=
  Ideal.span {coordinateBoundaryEquation n r hr}

/--
[source] Stacks0CBN; Mathlib401d
[locator] Section 41.21; Scheme.Hom.ker
[relation] Actual ideal-sheaf data of the coordinate divisor.
[status] definition
[scope] Constructed as the kernel of Spec of the quotient map.
-/
def coordinateBoundaryIdeal (n r : ℕ) (hr : r ≤ n) :
    (coordinateAffineSpace n).IdealSheafData :=
  (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (coordinateBoundaryRingIdeal n r hr)))).ker

/--
[source] Stacks0BSF; Stacks0CBN
[locator] Definition 41.21.4; Section 41.21
[relation] Normal crossings through actual etale neighborhoods and squarefree coordinate ideals.
[status] definition
[scope] This is normal crossings, allowing etale local branch splitting, not global simple normal crossings.
-/
def IsNormalCrossingsBoundary {Z : Scheme.{0}}
    (s : Z ⟶ Spec (CommRingCat.of ℂ)) (n : ℕ) (I : Z.IdealSheafData) : Prop :=
  ∀ z : Z, ∃ U : Scheme.{0}, ∃ u : U, ∃ p : U ⟶ Z,
    ∃ x : U ⟶ coordinateAffineSpace n,
      Etale p ∧ p u = z ∧ Etale x ∧
      x ≫ coordinateAffineStructureMap n = p ≫ s ∧
      ∃ r : ℕ, ∃ hr : r ≤ n, I.comap p = (coordinateBoundaryIdeal n r hr).comap x

/--
[source] Mathlib401d; Stacks01WQ
[locator] unitToPushforwardObjUnit; Section 31.14
[relation] Restriction O_Z to the pushforward of the actual closed subscheme defined by I.
[status] definition
[scope] Uses the canonical subscheme inclusion from IdealSheafData.
-/
def idealRestriction {Z : Scheme.{0}} (I : Z.IdealSheafData) :
    SheafOfModules.unit Z.ringCatSheaf ⟶
      (Scheme.Modules.pushforward I.subschemeι).obj (SheafOfModules.unit I.subscheme.ringCatSheaf) :=
  SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom

/--
[source] Stacks01WQ; Mathlib401d
[locator] Section 31.14; CategoryTheory.Limits.kernel
[relation] Actual module ideal sheaf associated to ideal-sheaf data.
[status] definition
[scope] Actual kernel, with no local freeness assumption.
-/
def idealModule {Z : Scheme.{0}} (I : Z.IdealSheafData) : Z.Modules :=
  kernel (idealRestriction I)

/--
[source] Mathlib401d
[locator] Scheme.Hom.isOpen_smoothLocus
[relation] The reduced critical closed subset is the complement of the smooth locus.
[status] definition
[scope] Finite presentation is explicit; smooth source and smooth curve target justify the critical interpretation.
-/
def criticalClosedSubset {Y B : Scheme.{0}} (w : Y ⟶ B)
    [LocallyOfFinitePresentation w] : TopologicalSpace.Closeds Y :=
  ⟨(w.smoothLocus : Set Y)ᶜ, w.smoothLocus.isOpen.isClosed_compl⟩

/--
[source] Mathlib401d
[locator] Scheme.IdealSheafData.vanishingIdeal
[relation] Canonical reduced ideal of the critical closed subset.
[status] definition
[scope] This captures the critical locus as a reduced closed subscheme, not a chosen support.
-/
def criticalIdeal {Y B : Scheme.{0}} (w : Y ⟶ B)
    [LocallyOfFinitePresentation w] : Y.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (criticalClosedSubset w)

/--
[source] Mathlib401d
[locator] Scheme.IdealSheafData.subscheme
[relation] Actual reduced critical subscheme.
[status] definition
[scope] Constructed from the critical ideal.
-/
def criticalScheme {Y B : Scheme.{0}} (w : Y ⟶ B)
    [LocallyOfFinitePresentation w] : Scheme.{0} :=
  (criticalIdeal w).subscheme

/--
[source] Mathlib401d
[locator] Scheme.IdealSheafData.subschemeι
[relation] Canonical closed immersion of the reduced critical subscheme.
[status] definition
[scope] Uses the canonical inclusion of the actual ideal subscheme.
-/
def criticalInclusion {Y B : Scheme.{0}} (w : Y ⟶ B)
    [LocallyOfFinitePresentation w] : criticalScheme w ⟶ Y :=
  (criticalIdeal w).subschemeι

/--
[source] Przyjalkowski2018v2
[locator] Definition 6.1
[relation] Algebraic LG condition with actual smooth quasi-projective space, canonical sheaf and critical scheme.
[status] definition
[scope] Compact critical locus is interpreted as proper over C; no Zariski compactness substitution.
-/
def IsLandauGinzburgModel {Y : Scheme.{0}} (s : Y ⟶ Spec (CommRingCat.of ℂ))
    (w : Y ⟶ affineLine ℂ) (n : ℕ) : Prop :=
  IsIntegral Y ∧ SmoothOfRelativeDimension n s ∧ IsQuasiProjectiveOverComplex s ∧
    w ≫ affineLineStructureMap ℂ = s ∧
    Nonempty (relativeFormsSheaf s n ≅ SheafOfModules.unit Y.ringCatSheaf) ∧
    ∃ h : LocallyOfFinitePresentation w,
      letI := h
      IsProper (criticalInclusion w ≫ s)

/--
[source] Przyjalkowski2018v2
[locator] Definition 6.3(ii), horizontal boundary components
[relation] Distinct smooth integral horizontal divisors with actual flat restricted morphisms.
[status] definition
[scope] All components avoid the nonsmooth locus of the compactified morphism.
-/
structure HorizontalBoundaryData (n : ℕ) {Z : Scheme.{0}}
    (s : Z ⟶ Spec (CommRingCat.of ℂ)) (w : Z ⟶ projectiveLineScheme) where
  count : ℕ
  component : Fin count → Scheme.{0}
  inclusion : ∀ i, component i ⟶ Z
  closed : ∀ i, IsClosedImmersion (inclusion i)
  integral : ∀ i, IsIntegral (component i)
  smooth : ∀ i, SmoothOfRelativeDimension (n - 1) (inclusion i ≫ s)
  horizontal : ∀ i, Flat (inclusion i ≫ w)
  distinct : Function.Injective (fun i => (inclusion i).ker)
  avoidsCritical : ∀ i, ∀ x : component i, (w.stalkMap (inclusion i x)).hom.FormallySmooth

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definition 6.3(ii); IdealSheafData infimum
[relation] Scheme union of the pole fiber with all horizontal components.
[status] definition
[scope] Intersects the actual ideal sheaves; retains scheme-theoretic multiplicities.
-/
def totalBoundaryIdeal (h₀ : chartPolynomialBijectiveStatement 0) {n : ℕ}
    {Z : Scheme.{0}} {s : Z ⟶ Spec (CommRingCat.of ℂ)}
    {w : Z ⟶ projectiveLineScheme} (H : HorizontalBoundaryData n s w) : Z.IdealSheafData :=
  (infinityFiberInclusion h₀ w).ker ⊓ ⨅ i, (H.inclusion i).ker

/--
[source] Przyjalkowski2018v2
[locator] Definition 6.3(i)--(iii)
[relation] Actual tame compactification with the full boundary anticanonical.
[status] definition
[scope] Normal crossings is imposed on the complete divisor, including horizontal components.
-/
structure TameCompactification (n : ℕ) (h₀ : chartPolynomialBijectiveStatement 0) where
  totalSpace : Scheme.{0}
  structureMap : totalSpace ⟶ Spec (CommRingCat.of ℂ)
  extension : totalSpace ⟶ projectiveLineScheme
  overComplex : extension ≫ projectiveLineStructureMap = structureMap
  integral : IsIntegral totalSpace
  smooth : SmoothOfRelativeDimension n structureMap
  projective : IsProjectiveOverComplex structureMap
  flat : Flat extension
  horizontal : HorizontalBoundaryData n structureMap extension
  normalCrossings : IsNormalCrossingsBoundary structureMap n (totalBoundaryIdeal h₀ horizontal)
  anticanonical : Nonempty
    (relativeFormsSheaf structureMap n ≅ idealModule (totalBoundaryIdeal h₀ horizontal))

/--
[source] Przyjalkowski2018v2
[locator] Definition 6.3(iv)
[relation] The actual open complement of the entire tame boundary.
[status] definition
[scope] Horizontal components as well as the pole divisor are removed.
-/
def tameOpen {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
    (C : TameCompactification n h₀) : C.totalSpace.Opens :=
  ⟨((totalBoundaryIdeal h₀ C.horizontal).support : Set C.totalSpace)ᶜ,
    (totalBoundaryIdeal h₀ C.horizontal).support.isClosed.isOpen_compl⟩

/--
[source] Przyjalkowski2018v2
[locator] Definition 6.3(iv)
[relation] Actual complex structure map of the open LG space.
[status] definition
[scope] Uses the canonical open immersion.
-/
def tameOpenStructureMap {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
    (C : TameCompactification n h₀) : (tameOpen C).toScheme ⟶ Spec (CommRingCat.of ℂ) :=
  (tameOpen C).ι ≫ C.structureMap

/--
[source] Przyjalkowski2018v2; Stacks01NG
[locator] Definition 6.3(iv); Lemma 27.13.3
[relation] Restriction of the potential factors uniquely through the finite chart.
[status] statement
[scope] A well-definedness target about the actual boundary complement.
-/
def tamePotentialFactorizationStatement {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
    (h₁ : chartPolynomialBijectiveStatement 1) (C : TameCompactification n h₀) : Prop :=
  ∃! w : (tameOpen C).toScheme ⟶ affineLine ℂ,
    w ≫ finiteChartInclusion h₁ = (tameOpen C).ι ≫ C.extension

/--
[source] Przyjalkowski2018v2
[locator] Definition 6.3(iv)
[relation] The unique actual affine-line morphism obtained from the factorization target.
[status] definition
[scope] Conditional construction; its required existence theorem remains named and visible.
-/
def tameOpenPotential {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
    {h₁ : chartPolynomialBijectiveStatement 1} (C : TameCompactification n h₀)
    (h : tamePotentialFactorizationStatement h₁ C) : (tameOpen C).toScheme ⟶ affineLine ℂ :=
  Classical.choose h.exists

/--
[source] Stacks0CBN
[locator] Section 41.21, squarefree local equations
[relation] A normal-crossings boundary is reduced.
[status] statement
[scope] Equality of actual radical ideal-sheaf data.
-/
def normalCrossingsReducedStatement {Z : Scheme.{0}}
    (s : Z ⟶ Spec (CommRingCat.of ℂ)) (n : ℕ) (I : Z.IdealSheafData) : Prop :=
  IsNormalCrossingsBoundary s n I → I.radical = I

/--
[source] Stacks0CBN; Stacks01WQ
[locator] Section 41.21; Section 31.14
[relation] Normal-crossings boundary ideals are locally rank-one module sheaves.
[status] statement
[scope] Neighborhood isomorphisms of the actual idealModule, not an abstract line bundle.
-/
def normalCrossingsIdealLocallyRankOneStatement {Z : Scheme.{0}}
    (s : Z ⟶ Spec (CommRingCat.of ℂ)) (n : ℕ) (I : Z.IdealSheafData) : Prop :=
  IsNormalCrossingsBoundary s n I →
    ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧
      Nonempty ((idealModule I).restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)

/--
[source] Mathlib401d
[locator] IdealSheafData.coe_support_vanishingIdeal; range_subschemeι
[relation] The constructed critical subscheme has precisely the nonsmooth underlying points.
[status] statement
[scope] Finite presentation and the actual stalk-map criterion remain explicit.
-/
def criticalSupportStatement {Y B : Scheme.{0}} (w : Y ⟶ B)
    [LocallyOfFinitePresentation w] : Prop :=
  Set.range (criticalInclusion w) = {y | ¬ (w.stalkMap y).hom.FormallySmooth}

/--
[source] Przyjalkowski2018v2
[locator] Definition 6.3(ii), reduced normal-crossings divisor and scheme-theoretic pole divisor
[relation] The full pole fiber of a tame compactification is reduced.
[status] statement
[scope] This is a consequence to prove; the fiber constructor itself keeps multiplicities.
-/
def tamePoleFiberReducedStatement {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
    (C : TameCompactification n h₀) : Prop :=
  IsReduced (infinityFiber h₀ C.extension)

/--
[source] Stacks01W0; Stacks04L0
[locator] Projective morphisms are proper; Section 33.26
[relation] The actual tame total space is proper over C.
[status] statement
[scope] Uses the explicit projective immersion definition.
-/
def tameTotalSpaceProperStatement {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
    (C : TameCompactification n h₀) : Prop :=
  IsProper C.structureMap

/--
[source] Przyjalkowski2018v2; Stacks01T0
[locator] Definitions 6.1 and 6.3; finite type morphisms between varieties
[relation] The compactified potential has finite presentation, needed to form the critical subscheme.
[status] statement
[scope] Explicit dependency of the critical-scheme construction.
-/
def tamePotentialFinitePresentationStatement {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
    (C : TameCompactification n h₀) : Prop :=
  LocallyOfFinitePresentation C.extension

/--
[source] Przyjalkowski2018v2
[locator] Definitions 6.1 and 6.3(iv)
[relation] The actual boundary complement with its restricted morphism is a Landau--Ginzburg model.
[status] statement
[scope] Includes properness of the critical subscheme and canonical triviality.
-/
def tameOpenLandauGinzburgStatement {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
    {h₁ : chartPolynomialBijectiveStatement 1} (C : TameCompactification n h₀)
    (h : tamePotentialFactorizationStatement h₁ C) : Prop :=
  0 < n → IsLandauGinzburgModel (tameOpenStructureMap C) (tameOpenPotential C h) n

end Toric.PrzyjalkowskiTameStatements
