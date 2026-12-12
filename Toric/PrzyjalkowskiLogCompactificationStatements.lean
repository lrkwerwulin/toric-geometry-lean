module
public import Toric.PrzyjalkowskiGeometryStatements
public import Toric.ProjectiveLineCoordinateStatements
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Actual log Calabi--Yau compactifications

The target projective line is the project's actual Proj scheme.  Its coordinate
chart isomorphisms remain conditional on the named, unproved bijectivity targets
of ProjectiveLineCoordinateStatements.  The infinity fiber is a scheme-theoretic
pullback.  Its ideal module is the kernel of O_Z -> i_* O_D, so multiplicities
are retained.  The anticanonical condition is an actual sheaf isomorphism.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.PrzyjalkowskiLogCompactificationStatements

open PrzyjalkowskiPeriodStatements PrzyjalkowskiGeometryStatements
open ProjectiveLineGeometryStatements ProjectiveLineCoordinateStatements
open GlobalDifferentialStatements
attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ}

/--
[source] Mathlib401d; ToricLocal20261125
[locator] Proj.toSpecZero; ProjectiveLineCoordinateStatements.homogeneousConstant
[relation] Structure morphism of the actual projective line.
[status] definition
[scope] No analytic projectivization is used.
-/
def projectiveLineStructureMap : projectiveLineScheme ⟶ Spec (CommRingCat.of ℂ) :=
  Proj.toSpecZero projectiveLineGrading ≫
    Spec.map (CommRingCat.ofHom homogeneousConstant)

/--
[source] Stacks01NG; ToricLocal20261125
[locator] Lemma 27.13.3; chartSchemeIsoPolynomial
[relation] Open chart inclusion with coordinate X0/X1.
[status] definition
[scope] Explicit named coordinate bijectivity remains a proof obligation.
-/
def finiteChartInclusion (h₁ : chartPolynomialBijectiveStatement 1) :
    affineLine ℂ ⟶ projectiveLineScheme :=
  (chartSchemeIsoPolynomial 1 h₁).inv ≫ (standardSchemeChart 1).ι

/--
[source] Stacks01NG; ToricLocal20261125
[locator] Lemma 27.13.3; chartSchemeIsoPolynomial at chart zero
[relation] The point infinity is coordinate zero in X1/X0.
[status] definition
[scope] An actual Spec(C)-valued scheme point.
-/
def infinityPointMorphism (h₀ : chartPolynomialBijectiveStatement 0) :
    Spec (CommRingCat.of ℂ) ⟶ projectiveLineScheme :=
  affineLinePoint (0 : ℂ) ≫
    (chartSchemeIsoPolynomial 0 h₀).inv ≫ (standardSchemeChart 0).ι

/--
[source] Przyjalkowski2018v2; Stacks01JO
[locator] Definition 3.6; Definition 26.17.1
[relation] Scheme-theoretic fiber over the specified infinity point.
[status] definition
[scope] Retains vertical multiplicities; no reduction is taken.
-/
def infinityFiber (h₀ : chartPolynomialBijectiveStatement 0)
    {Z : Scheme.{0}} (w : Z ⟶ projectiveLineScheme) : Scheme.{0} :=
  pullback w (infinityPointMorphism h₀)

/--
[source] Stacks01JO
[locator] Definition 26.17.1, first projection
[relation] Actual inclusion of the infinity fiber.
[status] definition
[scope] Closed-immersion property is a separate target.
-/
def infinityFiberInclusion (h₀ : chartPolynomialBijectiveStatement 0)
    {Z : Scheme.{0}} (w : Z ⟶ projectiveLineScheme) : infinityFiber h₀ w ⟶ Z :=
  pullback.fst w (infinityPointMorphism h₀)

/--
[source] Mathlib401d; Stacks01WQ
[locator] SheafOfModules.unitToPushforwardObjUnit; Section 31.14
[relation] Actual restriction morphism O_Z to i_* O_D for the infinity fiber.
[status] definition
[scope] Constructed from the scheme morphism, not a supplied sheaf map.
-/
def infinityRestriction (h₀ : chartPolynomialBijectiveStatement 0)
    {Z : Scheme.{0}} (w : Z ⟶ projectiveLineScheme) :
    SheafOfModules.unit Z.ringCatSheaf ⟶
      (Scheme.Modules.pushforward (infinityFiberInclusion h₀ w)).obj
        (SheafOfModules.unit (infinityFiber h₀ w).ringCatSheaf) :=
  SheafOfModules.unitToPushforwardObjUnit (infinityFiberInclusion h₀ w).toRingCatSheafHom

/--
[source] Stacks01WQ; Mathlib401d
[locator] Section 31.14, ideal of an effective Cartier divisor; Limits.kernel
[relation] Actual ideal module sheaf of the scheme-theoretic infinity fiber.
[status] definition
[scope] Defined without assuming it is invertible; local rank one is a target.
-/
def infinityIdealSheaf (h₀ : chartPolynomialBijectiveStatement 0)
    {Z : Scheme.{0}} (w : Z ⟶ projectiveLineScheme) : Z.Modules :=
  kernel (infinityRestriction h₀ w)

/--
[source] Mathlib401d
[locator] CategoryTheory.Limits.kernel.ι
[relation] Canonical inclusion of the constructed kernel into O_Z.
[status] definition
[scope] No independent ideal inclusion is supplied as data.
-/
def infinityIdealInclusion (h₀ : chartPolynomialBijectiveStatement 0)
    {Z : Scheme.{0}} (w : Z ⟶ projectiveLineScheme) :
    infinityIdealSheaf h₀ w ⟶ SheafOfModules.unit Z.ringCatSheaf :=
  kernel.ι (infinityRestriction h₀ w)

/--
[source] Przyjalkowski2018v2
[locator] Definition 3.6
[relation] Proper total compactification of the Laurent family over P1.
[status] definition
[scope] A dense open torus with a specified extension and exact commuting diagram.
-/
structure ProjectiveLineCompactification (f : LaurentAlgebra ℂ n)
    (h₁ : chartPolynomialBijectiveStatement 1) where
  totalSpace : Scheme.{0}
  extension : totalSpace ⟶ projectiveLineScheme
  torusInclusion : laurentTorusScheme ℂ n ⟶ totalSpace
  isOpenImmersion : IsOpenImmersion torusInclusion
  dense : DenseRange torusInclusion
  commutes : torusInclusion ≫ extension =
    laurentPotentialMorphism f ≫ finiteChartInclusion h₁
  proper : IsProper (extension ≫ projectiveLineStructureMap)

/--
[source] Mathlib401d
[locator] CategoryTheory.CategoryStruct.comp
[relation] Coefficient structure map of the compactification total space.
[status] definition
[scope] Actual composite through P1.
-/
def logCompactificationStructureMap {f : LaurentAlgebra ℂ n}
    {h₁ : chartPolynomialBijectiveStatement 1} (C : ProjectiveLineCompactification f h₁) :
    C.totalSpace ⟶ Spec (CommRingCat.of ℂ) :=
  C.extension ≫ projectiveLineStructureMap

/--
[source] Przyjalkowski2018v2; Stacks01WQ
[locator] Definition 3.6; Section 31.14
[relation] K_Z = -D_infinity encoded by an isomorphism of actual module sheaves.
[status] definition
[scope] Smooth integral total space; no reducedness or normal-crossings assumption.
-/
def IsLogCalabiYauCompactification (h₀ : chartPolynomialBijectiveStatement 0)
    {f : LaurentAlgebra ℂ n} {h₁ : chartPolynomialBijectiveStatement 1}
    (C : ProjectiveLineCompactification f h₁) : Prop :=
  IsIntegral C.totalSpace ∧
    SmoothOfRelativeDimension n (logCompactificationStructureMap C) ∧
    Nonempty (relativeFormsSheaf (logCompactificationStructureMap C) n ≅
      infinityIdealSheaf h₀ C.extension)

/--
[source] Przyjalkowski2018v2
[locator] Definition 3.6
[relation] Existential log Calabi--Yau compactification predicate.
[status] definition
[scope] Includes the actual total space, extension, torus and canonical identification.
-/
def HasLogCalabiYauCompactification (f : LaurentAlgebra ℂ n)
    (h₀ : chartPolynomialBijectiveStatement 0) (h₁ : chartPolynomialBijectiveStatement 1) : Prop :=
  ∃ C : ProjectiveLineCompactification f h₁, IsLogCalabiYauCompactification h₀ C

/--
[source] Stacks01NG
[locator] Lemma 27.13.3
[relation] Well-definedness of the specified affine chart as an open immersion.
[status] statement
[scope] Target about the actual constructed map.
-/
def finiteChartOpenImmersionStatement (h₁ : chartPolynomialBijectiveStatement 1) : Prop :=
  IsOpenImmersion (finiteChartInclusion h₁)

/--
[source] Stacks01NG
[locator] Lemma 27.13.3, coordinates on P1
[relation] Infinity is a closed rational point.
[status] statement
[scope] Target about the actual scheme point.
-/
def infinityPointClosedImmersionStatement (h₀ : chartPolynomialBijectiveStatement 0) : Prop :=
  IsClosedImmersion (infinityPointMorphism h₀)

/--
[source] Stacks01NG
[locator] Lemma 27.13.3, standard affine chart cover
[relation] The finite chart is exactly the complement of infinity.
[status] statement
[scope] Equality of subsets of the scheme's underlying topological space.
-/
def finiteChartComplementStatement (h₀ : chartPolynomialBijectiveStatement 0)
    (h₁ : chartPolynomialBijectiveStatement 1) : Prop :=
  Set.range (finiteChartInclusion h₁) = (Set.range (infinityPointMorphism h₀))ᶜ

/--
[source] Mathlib401d; Stacks01NG
[locator] Proj.toSpecZero; Lemma 27.13.3
[relation] The finite chart is a morphism over C.
[status] statement
[scope] Compatibility of the specified chart coordinate with structural maps.
-/
def finiteChartStructureStatement (h₁ : chartPolynomialBijectiveStatement 1) : Prop :=
  finiteChartInclusion h₁ ≫ projectiveLineStructureMap = affineLineStructureMap ℂ

/--
[source] Stacks01NG
[locator] Lemma 27.13.3, coefficient morphism on the infinity chart
[relation] Infinity is a section of the structure map.
[status] statement
[scope] Actual morphism equality over Spec(C).
-/
def infinityPointStructureStatement (h₀ : chartPolynomialBijectiveStatement 0) : Prop :=
  infinityPointMorphism h₀ ≫ projectiveLineStructureMap = 𝟙 _

/--
[source] Stacks01JO; Mathlib401d
[locator] Section 26.17; IsClosedImmersion base-change instance
[relation] A scheme-theoretic infinity fiber is closed in the total space.
[status] statement
[scope] Does not assume the extension is flat or smooth.
-/
def infinityFiberClosedImmersionStatement (h₀ : chartPolynomialBijectiveStatement 0)
    {Z : Scheme.{0}} (w : Z ⟶ projectiveLineScheme) : Prop :=
  IsClosedImmersion (infinityFiberInclusion h₀ w)

/--
[source] Mathlib401d
[locator] CategoryTheory.Limits.kernel universal property
[relation] The specified ideal and inclusion have the exact kernel property.
[status] statement
[scope] Factorization and uniqueness for arbitrary module sheaves.
-/
def infinityIdealKernelStatement (h₀ : chartPolynomialBijectiveStatement 0)
    {Z : Scheme.{0}} (w : Z ⟶ projectiveLineScheme) : Prop :=
  infinityIdealInclusion h₀ w ≫ infinityRestriction h₀ w = 0 ∧
    ∀ (M : Z.Modules) (a : M ⟶ SheafOfModules.unit Z.ringCatSheaf),
      a ≫ infinityRestriction h₀ w = 0 →
      ∃! b : M ⟶ infinityIdealSheaf h₀ w, b ≫ infinityIdealInclusion h₀ w = a

/--
[source] Stacks0B37; Stacks01WQ
[locator] Section 17.26, determinants; Section 31.14, effective Cartier ideals
[relation] Smooth top forms and the canonical identification give a rank-one infinity ideal.
[status] statement
[scope] Derives local rank one from the full log condition rather than assuming it.
-/
def logInfinityIdealLocallyRankOneStatement (h₀ : chartPolynomialBijectiveStatement 0)
    {f : LaurentAlgebra ℂ n} {h₁ : chartPolynomialBijectiveStatement 1}
    (C : ProjectiveLineCompactification f h₁) : Prop :=
  IsLogCalabiYauCompactification h₀ C →
    ∀ x : C.totalSpace, ∃ U : C.totalSpace.Opens, x ∈ U ∧ Nonempty
      ((infinityIdealSheaf h₀ C.extension).restrict U.ι ≅
        SheafOfModules.unit U.toScheme.ringCatSheaf)

/--
[source] Stacks01W0
[locator] Lemma 29.42.7
[relation] The compactified family is proper over P1.
[status] statement
[scope] Follows from properness of the total space and separatedness of P1.
-/
def logExtensionProperStatement {f : LaurentAlgebra ℂ n}
    {h₁ : chartPolynomialBijectiveStatement 1} (C : ProjectiveLineCompactification f h₁) : Prop :=
  IsProper C.extension

/--
[source] Stacks01JO
[locator] Definition 26.17.1, base change to the finite chart
[relation] Actual finite part of the compactification.
[status] definition
[scope] This is the complement of the infinity fiber once the chart target is discharged.
-/
def finitePart {f : LaurentAlgebra ℂ n} {h₁ : chartPolynomialBijectiveStatement 1}
    (C : ProjectiveLineCompactification f h₁) : Scheme.{0} :=
  pullback C.extension (finiteChartInclusion h₁)

/--
[source] Stacks01JO
[locator] Definition 26.17.1, second projection
[relation] Actual restriction of the compactified family to A1.
[status] definition
[scope] Domain is the actual categorical base change.
-/
def finitePartExtension {f : LaurentAlgebra ℂ n} {h₁ : chartPolynomialBijectiveStatement 1}
    (C : ProjectiveLineCompactification f h₁) : finitePart C ⟶ affineLine ℂ :=
  pullback.snd C.extension (finiteChartInclusion h₁)

/--
[source] Stacks01JO
[locator] Definition 26.17.1, universal property
[relation] The torus lifts canonically to the finite part using the commuting diagram.
[status] definition
[scope] The lift is constructed, not supplied as data.
-/
def finitePartTorusInclusion {f : LaurentAlgebra ℂ n}
    {h₁ : chartPolynomialBijectiveStatement 1} (C : ProjectiveLineCompactification f h₁) :
    laurentTorusScheme ℂ n ⟶ finitePart C :=
  pullback.lift C.torusInclusion (laurentPotentialMorphism f) C.commutes

/--
[source] Stacks01W0; Stacks01JO
[locator] Lemma 29.42.5; Section 26.17, open-immersion base change
[relation] The finite part has exactly the ordinary relative-compactification properties.
[status] statement
[scope] All data refer to the specified canonical pullback and torus lift.
-/
def finitePartRelativeCompactificationStatement {f : LaurentAlgebra ℂ n}
    {h₁ : chartPolynomialBijectiveStatement 1} (C : ProjectiveLineCompactification f h₁) : Prop :=
  IsOpenImmersion (finitePartTorusInclusion C) ∧
    DenseRange (finitePartTorusInclusion C) ∧
    finitePartTorusInclusion C ≫ finitePartExtension C = laurentPotentialMorphism f ∧
    IsProper (finitePartExtension C)

/--
[source] Przyjalkowski2018v2; Stacks01JO
[locator] Definitions 3.5 and 3.6; pullback universal property
[relation] Conditional construction of the specified finite relative compactification.
[status] definition
[scope] Requires exactly the named well-definedness target and no hidden theorem.
-/
def finitePartRelativeCompactification {f : LaurentAlgebra ℂ n}
    {h₁ : chartPolynomialBijectiveStatement 1} (C : ProjectiveLineCompactification f h₁)
    (h : finitePartRelativeCompactificationStatement C) : RelativeCompactification f where
  totalSpace := finitePart C
  extension := finitePartExtension C
  torusInclusion := finitePartTorusInclusion C
  isOpenImmersion := h.1
  dense := h.2.1
  commutes := h.2.2.1
  proper := h.2.2.2

/--
[source] Przyjalkowski2018v2; Stacks01WQ
[locator] Definitions 3.5 and 3.6; restriction of an effective Cartier ideal off its support
[relation] Removing the infinity fiber trivializes the canonical sheaf.
[status] statement
[scope] Positive dimension is explicit; the actual finite-part construction is used.
-/
def logFinitePartCalabiYauStatement (h₀ : chartPolynomialBijectiveStatement 0)
    {f : LaurentAlgebra ℂ n} {h₁ : chartPolynomialBijectiveStatement 1}
    (C : ProjectiveLineCompactification f h₁)
    (h : finitePartRelativeCompactificationStatement C) : Prop :=
  0 < n → IsLogCalabiYauCompactification h₀ C →
    IsCalabiYauCompactification (finitePartRelativeCompactification C h)

end Toric.PrzyjalkowskiLogCompactificationStatements
