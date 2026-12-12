module
public import Toric.PrzyjalkowskiTameStatements
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# The classical embedded del Pezzo definition

Definition 4.1 is represented by an actual saturated homogeneous prime ideal,
its reduced closed subscheme of projective space, the graded coordinate-ring
Hilbert function, and the degree-one sections computed by homogeneous
localization. Non-conicality is a concrete condition on the affine cone.
The distinction from the abstract anticanonical definition 4.2 is retained.
No singularity classification or assertion that all such surfaces are smooth
is incorporated into this definition. The localization criterion for linear
normality is the standard degree-one restriction-surjectivity formulation;
the article describes its equivalent projective-projection formulation.
-/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Toric.PrzyjalkowskiEmbeddedDelPezzoStatements
open PrzyjalkowskiTameStatements
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Classical.propDecidable

/-- Homogeneous coordinate polynomial ring.
[source] Przyjalkowski2018v2; Stacks01MM
[locator] Definition 4.1; Stacks 01MM, degree-one localized sections of O(1).
[relation] classical_projective_coordinate_construction
[status] definition
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
abbrev HomogeneousCoordinateRing (N : ℕ) := MvPolynomial (Fin (N+1)) ℂ

/-- A saturated homogeneous prime defining a nonempty integral projective variety.
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definition 4.1; Mathlib ProjectiveSpectrum.vanishingIdeal and zeroLocus.
[relation] classical_projective_coordinate_construction
[status] definition
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
structure IntegralProjectivePresentation (N : ℕ) where
  ideal : HomogeneousIdeal (projectiveSpaceGrading N)
  prime : ideal.toIdeal.IsPrime
  saturated : ProjectiveSpectrum.vanishingIdeal
    (ProjectiveSpectrum.zeroLocus (projectiveSpaceGrading N) (ideal : Set (HomogeneousCoordinateRing N))) = ideal
  nonempty : (ProjectiveSpectrum.zeroLocus (projectiveSpaceGrading N)
    (ideal : Set (HomogeneousCoordinateRing N))).Nonempty

/-- The supplied primality property activates the actual quotient-domain instance.
[source] Mathlib401d
[locator] Ideal.Quotient.isDomain; ProjectiveSpectrum homogeneous prime ideals.
[relation] classical_projective_coordinate_construction
[status] proved; elementary instance proof
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
instance presentationIdealIsPrime {N : ℕ} (P : IntegralProjectivePresentation N) :
    P.ideal.toIdeal.IsPrime := P.prime

/-- Actual homogeneous coordinate quotient.
[source] Przyjalkowski2018v2; Stacks01MM
[locator] Definition 4.1; Stacks 01MM, degree-one localized sections of O(1).
[relation] classical_projective_coordinate_construction
[status] definition
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
abbrev CoordinateQuotient {N : ℕ} (P : IntegralProjectivePresentation N) :=
  HomogeneousCoordinateRing N ⧸ P.ideal.toIdeal

/-- Actual fraction field of the homogeneous coordinate ring.
[source] Stacks01MM; Mathlib401d
[locator] Homogeneous localization inside the fraction field of an integral graded ring.
[relation] classical_projective_coordinate_construction
[status] definition
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
abbrev HomogeneousFractionField {N : ℕ} (P : IntegralProjectivePresentation N) :=
  FractionRing (CoordinateQuotient P)

/-- The polynomial-to-quotient map.
[source] Przyjalkowski2018v2; Stacks01MM
[locator] Definition 4.1; Stacks 01MM, degree-one localized sections of O(1).
[relation] classical_projective_coordinate_construction
[status] definition
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def coordinateQuotientMap {N : ℕ} (P : IntegralProjectivePresentation N) :
    HomogeneousCoordinateRing N →ₐ[ℂ] CoordinateQuotient P :=
  Ideal.Quotient.mkₐ ℂ P.ideal.toIdeal

/-- The actual closed subset of projective space cut out by the ideal.
[source] Mathlib401d; Stacks01MM
[locator] ProjectiveSpectrum.isClosed_zeroLocus; reduced induced closed subscheme.
[relation] classical_projective_coordinate_construction
[status] definition
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def projectiveClosedSet {N : ℕ} (P : IntegralProjectivePresentation N) :
    TopologicalSpace.Closeds (complexProjectiveSpace N) :=
  ⟨ProjectiveSpectrum.zeroLocus (projectiveSpaceGrading N)
    (P.ideal : Set (HomogeneousCoordinateRing N)),
    ProjectiveSpectrum.isClosed_zeroLocus (projectiveSpaceGrading N) _⟩

/-- The actual reduced ideal sheaf of that closed subset.
[source] Mathlib401d
[locator] Scheme.IdealSheafData.vanishingIdeal.
[relation] classical_projective_coordinate_construction
[status] definition
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def projectiveIdealSheaf {N : ℕ} (P : IntegralProjectivePresentation N) :
    (complexProjectiveSpace N).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (projectiveClosedSet P)

/-- Actual embedded projective scheme.
[source] Mathlib401d
[locator] Scheme.IdealSheafData.subscheme.
[relation] classical_projective_coordinate_construction
[status] definition
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def embeddedProjectiveScheme {N : ℕ} (P : IntegralProjectivePresentation N) : Scheme.{0} :=
  (projectiveIdealSheaf P).subscheme

/-- Actual inclusion in projective space.
[source] Mathlib401d
[locator] Scheme.IdealSheafData.subschemeι.
[relation] classical_projective_coordinate_construction
[status] definition
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def projectiveInclusion {N : ℕ} (P : IntegralProjectivePresentation N) :
    embeddedProjectiveScheme P ⟶ complexProjectiveSpace N :=
  (projectiveIdealSheaf P).subschemeι

/-- Actual complex structure morphism.
[source] Mathlib401d; ToricLocal20261125
[locator] Actual inclusion followed by the Proj coefficient structure morphism.
[relation] classical_projective_coordinate_construction
[status] definition
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def embeddedStructureMap {N : ℕ} (P : IntegralProjectivePresentation N) :
    embeddedProjectiveScheme P ⟶ Spec (CommRingCat.of ℂ) :=
  projectiveInclusion P ≫ projectiveSpaceStructureMap N

/-- The degree-m subspace of the actual quotient ring.
[source] Stacks08AD; Stacks08AE; Mathlib401d
[locator] Graded Hilbert function; Stacks Definition 33.35.15 and Lemma 33.35.16.
[relation] classical_projective_coordinate_construction
[status] definition
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def homogeneousCoordinatePiece {N : ℕ} (P : IntegralProjectivePresentation N) (m : ℕ) :
    Submodule ℂ (CoordinateQuotient P) :=
  (MvPolynomial.homogeneousSubmodule (Fin (N+1)) ℂ m).map
    (coordinateQuotientMap P).toLinearMap

/-- The actual graded Hilbert function.
[source] Stacks08AD; Stacks08AE
[locator] Hilbert polynomial through eventual homogeneous-coordinate dimensions.
[relation] classical_projective_coordinate_construction
[status] definition
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def gradedHilbertFunction {N : ℕ} (P : IntegralProjectivePresentation N) (m : ℕ) : ℕ :=
  Module.finrank ℂ (homogeneousCoordinatePiece P m)

/-- A polynomial is the Hilbert polynomial if it eventually equals the actual Hilbert function.
[source] Stacks08AD; Stacks08AE
[locator] Definition 33.35.15 and eventual section-dimension comparison, Lemma 33.35.16.
[relation] classical_projective_coordinate_construction
[status] definition
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def IsCoordinateHilbertPolynomial {N : ℕ} (P : IntegralProjectivePresentation N)
    (Q : Polynomial ℚ) : Prop :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀, Q.eval (m : ℚ) = (gradedHilbertFunction P m : ℚ)

/-- Degree of an embedded surface via the quadratic leading Hilbert coefficient.
[source] Przyjalkowski2018v2; Stacks0BEL
[locator] Definition 4.1; Stacks Definition 33.45.10, degree equals 2! times the leading surface Hilbert coefficient.
[relation] classical_projective_coordinate_construction
[status] definition
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def HasEmbeddedSurfaceDegree {N : ℕ} (P : IntegralProjectivePresentation N) (d : ℕ) : Prop :=
  ∃ Q : Polynomial ℚ, IsCoordinateHilbertPolynomial P Q ∧
    Q.natDegree = 2 ∧ Q.coeff 2 = (d : ℚ)/2

/-- Nondegeneracy means that no nonzero degree-one form vanishes.
[source] Przyjalkowski2018v2; Stacks01MM
[locator] Definition 4.1; Stacks 01MM, degree-one localized sections of O(1).
[relation] classical_projective_coordinate_construction
[status] definition
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def IsNondegenerate {N : ℕ} (P : IntegralProjectivePresentation N) : Prop :=
  ∀ p : HomogeneousCoordinateRing N, p.IsHomogeneous 1 → p ∈ P.ideal → p = 0

/-- An explicit degree-one section on the nonempty standard chart D+(X_j).
[source] Przyjalkowski2018v2; Stacks01MM
[locator] Definition 4.1; Stacks 01MM, degree-one localized sections of O(1).
[relation] classical_projective_coordinate_construction
[status] definition
[scope] Used only when X_j is nonzero modulo the prime ideal. The numerator has degree m+1 and the denominator degree m; this is the degree-one homogeneous localization.
-/
def IsDegreeOneSectionOnChart {N : ℕ} (P : IntegralProjectivePresentation N)
    (j : Fin (N+1)) (q : HomogeneousFractionField P) : Prop :=
  ∃ m : ℕ, ∃ p : HomogeneousCoordinateRing N, p.IsHomogeneous (m+1) ∧
    q = algebraMap (CoordinateQuotient P) (HomogeneousFractionField P) (coordinateQuotientMap P p) /
      algebraMap (CoordinateQuotient P) (HomogeneousFractionField P)
        (coordinateQuotientMap P (MvPolynomial.X j)) ^ m

/-- Actual degree-one global sections as the intersection of the standard-chart localizations.
[source] Przyjalkowski2018v2; Stacks01MM
[locator] Definition 4.1; Stacks 01MM, degree-one localized sections of O(1).
[relation] classical_projective_coordinate_construction
[status] definition
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def IsGlobalDegreeOneSection {N : ℕ} (P : IntegralProjectivePresentation N)
    (q : HomogeneousFractionField P) : Prop :=
  ∀ j : Fin (N+1), MvPolynomial.X j ∉ P.ideal → IsDegreeOneSectionOnChart P j q

/-- The explicit linear span of the localized degree-one section set.
[source] Przyjalkowski2018v2; Stacks01MM
[locator] Definition 4.1; Stacks 01MM, degree-one localized sections of O(1).
[relation] classical_projective_coordinate_construction
[status] definition
[scope] Closure and equality of this span with the localization predicate are separately stated below, avoiding an unproved constructor obligation.
-/
def globalDegreeOneSectionSpace {N : ℕ} (P : IntegralProjectivePresentation N) :
    Submodule ℂ (HomogeneousFractionField P) :=
  Submodule.span ℂ {q | IsGlobalDegreeOneSection P q}

/-- Linear normality: every degree-one localized global section comes from a linear form.
[source] Przyjalkowski2018v2; Stacks01MM
[locator] Definition 4.1; Stacks 01MM, degree-one localized sections of O(1).
[relation] classical_projective_coordinate_construction
[status] definition
[scope] The standard degree-one restriction-surjectivity characterization. The article phrases linear normality as absence of an isomorphic linear projection from P^(N+1).
-/
def IsLinearlyNormal {N : ℕ} (P : IntegralProjectivePresentation N) : Prop :=
  ∀ q : HomogeneousFractionField P, IsGlobalDegreeOneSection P q →
    ∃ p : HomogeneousCoordinateRing N, p.IsHomogeneous 1 ∧
      q = algebraMap (CoordinateQuotient P) (HomogeneousFractionField P) (coordinateQuotientMap P p)

/-- The actual complex affine cone cut out by the homogeneous ideal.
[source] Przyjalkowski2018v2; Stacks01MM
[locator] Definition 4.1, exclusion of projective cones; homogeneous affine-cone equations.
[relation] classical_projective_coordinate_construction
[status] definition
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def affineConePoints {N : ℕ} (P : IntegralProjectivePresentation N) : Set (Fin (N+1) → ℂ) :=
  {x | ∀ p : HomogeneousCoordinateRing N, p ∈ P.ideal → MvPolynomial.eval x p = 0}

/-- A projective cone has a nonzero vertex direction along which its affine cone is translation invariant.
[source] Przyjalkowski2018v2; Stacks01MM
[locator] Definition 4.1, exclusion of cones; explicit affine-cone equivalent criterion.
[relation] classical_projective_coordinate_construction
[status] definition
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def IsProjectiveCone {N : ℕ} (P : IntegralProjectivePresentation N) : Prop :=
  ∃ v : Fin (N+1) → ℂ, v ≠ 0 ∧ v ∈ affineConePoints P ∧
    ∀ x ∈ affineConePoints P, ∀ t : ℂ, x + t • v ∈ affineConePoints P

/-- Classical del Pezzo surfaces embedded in P^d with degree d.
[source] Przyjalkowski2018v2; Stacks01MM
[locator] Definition 4.1 [dP87].
[relation] classical_projective_coordinate_construction
[status] definition
[scope] Actual degree d surface in P^d; includes irreducibility/reducedness, actual dimension, nondegeneracy, linear normality, and exclusion of cones. No smoothness or anticanonical replacement is made.
-/
def IsClassicalEmbeddedDelPezzo {d : ℕ} (P : IntegralProjectivePresentation d) : Prop :=
  IsIntegral (embeddedProjectiveScheme P) ∧
  topologicalKrullDim (embeddedProjectiveScheme P) = 2 ∧
  IsNondegenerate P ∧ IsLinearlyNormal P ∧ HasEmbeddedSurfaceDegree P d ∧
  ¬ IsProjectiveCone P

/-- The homogeneous prime presentation produces an integral closed subscheme.
[source] Mathlib401d; Stacks01MM
[locator] Reduced closed subscheme of the irreducible homogeneous prime zero locus.
[relation] classical_projective_coordinate_construction
[status] statement; proposition defined, no proof supplied
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def embeddedIntegralityStatement {N : ℕ} (P : IntegralProjectivePresentation N) : Prop :=
  IsIntegral (embeddedProjectiveScheme P) ∧ IsClosedImmersion (projectiveInclusion P)

/-- The constructed projective subscheme is proper over C.
[source] Stacks01W0; Mathlib401d
[locator] Projective space is proper; closed immersions and compositions preserve properness.
[relation] classical_projective_coordinate_construction
[status] statement; proposition defined, no proof supplied
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def embeddedPropernessStatement {N : ℕ} (P : IntegralProjectivePresentation N) : Prop :=
  IsProper (embeddedStructureMap P)

/-- Every homogeneous coordinate piece is finite dimensional.
[source] Stacks08AD; Mathlib401d
[locator] Each degree has finitely many monomials; quotient images preserve finite dimension.
[relation] classical_projective_coordinate_construction
[status] statement; proposition defined, no proof supplied
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def homogeneousPieceFiniteStatement {N : ℕ} (P : IntegralProjectivePresentation N) (m : ℕ) : Prop :=
  FiniteDimensional ℂ (homogeneousCoordinatePiece P m)

/-- Existence and uniqueness of the actual coordinate Hilbert polynomial.
[source] Stacks00K1; Stacks08AD; Stacks08AE
[locator] Stacks Proposition 10.58.7; graded Hilbert polynomial theorem and comparison with eventual H^0.
[relation] classical_projective_coordinate_construction
[status] statement; proposition defined, no proof supplied
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def coordinateHilbertPolynomialExistenceStatement {N : ℕ} (P : IntegralProjectivePresentation N) : Prop :=
  ∃! Q : Polynomial ℚ, IsCoordinateHilbertPolynomial P Q

/-- The chart intersection of degree-one localizations is closed under linear combinations.
[source] Przyjalkowski2018v2; Stacks01MM
[locator] Definition 4.1; Stacks 01MM, degree-one localized sections of O(1).
[relation] classical_projective_coordinate_construction
[status] statement; proposition defined, no proof supplied
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def localizedSectionLinearClosureStatement {N : ℕ} (P : IntegralProjectivePresentation N) : Prop :=
  IsGlobalDegreeOneSection P 0 ∧
    (∀ q r, IsGlobalDegreeOneSection P q → IsGlobalDegreeOneSection P r →
      IsGlobalDegreeOneSection P (q+r)) ∧
    (∀ (c : ℂ) q, IsGlobalDegreeOneSection P q → IsGlobalDegreeOneSection P (c • q))

/-- The span used above is exactly the explicit localized global-section set.
[source] Przyjalkowski2018v2; Stacks01MM
[locator] Definition 4.1; Stacks 01MM, degree-one localized sections of O(1).
[relation] classical_projective_coordinate_construction
[status] statement; proposition defined, no proof supplied
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def localizedSectionSpanComparisonStatement {N : ℕ} (P : IntegralProjectivePresentation N) : Prop :=
  ∀ q : HomogeneousFractionField P, q ∈ globalDegreeOneSectionSpace P ↔ IsGlobalDegreeOneSection P q

/-- Properness makes the actual degree-one global-section space finite dimensional.
[source] Stacks01MM; Stacks02O3
[locator] O(1) is coherent on the actual projective scheme; finite-dimensional proper cohomology.
[relation] classical_projective_coordinate_construction
[status] statement; proposition defined, no proof supplied
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def degreeOneSectionFiniteStatement {N : ℕ} (P : IntegralProjectivePresentation N) : Prop :=
  FiniteDimensional ℂ (globalDegreeOneSectionSpace P)

/-- Nondegeneracy can be checked on the degree-one coordinate piece.
[source] Przyjalkowski2018v2; Stacks01MM
[locator] Definition 4.1; Stacks 01MM, degree-one localized sections of O(1).
[relation] classical_projective_coordinate_construction
[status] statement; proposition defined, no proof supplied
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def nondegenerateDimensionStatement {N : ℕ} (P : IntegralProjectivePresentation N) : Prop :=
  IsNondegenerate P ↔ Module.finrank ℂ (homogeneousCoordinatePiece P 1) = N+1

/-- Linear normality on a nondegenerate variety equals the expected dimension of actual sections.
[source] Przyjalkowski2018v2; Stacks01MM
[locator] Definition 4.1; Stacks 01MM, degree-one localized sections of O(1).
[relation] classical_projective_coordinate_construction
[status] statement; proposition defined, no proof supplied
[scope] Actual homogeneous ideal and its coordinate-ring constructions; no numerical degree or linearly-normal flag is supplied as data.
-/
def linearlyNormalDimensionStatement {N : ℕ} (P : IntegralProjectivePresentation N) : Prop :=
  IsNondegenerate P → (IsLinearlyNormal P ↔ Module.finrank ℂ (globalDegreeOneSectionSpace P) = N+1)

end Toric.PrzyjalkowskiEmbeddedDelPezzoStatements
