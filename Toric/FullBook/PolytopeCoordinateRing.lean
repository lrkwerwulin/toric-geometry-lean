module

public import Toric.FullBook.CoxSectionRing
public import Toric.FullBook.PolytopeCoxMap

/-! # The specified map from projective coordinates into the Cox section ring -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric Toric.FanoMirrorStatements Toric.CLS.Chapter02
open Toric.CLS.Chapter02.Polytopes

namespace Toric.FullBook.PolytopeCoordinateRing

variable {n : ℕ} {P : Set (RealSpace n)} (A : PolytopeDivisors.Data P)
variable {s : ℕ} (L : Fin s ≃ LatticePoints P)

/-- [source] CLS2011 [locator] alpha=[D_P] in Theorem 5.4.8.
[relation] the actual coefficient class of the primitive facet divisor.
[status] construction [scope] the geometric class-group comparison remains the separately specified toric divisor bridge. -/
def degree : CoxRing.DegreeGroup A.rays :=
  ToricClassStatements.coefficientClassMap A.rays A.coefficients

/-- [source] CLS2011 [locator] direct sum in Theorem 5.4.8.
[relation] the actual external Cox section ring in the specified divisor degree.
[status] construction [scope] external integer degrees remain distinct. -/
abbrev SectionRing := CoxSectionRing.Ring A.rays (degree A)

/-- [source] CLS2011 [locator] X_(P intersect M) in Theorem 5.4.8.
[relation] the actual projective monomial closure of the complete lattice-point configuration.
[status] construction [scope] uses the existing projectivization and homogeneous-equation closure. -/
def variety : Set (ProjectivePoint s) :=
  ProjectiveToric.projectiveMonomialClosure (PolytopeCoxMap.configuration L)

/-- [source] CLS2011 [locator] I(X_P) before Theorem 5.4.8.
[relation] the actual homogeneous vanishing ideal of the specified projective variety.
[status] construction [scope] the ideal is not defined as the desired kernel. -/
def coordinateIdeal : Ideal (MvPolynomial (Fin s) ℂ) := projectiveVanishingIdeal (variety L)

/-- [source] CLS2011 [locator] C[X_P] before Theorem 5.4.8.
[relation] the actual projective homogeneous coordinate quotient ring.
[status] construction [scope] this is not the global-function ring of the projective variety. -/
abbrev CoordinateRing := HomogeneousCoordinateRing (variety L)

/-- [source] CLS2011 [locator] the natural inclusion in Theorem 5.4.8(b).
[relation] each projective coordinate maps to its prescribed P-monomial in external degree one.
[status] construction [scope] the polynomial and its integer degree are both fixed. -/
def generator (i : Fin s) : SectionRing A :=
  CoxSectionRing.component A.rays (degree A) 1
    ⟨(PolytopeHomogenization.monomial A (L i)).val, by
      change (PolytopeHomogenization.monomial A (L i)).val ∈
        CoxGrading.piece A.rays (1 • degree A)
      rw [one_nsmul]
      exact (PolytopeHomogenization.monomial A (L i)).property⟩

/-- [source] CLS2011 [locator] projective coordinates represented by P-monomials, Theorem 5.4.8(b).
[relation] the actual algebra substitution from the polynomial coordinate ring to the external section ring.
[status] construction [scope] no arbitrary algebra map is supplied. -/
def polynomialMap : MvPolynomial (Fin s) ℂ →ₐ[ℂ] SectionRing A := MvPolynomial.aeval (generator A L)

/-- [source] CLS2011 [locator] coordinates in the inclusion of Theorem 5.4.8(b).
[relation] each variable is sent to its specified lattice-point monomial in external degree one.
[status] proved [scope] the formula fixes the actual coordinate substitution. -/
theorem polynomialMap_X (i : Fin s) :
    polynomialMap A L (MvPolynomial.X i) = generator A L i := MvPolynomial.aeval_X _ _

/-- [source] CLS2011 [locator] the natural coordinate-ring map, Theorem 5.4.8(b).
[relation] the actual kernel of the specified P-monomial substitution.
[status] construction [scope] comparison with the independent homogeneous vanishing ideal is stated separately. -/
def kernel : Ideal (MvPolynomial (Fin s) ℂ) := RingHom.ker (polynomialMap A L).toRingHom

/-- [source] CLS2011 [locator] the natural inclusion in Theorem 5.4.8(b).
[relation] the specified substitution kernel is exactly the independent projective homogeneous vanishing ideal.
[status] statement; unproved [scope] equality is not built into the definition of the projective variety. -/
def kernelComparisonStatement : Prop := kernel A L = coordinateIdeal L

/-- [source] CLS2011 [locator] C[X_P] into direct sum S_(k alpha), Theorem 5.4.8(b).
[relation] the actual quotient map induced by the specified substitution after its vanishing-ideal comparison.
[status] conditional construction [scope] injectivity is a separate assertion; the map already fixes all coordinate classes. -/
def inclusion (h : kernelComparisonStatement A L) : CoordinateRing L →ₐ[ℂ] SectionRing A :=
  Ideal.Quotient.liftₐ (coordinateIdeal L) (polynomialMap A L) (by
    intro f hf
    have hf' : f ∈ kernel A L := by rw [h]; exact hf
    exact hf')

/-- [source] CLS2011 [locator] the natural coordinate-ring inclusion formula.
[relation] the quotient map sends each polynomial class to its prescribed P-monomial substitution.
[status] proved [scope] fixes the actual map, beyond an abstract ring embedding. -/
theorem inclusion_mk (h : kernelComparisonStatement A L) (f : MvPolynomial (Fin s) ℂ) :
    inclusion A L h (Ideal.Quotient.mk (coordinateIdeal L) f) = polynomialMap A L f := rfl

/-- [source] CLS2011 [locator] injectivity in Theorem 5.4.8(b).
[relation] the actual coordinate map is injective once its stated kernel comparison holds.
[status] statement; proved by inclusion_injective [scope] it is the specified map on the independent coordinate quotient. -/
def injectiveStatement (h : kernelComparisonStatement A L) : Prop := Function.Injective (inclusion A L h)

/-- [source] CLS2011 [locator] injectivity of the natural inclusion in Theorem 5.4.8(b).
[relation] the independently stated kernel comparison suffices to prove injectivity of the specified quotient map.
[status] proved conditional on the kernel comparison [scope] this does not prove that comparison for the projective variety. -/
theorem inclusion_injective (h : kernelComparisonStatement A L) : injectiveStatement A L h := by
  apply RingHom.lift_injective_of_ker_le_ideal
  change kernel A L ≤ coordinateIdeal L
  exact le_of_eq h

/-- [source] CLS2011 [locator] the graded inclusion in Theorem 5.4.8(b).
[relation] standard degree-d coordinate polynomials map to external degree d in the section ring.
[status] statement; unproved [scope] the actual two gradings and the actual substitution are used. -/
def degreePreservingStatement : Prop :=
  ∀ d : ℕ, ∀ f ∈ standardGrading s d,
    polynomialMap A L f ∈ CoxSectionRing.grading A.rays (degree A) d

/-- [source] CLS2011 [locator] Theorem 5.4.8(c), comparison with degree-one generation.
[relation] the substitution image is precisely the subalgebra generated by the specified P-monomials in degree one.
[status] statement; proved by imageGeneration [scope] this image need not be the entire section ring. -/
def imageGenerationStatement : Prop :=
  (polynomialMap A L).range = Algebra.adjoin ℂ (Set.range (generator A L))

/-- [source] CLS2011 [locator] degree-one coordinate image in Theorem 5.4.8(c).
[relation] the actual substitution image is the subalgebra generated by the specified P-monomials.
[status] proved [scope] this identifies the image only, without asserting that it is the whole section ring. -/
theorem imageGeneration : imageGenerationStatement A L := MvPolynomial.aeval_range _

end Toric.FullBook.PolytopeCoordinateRing
