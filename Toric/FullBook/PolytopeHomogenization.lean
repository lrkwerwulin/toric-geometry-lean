module

public import Toric.FullBook.PolytopeDivisors
public import Toric.FullBook.CoxHomogenization

/-! # Facet variables, lattice distance and vertex monomials of a polytope -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric Toric.FanoMirrorStatements Toric.PolytopeSupportStatements
open Toric.CLS.Chapter02.Polytopes
open scoped BigOperators

namespace Toric.FullBook.PolytopeHomogenization

variable {n : ℕ} {P : Set (RealSpace n)} (A : PolytopeDivisors.Data P)

/-- [source] CLS2011 [locator] P_(D_P)=P preceding Example 5.4.5.
[relation] the integral section inequalities are exactly membership in the given lattice polytope.
[status] proved [scope] the primitive facet presentation and the real/integer pairing comparison are explicit. -/
theorem mem_sectionExponents_iff (m : Lattice n) :
    m ∈ sectionExponents A.rays A.coefficients ↔ realize m ∈ P := by
  refine Iff.trans ?_ (Iff.of_eq (congrArg
    (fun Q : Set (RealSpace n) => realize m ∈ Q) A.halfspaces.symm))
  have hp (i : Fin A.rays.count) :
      realPairing (realize m) (realize (A.rays.vector i)) = (pairing m (A.rays.vector i) : ℝ) := by
    simp [realPairing, pairing]
  change (∀ i, -A.coefficients i ≤ pairing m (A.rays.vector i)) ↔
    ∀ i, -(A.coefficients i : ℝ) ≤ realPairing (realize m) (realize (A.rays.vector i))
  simp only [hp, ← Int.cast_neg, Int.cast_le]

/-- [source] CLS2011 [locator] the lattice-point indexing before Example 5.4.5.
[relation] an actual lattice point of P determines an actual allowed divisor exponent.
[status] construction [scope] the underlying character lattice vector is unchanged. -/
def sectionPoint (m : LatticePoints P) : sectionExponents A.rays A.coefficients :=
  ⟨m.val, (mem_sectionExponents_iff A m.val).mpr m.property⟩

/-- [source] CLS2011 [locator] definition of a P-monomial preceding Example 5.4.5.
[relation] the actual homogeneous Cox monomial obtained from the lattice point and the primitive facet coefficients.
[status] construction [scope] it belongs to the actual coefficient-class graded component. -/
def monomial (m : LatticePoints P) :
    CoxGrading.piece A.rays (ToricClassStatements.coefficientClassMap A.rays A.coefficients) :=
  CoxHomogenization.monomial A.rays A.coefficients (sectionPoint A m)

/-- [source] CLS2011 [locator] facet variables preceding Example 5.4.5.
[relation] the facet indexed by a ray is the zero slice of its primitive supporting inequality.
[status] construction [scope] the facet lies in the specified original polytope. -/
def facet (i : Fin A.rays.count) : Set (RealSpace n) :=
  P ∩ affineHyperplane (realize (A.rays.vector i)) (-(A.coefficients i : ℝ))

/-- [source] CLS2011 [locator] facet presentation (5.4.4).
[relation] the constructed facet has the specified primitive inward normal and offset.
[status] proved [scope] extracted from the already explicit primitive-facet presentation data. -/
theorem facet_normal (i : Fin A.rays.count) :
    FacetNormalData P (facet A i) (realize (A.rays.vector i)) (A.coefficients i : ℝ) := by
  obtain ⟨F, hF⟩ := A.facet i
  have h := hF.2.2.2
  change F = facet A i at h
  rw [← h]
  exact hF

/-- [source] CLS2011 [locator] lattice distance preceding Example 5.4.5.
[relation] the lattice distance is the nonnegative exponent of the corresponding primitive facet variable.
[status] construction [scope] this is lattice distance, not Euclidean distance divided by an unspecified norm. -/
def latticeDistance (m : LatticePoints P) (i : Fin A.rays.count) : ℕ :=
  CoxHomogenization.exponent A.rays A.coefficients (sectionPoint A m) i

/-- [source] CLS2011 [locator] lattice-distance formula following (5.4.4).
[relation] the exponent equals the integral supporting-form value plus its offset.
[status] proved [scope] nonnegativity comes from actual polytope membership. -/
theorem latticeDistance_cast (m : LatticePoints P) (i : Fin A.rays.count) :
    (latticeDistance A m i : ℤ) = pairing m.val (A.rays.vector i) + A.coefficients i :=
  CoxHomogenization.exponent_cast A.rays A.coefficients (sectionPoint A m) i

/-- [source] CLS2011 [locator] supporting hyperplanes in the lattice-distance discussion.
[relation] the jth parallel lattice slice is the actual level set of the primitive integral supporting form.
[status] construction [scope] j=0 is the supporting hyperplane of the facet. -/
def parallelSlice (i : Fin A.rays.count) (j : ℕ) : Set (RealSpace n) :=
  {x | realPairing x (realize (A.rays.vector i)) + (A.coefficients i : ℝ) = (j : ℝ)}

/-- [source] CLS2011 [locator] zero lattice distance to a facet, preceding Example 5.4.5.
[relation] a lattice point has zero exponent exactly when it lies on the corresponding actual facet.
[status] statement; unproved [scope] both sides use the fixed primitive facet indexing. -/
def distanceZeroIffFacetStatement : Prop :=
  ∀ m : LatticePoints P, ∀ i,
    latticeDistance A m i = 0 ↔ realize m.val ∈ facet A i

/-- [source] CLS2011 [locator] product of facet variables after Example 5.4.5.
[relation] the actual product containing every facet variable once.
[status] construction [scope] in rank zero the empty product is one. -/
def facetProduct : CoxRing.Ring A.rays := ∏ i : Fin A.rays.count, MvPolynomial.X i

/-- [source] CLS2011 [locator] interior lattice points after Example 5.4.5.
[relation] the P-monomial is divisible by every facet variable exactly for interior lattice points.
[status] statement; unproved [scope] divisibility is in the actual Cox polynomial ring, and interior is in the ambient real vector space. -/
def interiorDivisibilityStatement : Prop :=
  ∀ m : LatticePoints P,
    realize m.val ∈ interior P ↔ facetProduct A ∣ (monomial A m).val

/-- [source] CLS2011 [locator] the lattice-point basis before equation (5.4.6).
[relation] the specified P-monomials form a basis of their actual Cox homogeneous component.
[status] statement; unproved [scope] every basis vector is fixed, not just the vector-space dimension. -/
def basisStatement : Prop :=
  ∃ b : Module.Basis (LatticePoints P) ℂ
      (CoxGrading.piece A.rays (ToricClassStatements.coefficientClassMap A.rays A.coefficients)),
    ∀ m, b m = monomial A m

/-- [source] CLS2011 [locator] vertex monomials in Lemma 5.4.6.
[relation] the actual lattice points whose realizations are vertices of P.
[status] construction [scope] no arbitrary vertex list is supplied. -/
def Vertex := {m : LatticePoints P // IsVertex P (realize m.val)}

/-- [source] CLS2011 [locator] vertex monomials in Lemma 5.4.6(a).
[relation] the actual ideal generated by the P-monomials of every lattice vertex.
[status] construction [scope] the ideal is in the existing Cox ring of the normal fan. -/
def vertexIdeal : Ideal (CoxRing.Ring A.rays) :=
  Ideal.span {f | ∃ v : Vertex (P := P), f = (monomial A v.val).val}

/-- [source] CLS2011 [locator] Lemma 5.4.6(a).
[relation] the radical of the actual vertex-monomial ideal is the irrelevant ideal of the normal fan.
[status] statement; unproved [scope] radical is essential; no equality with the unradicalized vertex ideal is asserted. -/
def vertexRadicalStatement : Prop :=
  (vertexIdeal A).radical = CoxRing.irrelevantIdeal A.rays

/-- [source] CLS2011 [locator] Lemma 5.4.6(b).
[relation] the actual irrelevant locus is the common zero locus of the actual vertex monomials.
[status] statement; unproved [scope] all points are complex affine coordinate tuples. -/
def vertexZeroLocusStatement : Prop :=
  CoxRing.irrelevantLocus A.rays =
    {p | ∀ v : Vertex (P := P), MvPolynomial.eval p (monomial A v.val).val = 0}

/-- [source] CLS2011 [locator] well-definedness argument for equation (5.4.6).
[relation] every actual Cox-open point has a nonzero vertex-monomial coordinate.
[status] statement; unproved [scope] supplies the precise nonvanishing needed by the projective-coordinate map. -/
def nonvanishingVertexStatement : Prop :=
  ∀ p ∈ CoxRing.coxOpen A.rays,
    ∃ v : Vertex (P := P), MvPolynomial.eval p (monomial A v.val).val ≠ 0

end Toric.FullBook.PolytopeHomogenization
