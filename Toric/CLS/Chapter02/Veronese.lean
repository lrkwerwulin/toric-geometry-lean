module

public import Toric.CLS.Chapter02.PolytopeVarieties

/-!
# CLS §2.3, Example 2.3.15: Veronese coordinates and affine principal opens

The monomials are a genuinely finite subtype of bounded exponent vectors.
Mathlib's finite-type equivalence supplies an enumeration without using an
unproved counting formula. The formula for its cardinality is a separate
target. The actual Veronese map is constructed from its explicit nonzero
coordinate vector, with only the elementary nonzero-vector proof supplied.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace Toric.CLS.Chapter02.Veronese

open Polytopes NormalFans ProjectiveToric PolytopeVarieties

/-- [source] CLS2011 [locator] Example 2.3.15, pp.83--84.
[relation] the actual degree-k exponent vectors on n+1 homogeneous variables.
[status] definition [scope] every exponent is bounded by k; the sum condition is an actual natural-number equality. -/
abbrev DegreeMonomial (n k : ℕ) :=
  { a : Fin (n + 1) → Fin (k + 1) // ∑ i, (a i).val = k }

/-- [source] CLS2011 [locator] Example 2.3.15, p.83, the finite monomial set.
[relation] reuse finiteness of a subtype of a finite function type.
[status] construction instance [scope] does not assume the binomial cardinality formula. -/
instance degreeMonomialFintype (n k : ℕ) : Fintype (DegreeMonomial n k) :=
  Fintype.ofFinite _

/-- [source] CLS2011 [locator] Example 2.3.15, pp.83--84, coordinate count s_k.
[relation] actual cardinality of the finite degree-k monomial type.
[status] definition [scope] the closed binomial formula is not used to manufacture an enumeration. -/
def coordinateCount (n k : ℕ) : ℕ := Fintype.card (DegreeMonomial n k)

/-- [source] CLS2011 [locator] Example 2.3.15, pp.83--84, all degree-k homogeneous coordinates.
[relation] actual finite equivalence used consistently in every subsequent coordinate formula.
[status] construction [scope] the order is immaterial but fixed by this equivalence. -/
def monomialEnumeration (n k : ℕ) : Fin (coordinateCount n k) ≃ DegreeMonomial n k :=
  (Fintype.equivFin (DegreeMonomial n k)).symm

/-- [source] CLS2011 [locator] Example 2.3.15, p.84, exponent α in x^α.
[relation] actual finitely supported exponent vector attached to the fixed coordinate enumeration.
[status] definition [scope] support is contained in the finite homogeneous variable set. -/
def monomialExponent (n k : ℕ) (a : Fin (coordinateCount n k)) : Fin (n + 1) →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun i => ((monomialEnumeration n k a).val i).val)
    (by intro i hi; simp)

/-- [source] CLS2011 [locator] Example 2.3.15, p.84, the Veronese coordinate forms.
[relation] the actual degree-k monomials as multivariate polynomials.
[status] definition [scope] coefficient one and the fixed exponent enumeration are explicit. -/
def monomialForms (n k : ℕ) : Fin (coordinateCount n k) → ProjectivePolynomial (n + 1) :=
  fun a => MvPolynomial.monomial (monomialExponent n k a) 1

/-- [source] CLS2011 [locator] Example 2.3.15, p.84, the Veronese coordinate vector.
[relation] actual product of homogeneous coordinates with the specified exponents.
[status] definition [scope] the vector is defined for every affine representative, including zero. -/
def coordinateVector (n k : ℕ) (x : Fin (n + 1) → ℂ) : Fin (coordinateCount n k) → ℂ :=
  fun a => ∏ i, x i ^ ((monomialEnumeration n k a).val i).val

/-- [source] CLS2011 [locator] Example 2.3.15, p.84, well-definedness of ν_k.
[relation] elementary construction proof: a nonzero source coordinate supplies its pure kth power among the output coordinates.
[status] proved construction lemma [scope] works also for k=0; injectivity later requires k positive. -/
theorem coordinateVector_ne_zero (n k : ℕ) (x : Fin (n + 1) → ℂ) (hx : x ≠ 0) :
    coordinateVector n k x ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let a : DegreeMonomial n k :=
    ⟨fun i => ⟨if i = j then k else 0, by
      split
      · exact Nat.lt_succ_self k
      · exact Nat.zero_lt_succ k⟩, by simp⟩
  intro hz
  have h := congrFun hz ((monomialEnumeration n k).symm a)
  exact pow_ne_zero k hj (by simpa [coordinateVector, a] using h)

/-- [source] CLS2011 [locator] Example 2.3.15, p.84.
[relation] actual projectivization of the explicitly constructed nonzero monomial vector.
[status] construction [scope] representative-independence formulas and embedding properties are separate targets. -/
def veroneseMap (n k : ℕ) (p : ProjectiveSpace n) : ProjectivePoint (coordinateCount n k) :=
  projectiveMk (coordinateVector n k p.rep) (coordinateVector_ne_zero n k p.rep p.rep_ne_zero)

/-- [source] CLS2011 [locator] Example 2.3.15, pp.83--84, lattice points of kΔ_n.
[relation] drop the exponent of x₀ from the fixed homogeneous degree-k exponent vector.
[status] definition [scope] the omitted exponent is k minus the sum of the remaining exponents. -/
def simplexConfiguration (n k : ℕ) : Fin (coordinateCount n k) → Lattice n :=
  fun a j => (((monomialEnumeration n k a).val j.succ).val : ℤ)

/-- [source] CLS2011 [locator] Example 2.3.15, p.83, s_k=binomial(n+k,k).
[relation] the actual finite cardinality equals the printed binomial coefficient and is positive.
[status] statement; unproved [scope] no theorem is assumed in the finite enumeration above. -/
def monomialCountStatement (n k : ℕ) : Prop :=
  coordinateCount n k = Nat.choose (n + k) k ∧ 0 < coordinateCount n k

/-- [source] CLS2011 [locator] Example 2.3.15, pp.83--84.
[relation] exact correspondence of the chosen monomial enumeration with every lattice point of kΔ_n.
[status] statement; unproved [scope] includes injectivity and equality of ranges, not merely matching cardinalities. -/
def simplexLatticePointEnumerationStatement (n k : ℕ) : Prop :=
  IsLatticePointConfiguration (dilate (k : ℝ) (standardSimplex n)) (simplexConfiguration n k) ∧
    LatticePoints (dilate (k : ℝ) (standardSimplex n)) =
      { m | (∀ i, 0 ≤ m i) ∧ ∑ i, m i ≤ (k : ℤ) }

/-- [source] CLS2011 [locator] Example 2.3.15, p.84; Exercise 2.3.6(b), p.86.
[relation] polynomial homogeneity, evaluation formula, and the map formula on every nonzero representative.
[status] statement; unproved [scope] the same enumeration occurs in the product formula, polynomial family, and projective map. -/
def veroneseRepresentativeStatement (n k : ℕ) : Prop :=
  (∀ a, (monomialForms n k a).IsHomogeneous k) ∧
    (∀ x : Fin (n + 1) → ℂ, ∀ a,
      MvPolynomial.aeval x (monomialForms n k a) = coordinateVector n k x a) ∧
    ∀ x : Fin (n + 1) → ℂ, ∀ hx : x ≠ 0,
      veroneseMap n k (projectiveMk x hx) =
        projectiveMk (coordinateVector n k x) (coordinateVector_ne_zero n k x hx)

/-- [source] CLS2011 [locator] Example 2.3.15, p.84, the Veronese embedding.
[relation] actual injective map, projectively closed image, and regular inverse onto that exact image.
[status] statement; unproved [scope] k positive; no bare abstract isomorphism substitutes for the prescribed Veronese map. -/
def veroneseEmbeddingStatement (n k : ℕ) : Prop :=
  0 < k → Function.Injective (veroneseMap n k) ∧
    IsProjectiveVariety (Set.range (veroneseMap n k)) ∧
    ∃ e : ProjectiveIso (Set.univ : Set (ProjectiveSpace n)) (Set.range (veroneseMap n k)),
      ∀ p, (e.toEquiv p).val = veroneseMap n k p.val

/-- [source] CLS2011 [locator] Example 2.3.15, pp.83--84; Exercise 2.3.6(b), p.86.
[relation] the source polytope's actual monomial closure equals the image of this Veronese map.
[status] statement; unproved [scope] the finite enumeration is fixed on both sides; no coordinate permutation is omitted. -/
def veroneseToricImageStatement (n k : ℕ) : Prop :=
  0 < k → projectiveMonomialClosure (simplexConfiguration n k) = Set.range (veroneseMap n k)

/-- [source] CLS2011 [locator] Example 2.3.15, pp.83--84, k=1 gives projective space.
[relation] the standard simplex's ordered zero-and-basis configuration gives the whole actual projective space.
[status] statement; unproved [scope] the coordinate order is the one already used for the ambient projective torus. -/
def standardSimplexProjectiveSpaceStatement (n : ℕ) : Prop :=
  IsLatticePointConfiguration (standardSimplex n) (standardProjectiveConfiguration n) ∧
    projectiveMonomialClosure (standardProjectiveConfiguration n) = Set.univ

/-- [source] CLS2011 [locator] Example 2.3.15, p.84, torus parametrization through ν_k.
[relation] exact equality of the Veronese restriction and the polytope monomial map on the same torus.
[status] statement; unproved [scope] the positive coordinate-count witness is a construction parameter, with existence supplied by monomialCountStatement. -/
def veroneseTorusCompatibilityStatement (n k : ℕ) (hs : 0 < coordinateCount n k) : Prop :=
  ∀ z : Torus ℂ n,
    veroneseMap n k (ambientTorusEmbedding n z) =
      projectiveMonomialPoint (simplexConfiguration n k) hs z

/-- [source] CLS2011 [locator] Example 2.3.15, p.84, L=sum c_α y_α.
[relation] the actual linear form with coefficients taken from the specified homogeneous source polynomial.
[status] definition [scope] coefficients and target coordinates use the same degree-k exponent enumeration. -/
def linearizedForm {n : ℕ} (k : ℕ) (f : ProjectivePolynomial (n + 1)) :
    ProjectivePolynomial (coordinateCount n k) :=
  ∑ a, MvPolynomial.C (f.coeff (monomialExponent n k a)) * MvPolynomial.X a

/-- [source] CLS2011 [locator] Example 2.3.15, p.84, the equality ν_k pullback L=f.
[relation] actual evaluation identity and nonzero linearity of the specified L.
[status] statement; unproved [scope] f is a nonzero homogeneous polynomial of the declared degree. -/
def veroneseLinearizationStatement {n : ℕ} (k : ℕ) (f : ProjectivePolynomial (n + 1)) : Prop :=
  f.IsHomogeneous k → f ≠ 0 →
    (linearizedForm k f).IsHomogeneous 1 ∧ linearizedForm k f ≠ 0 ∧
      ∀ x : Fin (n + 1) → ℂ,
        MvPolynomial.aeval (coordinateVector n k x) (linearizedForm k f) = MvPolynomial.aeval x f

/-- [source] CLS2011 [locator] Example 2.3.15, p.84, complements of homogeneous hypersurfaces.
[relation] representative-independent actual projective nonvanishing locus.
[status] definition [scope] projectiveVanishes quantifies over all representatives; homogeneous hypotheses occur in its applications. -/
def projectivePrincipalOpen {s : ℕ} (f : ProjectivePolynomial s) : Set (ProjectivePoint s) :=
  { p | ¬ projectiveVanishes f p }

/-- [source] CLS2011 [locator] Example 2.3.15, p.84, complement of a hyperplane.
[relation] the actual nonvanishing locus of a nonzero linear form is regularly isomorphic to affine n-space.
[status] statement; unproved [scope] the source projective space has n+1 homogeneous coordinates. -/
def linearHyperplaneComplementStatement {n : ℕ} (L : ProjectivePolynomial (n + 1)) : Prop :=
  L.IsHomogeneous 1 → L ≠ 0 →
    Nonempty (ProjectiveAffineIso (projectivePrincipalOpen L) (Set.univ : Set (Fin n → ℂ)))

/-- [source] CLS2011 [locator] Example 2.3.15, p.84, displayed equality of principal opens.
[relation] actual image of the source principal open equals the intersection of the Veronese variety with the specified linear principal open.
[status] statement; unproved [scope] positive degree is retained because the later affineness conclusion does not hold for arbitrary constant nonzero forms. -/
def veronesePrincipalOpenImageStatement {n : ℕ} (k : ℕ) (f : ProjectivePolynomial (n + 1)) : Prop :=
  0 < k → f.IsHomogeneous k → f ≠ 0 →
    veroneseMap n k '' projectivePrincipalOpen f =
      Set.range (veroneseMap n k) ∩ projectivePrincipalOpen (linearizedForm k f)

/-- [source] CLS2011 [locator] Example 2.3.15, p.84, homogeneous principal opens are affine.
[relation] an actual affine algebraic set and an actual regular isomorphism realize the given projective principal open.
[status] statement; unproved [scope] no unspecified affineness predicate is introduced; degree is positive and f is nonzero. -/
def homogeneousPrincipalOpenAffineStatement {n : ℕ} (k : ℕ)
    (f : ProjectivePolynomial (n + 1)) : Prop :=
  0 < k → f.IsHomogeneous k → f ≠ 0 →
    ∃ r : ℕ, ∃ W : Set (Fin r → ℂ), Chapter01.IsAffineVariety W ∧
      Nonempty (ProjectiveAffineIso (projectivePrincipalOpen f) W)

end Toric.CLS.Chapter02.Veronese
