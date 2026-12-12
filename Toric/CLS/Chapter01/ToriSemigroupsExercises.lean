module
public import Toric.CLS.Chapter01.ToriSemigroups
public import Toric.CLS.Chapter01.Background
public import Toric.Cone
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# CLS §1.1 examples and exercise targets

The explicit examples and requested computations are mathematical propositions,
not proofs. In particular the elimination computation recorded in the companion
audit does not certify a Lean theorem. Numbered exercise parts are kept together
when their conclusions concern the same specified data.
-/

@[expose] public noncomputable section

namespace Toric.CLS.Chapter01.Section11

variable {n m r s d : ℕ}

/-- [source] CLS2011 [locator] Example1.1.6, pp.12--13.
[relation] actual degree-d exponent configuration.
[status] definition [scope] the cone example and its exercises assume d>0. -/
def degreeConfiguration (d : ℕ) : Fin (d + 1) → Lattice 2 :=
  fun i => ![(d - i.val : ℕ), i.val]

/-- [source] CLS2011 [locator] Example1.1.6, pp.12--13.
[relation] specified ordinary polynomial parametrization.
[status] definition [scope] includes points with zero coordinates. -/
def degreeParametrization (d : ℕ) (z : Fin 2 → ℂ) : Fin (d + 1) → ℂ :=
  fun i => z 0 ^ (d - i.val) * z 1 ^ i.val

/-- [source] CLS2011 [locator] Example1.1.6, p.13.
[relation] actual monomial-closure variety.
[status] definition [scope] no surjectivity of the ordinary parametrization is built in. -/
def rationalNormalCone (d : ℕ) : Set (Fin (d + 1) → ℂ) :=
  monomialVariety (degreeConfiguration d)

/-- [source] CLS2011 [locator] Example1.1.6 and Exercise1.1.1, pp.13,20.
[relation] actual 2 by 2 minor indexed by i<j<d.
[status] definition [scope] index bounds guarantee i+1 and j+1 are legal coordinates. -/
def degreeMinor (d : ℕ) (i j : Fin d) : MvPolynomial (Fin (d + 1)) ℂ :=
  MvPolynomial.X ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self d)⟩ *
      MvPolynomial.X ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ -
    MvPolynomial.X ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ *
      MvPolynomial.X ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self d)⟩

/-- [source] CLS2011 [locator] Example1.1.6 and Exercise1.1.1, pp.13,20.
[relation] explicit finite set of the prescribed minors.
[status] definition [scope] the repeated index and reversed index are excluded. -/
def degreeMinors (d : ℕ) : Set (MvPolynomial (Fin (d + 1)) ℂ) :=
  {p | ∃ i j : Fin d, i < j ∧ p = degreeMinor d i j}

/-- [source] CLS2011 [locator] Exercise1.1.1(b,c), p.20.
[relation] coefficient definition of a homogeneous polynomial.
[status] definition [scope] zero is homogeneous of every degree. -/
def IsHomogeneousOf (p : MvPolynomial (Fin n) ℂ) (k : ℕ) : Prop :=
  ∀ a : Fin n →₀ ℕ, p.coeff a ≠ 0 → ∑ i, a i = k

/-- [source] CLS2011 [locator] Exercise1.1.1(c), p.20, lex order x_0>...>x_d.
[relation] explicit lexicographic comparison of exponent vectors.
[status] definition [scope] the smallest differing coordinate decides the order. -/
def LexGreater (a b : Fin n →₀ ℕ) : Prop :=
  ∃ i : Fin n, b i < a i ∧ ∀ j : Fin n, j < i → a j = b j

/-- [source] CLS2011 [locator] Exercise1.1.1(c,e), p.20.
[relation] actual nonzero leading exponent for the specified lex order.
[status] definition [scope] zero polynomials have no leading exponent. -/
def IsLeadingExponent (a : Fin n →₀ ℕ) (p : MvPolynomial (Fin n) ℂ) : Prop :=
  p.coeff a ≠ 0 ∧
    ∀ b : Fin n →₀ ℕ, p.coeff b ≠ 0 → b = a ∨ LexGreater a b

/-- [source] CLS2011 [locator] Exercise1.1.1(c), p.20.
[relation] precise remainder properties for polynomial division by G.
[status] definition [scope] f-r belongs to the generated ideal and no remainder monomial
is divisible by the leading monomial of a member of G. -/
def IsLexRemainder (G : Set (MvPolynomial (Fin n) ℂ))
    (f r : MvPolynomial (Fin n) ℂ) : Prop :=
  f - r ∈ Ideal.span G ∧
    ∀ a : Fin n →₀ ℕ, r.coeff a ≠ 0 →
      ∀ g ∈ G, ∀ b : Fin n →₀ ℕ, IsLeadingExponent b g → ¬ (∀ i, b i ≤ a i)

/-- [source] CLS2011 [locator] Exercise1.1.1(e), p.20.
[relation] defining leading-monomial divisibility criterion for a Groebner basis.
[status] definition [scope] both the generated ideal and leading-term condition are specified. -/
def IsLexGroebnerBasis (G : Set (MvPolynomial (Fin n) ℂ))
    (I : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  Ideal.span G = I ∧ ∀ f ∈ I, f ≠ 0 →
    ∀ a : Fin n →₀ ℕ, IsLeadingExponent a f →
      ∃ g ∈ G, ∃ b : Fin n →₀ ℕ, IsLeadingExponent b g ∧ ∀ i, b i ≤ a i

/-- [source] CLS2011 [locator] Exercise1.1.1(a,b,e), p.20; Example1.1.6, p.13.
[relation] explicit zero locus, full vanishing ideal, homogeneous ideal and Groebner basis.
[status] statement; unproved [scope] positive degree; the zero-degree degeneration is excluded. -/
def exercise1_1_1_abeStatement (d : ℕ) : Prop :=
  0 < d →
    MvPolynomial.zeroLocus ℂ (Ideal.span (degreeMinors d)) = Set.range (degreeParametrization d) ∧
    rationalNormalCone d = Set.range (degreeParametrization d) ∧
    MvPolynomial.vanishingIdeal ℂ (rationalNormalCone d) = Ideal.span (degreeMinors d) ∧
    IsLexGroebnerBasis (degreeMinors d) (MvPolynomial.vanishingIdeal ℂ (rationalNormalCone d)) ∧
    ∀ p ∈ MvPolynomial.vanishingIdeal ℂ (rationalNormalCone d),
      ∀ k : ℕ, MvPolynomial.homogeneousComponent k p ∈
        MvPolynomial.vanishingIdeal ℂ (rationalNormalCone d)

/-- [source] CLS2011 [locator] Exercise1.1.1(c,d), p.20.
[relation] adjacent-variable decomposition and vanishing of the remainder.
[status] statement; unproved [scope] the additional exclusion of x_i^k fixes duplicate boundary terms. -/
def exercise1_1_1_cdStatement (d k : ℕ)
    (f r : MvPolynomial (Fin (d + 1)) ℂ) : Prop :=
  0 < d → IsHomogeneousOf f k →
    f ∈ MvPolynomial.vanishingIdeal ℂ (rationalNormalCone d) →
    IsLexRemainder (degreeMinors d) f r →
      (∃ h : Fin d → MvPolynomial (Fin (d + 1)) ℂ,
        r = ∑ i, h i ∧ (∀ i, IsHomogeneousOf (h i) k) ∧
        (∀ (i : Fin d) (a : Fin (d + 1) →₀ ℕ), (h i).coeff a ≠ 0 →
          ∀ j : Fin (d + 1), a j ≠ 0 → j.val = i.val ∨ j.val = i.val + 1) ∧
        (∀ i : Fin d, 0 < i.val →
          (h i).coeff (Finsupp.single
            (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self d)⟩ : Fin (d + 1)) k) = 0)) ∧
      r = 0

/-- [source] CLS2011 [locator] Exercise1.1.2, p.20.
[relation] exact equality of the two lattice-ideal presentations and disjoint support.
[status] statement; unproved [scope] arbitrary sublattice, not necessarily saturated. -/
def exercise1_1_2Statement (L : AddSubgroup (Lattice s)) : Prop :=
  signedRelationIdeal L = latticeIdeal L ∧
    ∀ a : Lattice s, integerExponent (positivePart a) - integerExponent (negativePart a) = a ∧
      ∀ i : Fin s, positivePart a i = 0 ∨ negativePart a i = 0

/-- [source] CLS2011 [locator] Exercise1.1.3, p.21.
[relation] saturation by the product of all variables, expressed by membership.
[status] statement; unproved [scope] retains the source toric-ideal premise; b is an actual basis of L. -/
def exercise1_1_3Statement (L : AddSubgroup (Lattice s))
    (b : Module.Basis (Fin r) ℤ L) : Prop :=
  IsToricIdeal (latticeIdeal L) →
    ∀ p : MvPolynomial (Fin s) ℂ,
      (p ∈ latticeIdeal L ↔ ∃ k : ℕ,
        (∏ i : Fin s, MvPolynomial.X i) ^ k * p ∈
          Ideal.span (Set.range (fun j : Fin r =>
            pureBinomial (positivePart (b j)) (negativePart (b j)))))

/-- [source] CLS2011 [locator] Exercise1.1.4(a), p.21.
[relation] actual map from chosen coordinate-ring elements, with its specified pullback.
[status] statement; unproved [scope] Zariski closure is required even when the image is not closed. -/
def exercise1_1_4aStatement (V : Set (Fin n → ℂ))
    (f : Fin s → CoordinateRing V) : Prop :=
  IsAffineVariety V →
    MvPolynomial.vanishingIdeal ℂ
      (ZariskiClosure (Set.range (fun p : V => fun j => coordinateEvaluation V p (f j)))) =
        RingHom.ker (MvPolynomial.aeval f)

/-- [source] CLS2011 [locator] Exercise1.1.4(b), p.21; Proposition1.1.14, p.17.
[relation] explicit application to the monomial coordinate map.
[status] statement; unproved [scope] the actual kernel and semigroup quotient are retained. -/
def exercise1_1_4bStatement (A : Fin s → Lattice n) : Prop :=
  monomialKernelPresentationStatement A

/-- [source] CLS2011 [locator] Examples1.1.5,1.1.18 and Exercise1.1.5, pp.12,19--21.
[relation] the four printed columns of (1.1.6).
[status] definition [scope] the fourth exponent is (1,1,-1). -/
def quadricConfiguration : Fin 4 → Lattice 3 :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,-1]]

/-- [source] CLS2011 [locator] Exercise1.1.5, p.21.
[relation] all lattice points, with the actual integral monoid and real cone.
[status] statement; unproved [scope] the toric semigroup is already saturated. -/
def exercise1_1_5Statement : Prop :=
  latticePoints (coneOf quadricConfiguration) = generatedSemigroup quadricConfiguration

/-- [source] CLS2011 [locator] Exercise1.1.6(a,b), p.21.
[relation] exact two parametrizations, same closure, different ordinary images.
[status] statement; unproved [scope] failure of surjectivity is expressed by inequality of the actual image. -/
def exercise1_1_6Statement : Prop :=
  let A₁ : Fin 3 → Lattice 2 := ![![2,0], ![1,1], ![1,3]]
  let A₂ : Fin 3 → Lattice 2 := ![![3,0], ![1,1], ![0,3]]
  let F₁ : (Fin 2 → ℂ) → (Fin 3 → ℂ) := fun z => ![z 0 ^ 2, z 0 * z 1, z 0 * z 1 ^ 3]
  let F₂ : (Fin 2 → ℂ) → (Fin 3 → ℂ) := fun z => ![z 0 ^ 3, z 0 * z 1, z 1 ^ 3]
  let I : Ideal (MvPolynomial (Fin 3) ℂ) :=
    Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 3}
  monomialVariety A₁ = MvPolynomial.zeroLocus ℂ I ∧
  monomialVariety A₂ = MvPolynomial.zeroLocus ℂ I ∧
  Set.range F₂ = MvPolynomial.zeroLocus ℂ I ∧
  Set.range F₁ ⊆ MvPolynomial.zeroLocus ℂ I ∧
  Set.range F₁ ≠ MvPolynomial.zeroLocus ℂ I

/-- [source] CLS2011 [locator] paragraph following Exercise1.1.6, p.21.
[relation] actual maximal regular domain of the given Laurent-monomial rational map.
[status] definition [scope] a coordinate must be nonzero precisely when some
component has a negative exponent in that coordinate; polynomial maps have full domain. -/
def rationalMonomialDomain (A : Fin s → Lattice n) : Set (Fin n → ℂ) :=
  {z | ∀ i : Fin s, ∀ j : Fin n, A i j < 0 → z j ≠ 0}

/-- [source] CLS2011 [locator] paragraph following Exercise1.1.6, p.21.
[relation] actual Laurent-monomial formula before restriction to its regular domain.
[status] definition [scope] negative powers are only interpreted as rational-map
values on rationalMonomialDomain in the geometric construction below. -/
def rationalMonomialValue (A : Fin s → Lattice n) (z : Fin n → ℂ) : Fin s → ℂ :=
  fun i => ∏ j : Fin n, z j ^ A i j

/-- [source] CLS2011 [locator] paragraph following Exercise1.1.6, p.21, toric set.
[relation] the ordinary image of the actual monomial rational map on its regular domain.
[status] definition [scope] no Zariski closure is taken; the image can be nonclosed. -/
def toricSet (A : Fin s → Lattice n) : Set (Fin s → ℂ) :=
  rationalMonomialValue A '' rationalMonomialDomain A

/-- [source] CLS2011 [locator] paragraph following Exercise1.1.6, p.21, toric set.
[relation] finite integer-monomial parametrization of a specified subset.
[status] definition [scope] the ambient target coordinates are fixed. -/
def IsToricSet (V : Set (Fin s → ℂ)) : Prop :=
  ∃ (n : ℕ) (A : Fin s → Lattice n), V = toricSet A

/-- [source] CLS2011 [locator] paragraph following Exercise1.1.6, p.21.
[relation] domain, torus restriction, and closure compatibility of the same rational map.
[status] statement; unproved [scope] separates the ordinary toric set from its
associated affine toric variety. -/
def toricSetClosureStatement (A : Fin s → Lattice n) : Prop :=
  ZariskiOpenIn Set.univ (rationalMonomialDomain A) ∧
    (∀ z : Torus ℂ n,
      rationalMonomialValue A (fun j => (z j : ℂ)) = parametrization A z) ∧
    ZariskiClosure (toricSet A) = monomialVariety A

/-- [source] CLS2011 [locator] Exercise1.1.7, pp.21--22.
[relation] the four specified generators, with their exact coefficients and exponents.
[status] statement; unproved [scope] no replacement by an unspecified finite generating set. -/
def exercise1_1_7Statement : Prop :=
  let A : Fin 4 → Lattice 2 := ![![4,0], ![3,1], ![1,3], ![0,4]]
  let x : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 0
  let y : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 1
  let z : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 2
  let w : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 3
  MvPolynomial.vanishingIdeal ℂ (monomialVariety A) =
    Ideal.span {x*w-y*z, y*w^2-z^3, x*z^2-y^2*w, x^2*z-y^3}

/-- [source] CLS2011 [locator] Exercise1.1.8, p.22.
[relation] actual characteristic-independent exponent configuration.
[status] definition [scope] the following targets impose algebraic closedness and characteristic two. -/
def charTwoConfiguration : Fin 5 → Lattice 3 :=
  ![![4,0,0], ![0,4,0], ![0,0,4], ![8,0,1], ![0,12,3]]

/-- [source] CLS2011 [locator] Exercise1.1.8(a--c), p.22.
[relation] explicit six-generator answer, Krull dimension and the two-equation radical equality.
[status] statement; unproved [scope] the six generators were cross-checked by external
characteristic-two elimination; that computation is not a Lean proof. -/
def exercise1_1_8Statement (k : Type*) [Field k] [IsAlgClosed k] [CharP k 2] : Prop :=
  let x₁ : MvPolynomial (Fin 5) k := MvPolynomial.X 0
  let x₂ : MvPolynomial (Fin 5) k := MvPolynomial.X 1
  let x₃ : MvPolynomial (Fin 5) k := MvPolynomial.X 2
  let x₄ : MvPolynomial (Fin 5) k := MvPolynomial.X 3
  let x₅ : MvPolynomial (Fin 5) k := MvPolynomial.X 4
  let I := toricIdeal (k := k) charTwoConfiguration
  I = Ideal.span {x₁^8*x₃+x₄^4, x₁^6*x₅+x₂^3*x₄^3,
    x₁^4*x₅^2+x₂^6*x₃*x₄^2, x₁^2*x₂^3*x₃+x₄*x₅,
    x₁^2*x₅^3+x₂^9*x₃^2*x₄, x₂^12*x₃^3+x₅^4} ∧
  ringKrullDim (MvPolynomial (Fin 5) k ⧸ I) = 3 ∧
  I = (Ideal.span {x₄^4+x₁^8*x₃, x₅^4+x₂^12*x₃^3}).radical

/-- [source] CLS2011 [locator] paragraph following Exercise1.1.8, p.22.
[relation] definition by the actual number of set-theoretic equations and Krull codimension.
[status] definition [scope] a closed subset of affine s-space over the specified field;
the equations need not generate its radical ideal as an ordinary ideal. -/
def IsSetTheoreticCompleteIntersection (k : Type*) [Field k]
    (V : Set (Fin s → k)) : Prop :=
  ∃ c : ℕ, (c : WithBot ℕ∞) + ringKrullDim (CoordinateRing V) = (s : WithBot ℕ∞) ∧
    ∃ f : Fin c → MvPolynomial (Fin s) k,
      V = MvPolynomial.zeroLocus k (Ideal.span (Set.range f))

/-- [source] CLS2011 [locator] Exercise1.1.8 and its following paragraph, p.22.
[relation] the actual polynomial parametrization over an arbitrary coefficient field.
[status] definition [scope] the same exponent configuration is used in both characteristic regimes. -/
def charTwoAffineParametrization (k : Type*) [Field k] : (Fin 3 → k) → (Fin 5 → k) :=
  fun z => ![z 0 ^ 4, z 1 ^ 4, z 2 ^ 4, z 0 ^ 8 * z 2, z 1 ^ 12 * z 2 ^ 3]

/-- [source] CLS2011 [locator] Exercise1.1.8 and its following paragraph, p.22.
[relation] closedness and ideal identification for the polynomial image occurring in the source.
[status] statement; unproved [scope] the image is identified with the same toric ideal,
so replacing a parametrized set by its zero locus does not hide an extra closure. -/
def characteristicParametrizationImageStatement (k : Type*) [Field k] [IsAlgClosed k] : Prop :=
  Set.range (charTwoAffineParametrization k) =
    MvPolynomial.zeroLocus k (toricIdeal (k := k) charTwoConfiguration)

/-- [source] CLS2011 [locator] paragraph following Exercise1.1.8, p.22.
[relation] explicit set-theoretic complete-intersection consequence in characteristic two.
[status] statement; unproved [scope] the actual polynomial image is used. -/
def characteristicTwoCompleteIntersectionStatement
    (k : Type*) [Field k] [IsAlgClosed k] [CharP k 2] : Prop :=
  IsSetTheoreticCompleteIntersection k (Set.range (charTwoAffineParametrization k))

/-- [source] CLS2011 [locator] paragraph following Exercise1.1.8, p.22, assertion attributed to reference [12].
[relation] faithful recording of the source's externally cited characteristic-p assertion.
[status] statement; unproved [scope] p>2 and algebraic closedness are explicit;
the source's cited external result is not assumed as an axiom or treated as proved here. -/
def higherCharacteristicNotCompleteIntersectionStatement
    (p : ℕ) (k : Type*) [Field k] [IsAlgClosed k] [CharP k p] : Prop :=
  2 < p → ¬ IsSetTheoreticCompleteIntersection k (Set.range (charTwoAffineParametrization k))

/-- [source] CLS2011 [locator] Exercise1.1.9, p.22.
[relation] quotient torsion-freeness and its intrinsic divisibility criterion.
[status] statement; unproved [scope] a lattice ideal may fail to be prime. -/
def exercise1_1_9Statement (L : AddSubgroup (Lattice s)) : Prop :=
  (IsToricIdeal (latticeIdeal L) ↔
    ∀ q : Lattice s ⧸ L, ∀ k : ℕ, 0 < k → k • q = 0 → q = 0) ∧
  (IsToricIdeal (latticeIdeal L) ↔
    ∀ a : Lattice s, ∀ k : ℕ, 0 < k → k • a ∈ L → a ∈ L)

/-- [source] CLS2011 [locator] Exercise1.1.10, p.22.
[relation] the actual index-two parity sublattice.
[status] definition [scope] divisibility by 2 expresses the printed congruence. -/
def parityLattice : AddSubgroup (Lattice 3) where
  carrier := {a | (2 : ℤ) ∣ ∑ i, a i}
  zero_mem' := by simp
  add_mem' ha hb := by simpa [Finset.sum_add_distrib] using dvd_add ha hb
  neg_mem' ha := by simpa using (dvd_neg.mpr ha)

/-- [source] CLS2011 [locator] Exercise1.1.10, p.22.
[relation] explicit prime decomposition into the two rational points.
[status] statement; unproved [scope] the primary components are in fact maximal. -/
def exercise1_1_10Statement : Prop :=
  let x : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0
  let y : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1
  let z : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 2
  let I : Ideal (MvPolynomial (Fin 3) ℂ) := Ideal.span {x^2-1, x*y-1, y*z-1}
  let P : Ideal (MvPolynomial (Fin 3) ℂ) := Ideal.span {x-1,y-1,z-1}
  let Q : Ideal (MvPolynomial (Fin 3) ℂ) := Ideal.span {x+1,y+1,z+1}
  I = latticeIdeal parityLattice ∧ I = P ⊓ Q ∧
    P.IsMaximal ∧ Q.IsMaximal ∧ P ≠ Q ∧ ¬ I.IsPrime

/-- [source] CLS2011 [locator] Exercise1.1.11, p.22.
[relation] actual group isomorphism with its prescribed evaluation formula.
[status] statement; unproved [scope] Multiplicative changes additive lattice notation only. -/
def exercise1_1_11Statement : Prop :=
  ∃ e : Torus ℂ n ≃* (Multiplicative (Lattice n) →* ℂˣ),
    ∀ z a, e z (Multiplicative.ofAdd a) = character a z

/-- [source] CLS2011 [locator] Exercise1.1.12, p.22.
[relation] unique actual pullback algebra map and its prescribed lattice-map realization.
[status] statement; unproved [scope] retains algebraicity of the torus homomorphism. -/
def exercise1_1_12Statement (g : Torus ℂ n →* Torus ℂ m) : Prop :=
  LatticeTorusStatements.HasLaurentCoordinates g →
    ∃! φ : AddMonoidAlgebra ℂ (Lattice m) →ₐ[ℂ] AddMonoidAlgebra ℂ (Lattice n),
      (∀ z p, evaluateLaurent z (φ p) = evaluateLaurent (g z) p) ∧
      ∃ f : Lattice m →+ Lattice n,
        LatticeTorusStatements.torusMap f = g ∧ φ = algebraMapOf f

/-- [source] CLS2011 [locator] Exercise1.1.13, p.22.
[relation] the abstract semigroup characterization with all cancellation and torsion hypotheses.
[status] statement; unproved [scope] finite generation alone is insufficient. -/
def exercise1_1_13Statement (S : Type*) [AddCommMonoid S] : Prop :=
  IsAbstractAffineSemigroup S ↔ AddMonoid.FG S ∧
    (∀ u v w : S, u + v = u + w → v = w) ∧
    (∀ k : ℕ, 0 < k → ∀ u v : S, k • u = k • v → u = v)

/-- [source] CLS2011 [locator] Exercise1.1.14, p.22.
[relation] exact lattice submonoid above the real-slope ray.
[status] definition [scope] both integer coordinates must be nonnegative. -/
def irrationalSlopeSemigroup (τ : ℝ) : AddSubmonoid (Lattice 2) where
  carrier := {a | 0 ≤ a 0 ∧ 0 ≤ a 1 ∧ τ * (a 0 : ℝ) ≤ (a 1 : ℝ)}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    refine ⟨add_nonneg ha.1 hb.1, add_nonneg ha.2.1 hb.2.1, ?_⟩
    change τ * ((a 0 + b 0 : ℤ) : ℝ) ≤ ((a 1 + b 1 : ℤ) : ℝ)
    simpa [mul_add] using add_le_add ha.2.2 hb.2.2

/-- [source] CLS2011 [locator] Exercise1.1.14, p.22.
[relation] exact non-finite-generation conclusion.
[status] statement; unproved [scope] irrationality is explicitly exclusion from the rational image. -/
def exercise1_1_14Statement (τ : ℝ) : Prop :=
  0 < τ → (∀ q : ℚ, (q : ℝ) ≠ τ) → ¬ (irrationalSlopeSemigroup τ).FG

/-- [source] CLS2011 [locator] parenthesis in Exercise1.1.14, p.22.
[relation] ordinary Fibonacci numbers with their initial values fixed.
[status] definition [scope] avoids a convention-dependent shift of the index. -/
def fibonacci : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => fibonacci (k + 1) + fibonacci k

/-- [source] CLS2011 [locator] parenthesis in Exercise1.1.14, p.22.
[relation] explicit minimal generators for the golden-ratio semigroup.
[status] statement; unproved [scope] includes (0,1) and the pairs for every integer k>=1. -/
def goldenRatioGeneratorsStatement : Prop :=
  let S := irrationalSlopeSemigroup ((1 + Real.sqrt 5) / 2)
  let G : Set (Lattice 2) := {![0,1]} ∪
    {a | ∃ k : ℕ, 0 < k ∧ a = ![(fibonacci (2*k) : ℤ), (fibonacci (2*k+1) : ℤ)]}
  AddSubmonoid.closure G = S ∧
    ∀ H : Set (Lattice 2), AddSubmonoid.closure H = S → G ⊆ H

/-- [source] CLS2011 [locator] Exercise1.1.15, p.23.
[relation] an actual semigroup equivalence and the induced equivariant point equivalence.
[status] statement; unproved [scope] the torus map is the transpose/contravariant map
on character coordinates, and the affine equations coincide in the fixed ambient space. -/
def exercise1_1_15Statement (φ : Lattice n ≃+ Lattice n) (A : Fin s → Lattice n) : Prop :=
  monomialVariety (fun i => φ (A i)) = monomialVariety A ∧
  ∃ e : generatedSemigroup A ≃+ generatedSemigroup (fun i => φ (A i)),
    (∀ a, (e a : Lattice n) = φ (a : Lattice n)) ∧
    ∃ E : SemigroupPoint ℂ (generatedSemigroup (fun i => φ (A i))) ≃
        SemigroupPoint ℂ (generatedSemigroup A),
      (∀ p, E p = mapPoint e.toAddMonoidHom p) ∧
      ∀ z p,
        E (torusAction (generatedSemigroup (fun i => φ (A i))) z p) =
          torusAction (generatedSemigroup A)
            (LatticeTorusStatements.torusMap φ.toAddMonoidHom z) (E p)

/-- [source] CLS2011 [locator] Examples1.1.4,1.1.15, pp.12,18.
[relation] actual cusp exponent configuration.
[status] definition [scope] coordinates are ordered (t^2,t^3). -/
def cuspConfiguration : Fin 2 → Lattice 1 := ![![2], ![3]]

/-- [source] CLS2011 [locator] Example1.1.4, p.12.
[relation] the specified cusp, its ideal, toric structure and failure of normality.
[status] statement; unproved [scope] normality is the independent coordinate-ring predicate. -/
def example1_1_4Statement : Prop :=
  let V := monomialVariety cuspConfiguration
  let I : Ideal (MvPolynomial (Fin 2) ℂ) :=
    Ideal.span {MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 ^ 2}
  V = MvPolynomial.zeroLocus ℂ I ∧
    MvPolynomial.vanishingIdeal ℂ V = I ∧
    Nonempty (AffineToricStructure V 1) ∧ ¬ IsNormalAffineVariety V

/-- [source] CLS2011 [locator] Example1.1.5, p.12; Example1.1.18, p.19.
[relation] the original example's equation xy-zw, with the original coordinate order.
[status] statement; unproved [scope] the inconsistent xz-yw in the p.16 list is recorded
separately in the discrepancy ledger and is not silently substituted here. -/
def example1_1_5Statement : Prop :=
  let V := monomialVariety quadricConfiguration
  let I : Ideal (MvPolynomial (Fin 4) ℂ) :=
    Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 * MvPolynomial.X 3}
  V = MvPolynomial.zeroLocus ℂ I ∧ MvPolynomial.vanishingIdeal ℂ V = I ∧
    Nonempty (AffineToricStructure V 3) ∧ IsNormalAffineVariety V

/-- [source] CLS2011 [locator] Example1.1.6, pp.12--13.
[relation] the actual rational normal cone and dense-torus locus.
[status] statement; unproved [scope] d>0; the separate Exercise1.1.1 target provides all minors. -/
def example1_1_6Statement (d : ℕ) : Prop :=
  0 < d → Nonempty (AffineToricStructure (rationalNormalCone d) 2) ∧
    rationalNormalCone d = Set.range (degreeParametrization d) ∧
    Set.range (parametrization (degreeConfiguration d)) =
      {x | x ∈ rationalNormalCone d ∧ ∀ i, x i ≠ 0} ∧
    (Ideal.span (degreeMinors d)).IsPrime

/-- [source] CLS2011 [locator] Example1.1.12, p.17.
[relation] polynomial/semigroup-algebra isomorphism with its generator formula.
[status] statement; unproved [scope] the finite coordinate monoid N^n is explicit. -/
def example1_1_12Statement : Prop :=
  ∃ e : AddMonoidAlgebra ℂ (Fin n → ℕ) ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ,
    ∀ i : Fin n, e (chi (Pi.single i 1)) = MvPolynomial.X i

/-- [source] CLS2011 [locator] Example1.1.13, p.17; Example1.0.2, p.4.
[relation] actual closed affine model of the torus using inverse-coordinate pairs.
[status] definition [scope] the two halves are ordered coordinates and inverses. -/
def splitTorusVariety (n : ℕ) : Set (Fin (n+n) → ℂ) :=
  {x | ∀ i : Fin n, x (Fin.castAdd n i) * x (Fin.natAdd n i) = 1}

/-- [source] CLS2011 [locator] Example1.1.13, p.17.
[relation] the actual coordinate-ring realization of C[M] and its torus.
[status] statement; unproved [scope] C[M] is the Laurent-polynomial algebra in these coordinates. -/
def example1_1_13Statement : Prop :=
  Nonempty (AffineToricStructure (splitTorusVariety n) n) ∧
    Nonempty (CoordinateRing (splitTorusVariety n) ≃ₐ[ℂ]
      AddMonoidAlgebra ℂ (Lattice n)) ∧
    AddSubmonoid.closure {a : Lattice n | ∃ i : Fin n,
      a = Pi.single i 1 ∨ a = -(Pi.single i 1)} = ⊤

/-- [source] CLS2011 [locator] Example1.1.15, p.18.
[relation] explicit semigroup description and cusp quotient algebra.
[status] statement; unproved [scope] the omitted exponent 1 is part of the description. -/
def example1_1_15Statement : Prop :=
  (∀ a : Lattice 1, a ∈ generatedSemigroup cuspConfiguration ↔ a 0 = 0 ∨ 2 ≤ a 0) ∧
  Nonempty (AddMonoidAlgebra ℂ (generatedSemigroup cuspConfiguration) ≃ₐ[ℂ]
    (MvPolynomial (Fin 2) ℂ ⧸
      Ideal.span ({MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 ^ 2} :
        Set (MvPolynomial (Fin 2) ℂ))))

/-- [source] CLS2011 [locator] Example1.1.18, pp.19--20, and Exercise1.1.5, p.21.
[relation] coordinate algebra and all lattice points in the drawn cone.
[status] statement; unproved [scope] the figure's mathematical content is exact; no drawing is a Lean goal. -/
def example1_1_18Statement : Prop :=
  exercise1_1_5Statement ∧
    Nonempty (CoordinateRing (monomialVariety quadricConfiguration) ≃ₐ[ℂ]
      AddMonoidAlgebra ℂ (generatedSemigroup quadricConfiguration))

end Toric.CLS.Chapter01.Section11
