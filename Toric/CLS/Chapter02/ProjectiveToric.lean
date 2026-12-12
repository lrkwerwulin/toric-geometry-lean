module
public import Toric.CLS.Chapter02.ProjectiveBasics
public import Toric.CLS.Chapter02.Polytopes
public import Toric.CLS.Chapter01.NormalityExercises

/-!
# CLS §2.1: projective monomial varieties

The points are actual mathlib projectivizations.  Monomial images are constructed
from the already defined character vectors, and their closures use the actual
homogeneous vanishing ideal.  Toricity is independently defined by an open dense
torus with a regular inverse and a jointly regular extending action.  In
particular it is not defined as being a monomial closure.

The affine chart model keeps s normalized coordinates, the ith equal to 1.
Thus the difference configuration includes its zero column; the standard
coordinate-deletion comparison is provided in ProjectiveBasics.

All declarations ending in Statement are unproved propositions.  Construction
proofs below establish only elementary well-typedness of specified maps.
No source theorem is installed as an axiom or typeclass assumption.
-/

@[expose] public noncomputable section
open scoped BigOperators
open Toric.CLS.Chapter01

namespace Toric.CLS.Chapter02.ProjectiveToric

variable {n m r s t : ℕ}

/-- [source] CLS2011 [locator] §2.1, pp.54--55; Definition 1.1.3.
[relation] homogeneous-equation definition of a relative projective open set.
[status] definition [scope] the subset condition is part of the displayed difference. -/
def ProjectiveZariskiOpenIn (V U : Set (ProjectivePoint s)) : Prop :=
  ∃ I : Ideal (ProjectivePolynomial s), U = V \ projectiveZeroLocus I

/-- [source] CLS2011 [locator] §2.1, pp.54--55, torus morphisms to projective space.
[relation] actual local Laurent ratios for all coordinates of one target chart.
[status] definition [scope] H specifies a source principal neighborhood, and the denominator is nonzero throughout it. -/
def RegularTorusToProjective (f : Torus ℂ n → ProjectivePoint s) : Prop :=
  ∀ z : Torus ℂ n, ∃ j : Fin s,
    ∃ F : Fin s → AddMonoidAlgebra ℂ (Lattice n),
    ∃ G H : AddMonoidAlgebra ℂ (Lattice n),
      evaluateLaurent z H ≠ 0 ∧
      ∀ w : Torus ℂ n, evaluateLaurent w H ≠ 0 →
        (f w).rep j ≠ 0 ∧ evaluateLaurent w G ≠ 0 ∧
          ∀ i : Fin s, ((f w).rep i / (f w).rep j) * evaluateLaurent w G =
            evaluateLaurent w (F i)

/-- [source] CLS2011 [locator] §2.1, p.54, algebraic torus action.
[relation] polynomials in projective coordinates with actual Laurent-polynomial coefficients.
[status] definition [scope] the first index is the torus rank and the second the number of projective coordinates. -/
abbrev TorusProjectivePolynomial (n s : ℕ) :=
  MvPolynomial (Fin s) (AddMonoidAlgebra ℂ (Lattice n))

/-- [source] CLS2011 [locator] §2.1, p.54, coordinatewise algebraic action.
[relation] actual evaluation of the mixed Laurent/homogeneous polynomial.
[status] definition [scope] scalar evaluation itself need not descend; zero loci and equal-degree ratios do. -/
def mixedEval (z : Torus ℂ n) (x : Fin s → ℂ)
    (F : TorusProjectivePolynomial n s) : ℂ :=
  MvPolynomial.eval₂ (evaluateLaurent z).toRingHom x F

/-- [source] CLS2011 [locator] Definition 1.1.3 extended in §2.1, pp.54--55.
[relation] jointly regular action in actual product coordinates, not just separate regularity.
[status] definition [scope] F and G have a common homogeneous degree in projective coordinates; H is an independent homogeneous neighborhood equation. -/
def RegularTorusProjectiveAction (V : Set (ProjectivePoint s))
    (act : Torus ℂ n → V → V) : Prop :=
  ∀ (z : Torus ℂ n) (p : V), ∃ j : Fin s, ∃ d e : ℕ,
    ∃ F : Fin s → TorusProjectivePolynomial n s,
    ∃ G H : TorusProjectivePolynomial n s,
      (∀ i, (F i).IsHomogeneous d) ∧ G.IsHomogeneous d ∧ H.IsHomogeneous e ∧
      mixedEval z p.val.rep H ≠ 0 ∧
      ∀ (w : Torus ℂ n) (q : V), mixedEval w q.val.rep H ≠ 0 →
        (act w q).val.rep j ≠ 0 ∧ mixedEval w q.val.rep G ≠ 0 ∧
          ∀ i : Fin s,
            ((act w q).val.rep i / (act w q).val.rep j) *
                mixedEval w q.val.rep G = mixedEval w q.val.rep (F i)

/-- [source] CLS2011 [locator] §2.1, pp.54--55; Definition 1.1.3, p.12.
[relation] independent geometric toric structure in projective coordinates.
[status] structure definition [scope] normality is not assumed; embedding, inverse, and extending action are all actual maps with explicit algebraicity. -/
structure ProjectiveToricStructure (V : Set (ProjectivePoint s)) (n : ℕ) where
  variety : IsIrreducibleProjectiveVariety V
  embedding : Torus ℂ n → ProjectivePoint s
  embedding_mem : ∀ z, embedding z ∈ V
  embedding_injective : Function.Injective embedding
  embedding_regular : RegularTorusToProjective embedding
  torus_open : ProjectiveZariskiOpenIn V (Set.range embedding)
  torus_dense : projectiveClosure (Set.range embedding) = V
  inverse : Set.range embedding → Torus ℂ n
  inverse_left : ∀ z, inverse ⟨embedding z, ⟨z, rfl⟩⟩ = z
  inverse_right : ∀ p, embedding (inverse p) = p.val
  inverse_regular : ∀ j : Fin n,
    RegularProjectiveScalarOn (Set.range embedding) (fun p => (inverse p j : ℂ))
  inverse_inverse_regular : ∀ j : Fin n,
    RegularProjectiveScalarOn (Set.range embedding)
      (fun p => (((inverse p j)⁻¹ : ℂˣ) : ℂ))
  act : Torus ℂ n → V → V
  one_act : ∀ p, act 1 p = p
  mul_act : ∀ z w p, act (z * w) p = act z (act w p)
  extends_translation : ∀ z w,
    (act z ⟨embedding w, embedding_mem w⟩).val = embedding (z * w)
  act_regular : RegularTorusProjectiveAction V act

/-- [source] CLS2011 [locator] Proposition 2.1.2, p.55.
[relation] forget the chosen coordinates of the distinguished torus.
[status] definition [scope] this is not defined through the classification by monomial images. -/
def IsProjectiveToricVariety (V : Set (ProjectivePoint s)) : Prop :=
  ∃ n : ℕ, Nonempty (ProjectiveToricStructure V n)

/-- [source] CLS2011 [locator] §2.1, p.61, normality on affine pieces.
[relation] actual chart normality with irreducibility of the projective variety.
[status] definition [scope] only nonempty charts must be normal; independence from the chosen affine cover is a separate bridge. -/
def IsNormalProjectiveVariety (V : Set (ProjectivePoint s)) : Prop :=
  IsIrreducibleProjectiveVariety V ∧
    ∀ i : Fin s, (affinePiece V i).Nonempty → IsNormalAffineVariety (affinePiece V i)

/-- [source] CLS2011 [locator] §2.1, p.61, projective normality.
[relation] normality of the actual affine cone of the given embedding.
[status] definition [scope] embedding-dependent; no intrinsic normality equivalence is assumed. -/
def IsProjectivelyNormal (V : Set (ProjectivePoint s)) : Prop :=
  IsIrreducibleProjectiveVariety V ∧ IsNormalAffineVariety (projectiveAffineCone V)

/-- [source] CLS2011 [locator] Exercise 2.1.8, p.62; Theorem 2.4.3, p.87.
[relation] smoothness of all actual affine coordinate charts.
[status] definition [scope] reducible projective varieties are allowed; an empty chart imposes no condition. -/
def IsSmoothProjectiveVariety (V : Set (ProjectivePoint s)) : Prop :=
  IsProjectiveVariety V ∧
    ∀ i : Fin s, (affinePiece V i).Nonempty → IsSmoothVariety (affinePiece V i)

/-- [source] CLS2011 [locator] (2.1.2), p.55.
[relation] actual class of the nonzero vector of monomial characters.
[status] construction [scope] nonempty configuration is explicit; the only proof here uses that a character value is a unit. -/
def projectiveMonomialPoint (A : Fin s → Lattice n) (hs : 0 < s)
    (z : Torus ℂ n) : ProjectivePoint s :=
  projectiveMk (parametrization A z) (by
    intro h
    have hi := congrFun h (⟨0, hs⟩ : Fin s)
    exact (Units.ne_zero (character (A ⟨0, hs⟩) z)) hi)

/-- [source] CLS2011 [locator] Definition 2.1.1 and (2.1.2), p.55.
[relation] image relation using the very same character vector and quotient map.
[status] definition [scope] defined without a nonempty-index choice; when s=0 there is no nonzero representative. -/
def projectiveMonomialImage (A : Fin s → Lattice n) : Set (ProjectivePoint s) :=
  {p | ∃ z : Torus ℂ n, ∃ hz : parametrization A z ≠ 0,
    projectiveMk (parametrization A z) hz = p}

/-- [source] CLS2011 [locator] Definition 2.1.1, p.55.
[relation] actual homogeneous-equation closure of the specified monomial image.
[status] definition [scope] no toricity, normality, or dimension claim is built into the definition. -/
def projectiveMonomialClosure (A : Fin s → Lattice n) : Set (ProjectivePoint s) :=
  projectiveClosure (projectiveMonomialImage A)

/-- [source] CLS2011 [locator] Definition 2.1.1, p.55.
[relation] compatibility of the proof-independent image relation with the explicit nonempty point map.
[status] statement; unproved [scope] the source's implicit nonempty configuration is made explicit. -/
def projectiveMonomialImageRangeStatement (A : Fin s → Lattice n) (hs : 0 < s) : Prop :=
  projectiveMonomialImage A = Set.range (projectiveMonomialPoint A hs)

/-- [source] CLS2011 [locator] Definition 2.1.1, p.55, boundary convention.
[relation] honest zero-coordinate behavior of the actual projectivization model.
[status] statement; unproved [scope] the printed P^(s−1) construction is only used when s>0. -/
def emptyConfigurationStatement (A : Fin 0 → Lattice n) : Prop :=
  projectiveMonomialImage A = ∅ ∧ projectiveMonomialClosure A = ∅

/-- [source] CLS2011 [locator] §2.1, p.54, torus of projective space.
[relation] actual all-nonzero-coordinate locus.
[status] definition [scope] invariance under a different representative is an explicit statement below. -/
def projectiveTorusLocus (s : ℕ) : Set (ProjectivePoint s) :=
  {p | ∀ i : Fin s, p.rep i ≠ 0}

/-- [source] CLS2011 [locator] §2.1, p.54, extending coordinatewise torus action.
[relation] actual projective class after multiplying each coordinate by its specified unit.
[status] construction [scope] the nonzero-vector proof does not assert any regularity or action law. -/
def diagonalProjectiveAction (z : Torus ℂ s) (p : ProjectivePoint s) : ProjectivePoint s :=
  projectiveMk (fun i => (z i : ℂ) * p.rep i) (by
    intro h
    apply p.rep_ne_zero
    funext i
    have hi : (z i : ℂ) * p.rep i = 0 := congrFun h i
    exact (mul_eq_zero.mp hi).resolve_left (Units.ne_zero (z i)))

/-- [source] CLS2011 [locator] §2.1, p.54, projective action well-definedness.
[relation] same action on every representative and the exact identity/composition laws.
[status] statement; unproved [scope] all projective points, not only the dense torus. -/
def diagonalActionWellDefinedStatement (z w : Torus ℂ s) (p : ProjectivePoint s) : Prop :=
  diagonalProjectiveAction 1 p = p ∧
    diagonalProjectiveAction (z * w) p =
      diagonalProjectiveAction z (diagonalProjectiveAction w p) ∧
    ∀ (x : Fin s → ℂ) (hx : x ≠ 0), projectiveMk x hx = p →
      ∀ hy : (fun i => (z i : ℂ) * x i) ≠ 0,
        diagonalProjectiveAction z p = projectiveMk (fun i => (z i : ℂ) * x i) hy

/-- [source] CLS2011 [locator] §2.1, p.54, diagonal subtorus.
[relation] the specified diagonal group homomorphism.
[status] construction [scope] its injectivity and kernel identification are stated separately. -/
def diagonalTorusEmbedding (s : ℕ) : ℂˣ →* Torus ℂ s where
  toFun z _ := z
  map_one' := rfl
  map_mul' _ _ := rfl

/-- [source] CLS2011 [locator] exact torus sequence before (2.1.1), p.54.
[relation] normalize at coordinate zero, as an actual group homomorphism.
[status] construction [scope] source has n+1 coordinates and target n coordinates. -/
def projectiveTorusProjection (n : ℕ) : Torus ℂ (n + 1) →* Torus ℂ n where
  toFun z i := z i.succ * (z 0)⁻¹
  map_one' := by funext i; simp
  map_mul' z w := by funext i; simp [mul_comm, mul_left_comm, mul_assoc]

/-- [source] CLS2011 [locator] §2.1, p.54, standard torus coordinates [1:t_1:...:t_n].
[relation] zero exponent followed by the n standard coordinate exponents.
[status] definition [scope] a configuration with n+1 columns, including n=0. -/
def standardProjectiveConfiguration (n : ℕ) : Fin (n + 1) → Lattice n :=
  fun i j => if i.val = j.val + 1 then 1 else 0

/-- [source] CLS2011 [locator] §2.1, p.54.
[relation] actual monomial realization of the standard projective torus.
[status] definition [scope] uses the previously specified nonzero character-vector map. -/
def ambientTorusEmbedding (n : ℕ) : Torus ℂ n → ProjectivePoint (n + 1) :=
  projectiveMonomialPoint (standardProjectiveConfiguration n) (Nat.zero_lt_succ n)

/-- [source] CLS2011 [locator] §2.1, pp.54--55, exact torus sequence.
[relation] exactness and actual projective quotient compatibility.
[status] statement; unproved [scope] the diagonal is one-dimensional even when the quotient rank is zero. -/
def ambientTorusExactSequenceStatement (n : ℕ) : Prop :=
  Function.Injective (diagonalTorusEmbedding (n + 1)) ∧
    Function.Surjective (projectiveTorusProjection n) ∧
    (projectiveTorusProjection n).ker = (diagonalTorusEmbedding (n + 1)).range ∧
    LatticeTorusStatements.HasLaurentCoordinates (projectiveTorusProjection n) ∧
    ∀ z : Torus ℂ (n + 1), ∀ hz : (fun i => (z i : ℂ)) ≠ 0,
      ambientTorusEmbedding n (projectiveTorusProjection n z) =
        projectiveMk (fun i => (z i : ℂ)) hz

/-- [source] CLS2011 [locator] §2.1, p.54, P^n as a toric variety.
[relation] geometric toric structure tied to the actual standard monomial embedding and coordinate action.
[status] statement; unproved [scope] the whole projective space and all n≥0. -/
def projectiveSpaceToricStatement (n : ℕ) : Prop :=
  Set.range (ambientTorusEmbedding n) = projectiveTorusLocus (n + 1) ∧
    ∃ d : ProjectiveToricStructure (Set.univ : Set (ProjectivePoint (n + 1))) n,
      d.embedding = ambientTorusEmbedding n ∧
      ∀ (z : Torus ℂ (n + 1)) (p : (Set.univ : Set (ProjectivePoint (n + 1)))),
        (d.act (projectiveTorusProjection n z) p).val = diagonalProjectiveAction z p.val

/-- [source] CLS2011 [locator] (2.1.1), p.55.
[relation] actual sum-of-coordinates homomorphism on the character lattice.
[status] construction [scope] all finite ranks, including rank zero. -/
def degreeSum (s : ℕ) : Lattice s →+ ℤ where
  toFun a := ∑ i, a i
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

/-- [source] CLS2011 [locator] (2.1.1), p.55.
[relation] actual kernel of the diagonal restriction on characters.
[status] definition [scope] the ambient projective torus with s coordinates has this character lattice when s>0. -/
def zeroSumLattice (s : ℕ) : AddSubgroup (Lattice s) := (degreeSum s).ker

/-- [source] CLS2011 [locator] cocharacter quotient following (2.1.1), p.55.
[relation] actual diagonal lattice homomorphism.
[status] construction [scope] its range, not a real linear span, defines the integral quotient. -/
def diagonalLatticeMap (s : ℕ) : ℤ →+ Lattice s where
  toFun a _ := a
  map_zero' := rfl
  map_add' _ _ := rfl

/-- [source] CLS2011 [locator] cocharacter lattice after (2.1.1), p.55.
[relation] actual quotient by the integral diagonal subgroup.
[status] definition [scope] when s=n+1 this is free of rank n. -/
abbrev projectiveCocharacterLattice (s : ℕ) :=
  (Lattice s) ⧸ (diagonalLatticeMap s).range

/-- [source] CLS2011 [locator] (2.1.1), p.55.
[relation] canonical coordinate identification and pullback of the same torus characters.
[status] statement; unproved [scope] the first exponent is minus the sum of all remaining exponents. -/
def ambientCharacterLatticeStatement (n : ℕ) : Prop :=
  ∃ e : Lattice n ≃+ zeroSumLattice (n + 1),
    (∀ a, (e a).val 0 = -(∑ i, a i) ∧ ∀ i : Fin n, (e a).val i.succ = a i) ∧
    ∀ (a : Lattice n) (z : Torus ℂ (n + 1)),
      character (e a).val z = character a (projectiveTorusProjection n z)

/-- [source] CLS2011 [locator] cocharacters and (2.1.1), p.55.
[relation] specified quotient map and natural character/cocharacter pairing.
[status] statement; unproved [scope] equality on representatives also asserts well-definedness of the inherited pairing. -/
def ambientCocharacterLatticeStatement (n : ℕ) : Prop :=
  ∃ e : projectiveCocharacterLattice (n + 1) ≃+ Lattice n,
    (∀ v : Lattice (n + 1), e (QuotientAddGroup.mk v) =
      fun i => v i.succ - v 0) ∧
    ∀ (a : zeroSumLattice (n + 1)) (v w : Lattice (n + 1)),
      (QuotientAddGroup.mk v : projectiveCocharacterLattice (n + 1)) =
        QuotientAddGroup.mk w → pairing a.val v = pairing a.val w

/-- [source] CLS2011 [locator] Z′A before Proposition 2.1.6, p.58.
[relation] image of the actual zero-sum coefficient subgroup under the configuration map.
[status] definition [scope] no full-rank or primitive-parametrization assumption. -/
def differenceLattice (A : Fin s → Lattice n) : AddSubgroup (Lattice n) :=
  (zeroSumLattice s).map (configurationMap A)

/-- [source] CLS2011 [locator] §2.1, p.60, P=Conv(A).
[relation] actual real convex hull of the realized lattice columns.
[status] definition [scope] repeated columns are allowed and the empty configuration gives the empty hull. -/
def configurationPolytope (A : Fin s → Lattice n) : Set (RealSpace n) :=
  convexHull ℝ (Set.range (fun i => realize (A i)))

/-- [source] CLS2011 [locator] Proposition 2.1.4(d), p.56.
[relation] positive integral constant-height hyperplane.
[status] definition [scope] k>0 is essential; hyperplanes through the origin are excluded. -/
def HasPositiveHeight (A : Fin s → Lattice n) : Prop :=
  ∃ u : Lattice n, ∃ k : ℕ, 0 < k ∧ ∀ i : Fin s, pairing (A i) u = (k : ℤ)

/-- [source] CLS2011 [locator] Proposition 2.1.2 and Proposition 2.1.6(a), pp.55,58.
[relation] actual geometric torus, its intrinsic lattice, and the same coordinate character ratios.
[status] statement; unproved [scope] the configuration is nonempty; avoids replacing a finite-index character subgroup by its ambient lattice. -/
def projectiveToricRealizationStatement (A : Fin s → Lattice n) : Prop :=
  0 < s → ∃ r : ℕ, ∃ d : ProjectiveToricStructure (projectiveMonomialClosure A) r,
    ∃ e : Lattice r ≃+ differenceLattice A,
      Set.range d.embedding = projectiveMonomialImage A ∧
      ∀ i j : Fin s, ∃ a : Lattice r, (e a).val = A i - A j ∧
        ∀ z : Torus ℂ r,
          normalizedRepresentative j (d.embedding z) i = (character a z : ℂ)

/-- [source] CLS2011 [locator] Proposition 2.1.2, p.55.
[relation] independent geometric toricity and the actual affine-span dimension.
[status] statement; unproved [scope] nonempty A is the source's implicit condition for P^(s−1). -/
def proposition2_1_2Statement (A : Fin s → Lattice n) : Prop :=
  0 < s → projectiveToricRealizationStatement A ∧
    projectiveDimension (projectiveMonomialClosure A) =
      Polytopes.polytopeDimension (configurationPolytope A)

/-- [source] CLS2011 [locator] Proposition 2.1.4, pp.56--57.
[relation] all four original conditions, using the actual cone, homogeneous ideal, and integral height.
[status] statement; unproved [scope] no unmentioned normality or full-dimensionality assumption. -/
def proposition2_1_4Statement (A : Fin s → Lattice n) : Prop :=
  0 < s →
    (monomialVariety A = projectiveAffineCone (projectiveMonomialClosure A) ↔
      toricIdeal (k := ℂ) A = projectiveVanishingIdeal (projectiveMonomialClosure A)) ∧
    (toricIdeal (k := ℂ) A = projectiveVanishingIdeal (projectiveMonomialClosure A) ↔
      (toricIdeal (k := ℂ) A).IsHomogeneous (standardGrading s)) ∧
    ((toricIdeal (k := ℂ) A).IsHomogeneous (standardGrading s) ↔ HasPositiveHeight A)

/-- [source] CLS2011 [locator] Proposition 2.1.6, pp.58--59.
[relation] intrinsic character lattice and both dimension alternatives of the source.
[status] statement; unproved [scope] rank drop is stated as dim+1=rank, avoiding ambiguous truncated subtraction. -/
def proposition2_1_6Statement (A : Fin s → Lattice n) : Prop :=
  0 < s → projectiveToricRealizationStatement A ∧
    projectiveDimension (projectiveMonomialClosure A) = Module.finrank ℤ (differenceLattice A) ∧
    Module.finrank ℤ (differenceLattice A) = Polytopes.polytopeDimension (configurationPolytope A) ∧
    ((toricIdeal (k := ℂ) A).IsHomogeneous (standardGrading s) →
      projectiveDimension (projectiveMonomialClosure A) + 1 =
        Module.finrank ℤ (configurationLattice A)) ∧
    (¬ (toricIdeal (k := ℂ) A).IsHomogeneous (standardGrading s) →
      projectiveDimension (projectiveMonomialClosure A) =
        Module.finrank ℤ (configurationLattice A))

/-- [source] CLS2011 [locator] §2.1, p.58, A×{1}.
[relation] specified last-coordinate homogenization in the actual lattice Z^(n+1).
[status] definition [scope] the original n coordinates are unchanged and the last coordinate is one. -/
def homogenizedConfiguration (A : Fin s → Lattice n) : Fin s → Lattice (n + 1) :=
  fun i j => if h : j.val < n then A i ⟨j.val, h⟩ else 1

/-- [source] CLS2011 [locator] §2.1, p.58, T_N×C*.
[relation] actual product-torus point in the same last-coordinate convention.
[status] definition [scope] no choice of an isomorphic torus is substituted. -/
def extendedTorusPoint (z : Torus ℂ n) (u : ℂˣ) : Torus ℂ (n + 1) :=
  fun j => if h : j.val < n then z ⟨j.val, h⟩ else u

/-- [source] CLS2011 [locator] (2.1.4) and preceding paragraph, p.58.
[relation] exact character formula, same projective image, and actual affine cone.
[status] statement; unproved [scope] nonempty configuration; arbitrary original affine ideal. -/
def homogenizationStatement (A : Fin s → Lattice n) : Prop :=
  0 < s →
    (∀ (z : Torus ℂ n) (u : ℂˣ) (i : Fin s),
      character (homogenizedConfiguration A i) (extendedTorusPoint z u) =
        u * character (A i) z) ∧
    projectiveMonomialClosure (homogenizedConfiguration A) = projectiveMonomialClosure A ∧
    monomialVariety (homogenizedConfiguration A) = projectiveAffineCone (projectiveMonomialClosure A)

/-- [source] CLS2011 [locator] §2.1, pp.59--60, difference configuration A_i.
[relation] actual lattice differences, including the zero column at i.
[status] definition [scope] retaining that coordinate matches the normalized s-coordinate affine chart. -/
def differenceConfiguration (A : Fin s → Lattice n) (i : Fin s) : Fin s → Lattice n :=
  fun j => A j - A i

/-- [source] CLS2011 [locator] Proposition 2.1.8, p.60.
[relation] actual finitely generated additive semigroup of all differences at i.
[status] definition [scope] generatedSemigroup is the existing exponent-map image, not an unverified saturation. -/
abbrev chartSemigroup (A : Fin s → Lattice n) (i : Fin s) :=
  generatedSemigroup (differenceConfiguration A i)

/-- [source] CLS2011 [locator] Proposition 2.1.8, p.60.
[relation] actual character χ^(m_j−m_i) in the ith chart semigroup algebra.
[status] construction [scope] membership follows only from the specified generator map. -/
def chartCharacter (A : Fin s → Lattice n) (i j : Fin s) :
    AddMonoidAlgebra ℂ (chartSemigroup A i) :=
  chi ⟨differenceConfiguration A i j, generator_mem (differenceConfiguration A i) j⟩

/-- [source] CLS2011 [locator] Proposition 2.1.8, p.60; official erratum for A⊂M.
[relation] exact normalized-chart equality, geometric isomorphism, and canonical coordinate algebra identification.
[status] statement; unproved [scope] the actual lattice hypothesis replaces the printed M_R typo; no full-rank assumption. -/
def proposition2_1_8Statement (A : Fin s → Lattice n) (i : Fin s) : Prop :=
  affinePiece (projectiveMonomialClosure A) i = monomialVariety (differenceConfiguration A i) ∧
    (∃ e : ProjectiveAffineIso (projectiveChart (projectiveMonomialClosure A) i)
        (monomialVariety (differenceConfiguration A i)),
      ∀ p, (e.toEquiv p).val = normalizedRepresentative i p.val) ∧
    (∃ e : CoordinateRing (affinePiece (projectiveMonomialClosure A) i) ≃ₐ[ℂ]
        AddMonoidAlgebra ℂ (chartSemigroup A i),
      ∀ j : Fin s, e (Ideal.Quotient.mk
        (MvPolynomial.vanishingIdeal ℂ (affinePiece (projectiveMonomialClosure A) i))
          (MvPolynomial.X j)) = chartCharacter A i j) ∧
    IsAffineToricVariety (affinePiece (projectiveMonomialClosure A) i)

/-- [source] CLS2011 [locator] paragraph after Proposition 2.1.8, p.60.
[relation] the same difference lattice is generated on every affine chart.
[status] statement; unproved [scope] the zero column has no effect on the generated group. -/
def chartLatticeStatement (A : Fin s → Lattice n) (i : Fin s) : Prop :=
  configurationLattice (differenceConfiguration A i) = differenceLattice A

/-- [source] CLS2011 [locator] (2.1.6)--(2.1.7), p.60.
[relation] the actual intersection of two projective principal charts.
[status] definition [scope] i=j gives the original chart, as it should. -/
def projectiveChartOverlap (V : Set (ProjectivePoint s)) (i j : Fin s) :
    Set (ProjectivePoint s) :=
  {p | p ∈ V ∧ p.rep i ≠ 0 ∧ p.rep j ≠ 0}

/-- [source] CLS2011 [locator] (2.1.6), p.60.
[relation] actual auxiliary-coordinate graph realizing inversion of the jth normalized coordinate.
[status] definition [scope] a closed affine realization, not the coordinate ring of a nonclosed ambient subset. -/
def chartOverlapGraph (A : Fin s → Lattice n) (i j : Fin s) : Set (Fin (s + 1) → ℂ) :=
  principalOpenGraph (affinePiece (projectiveMonomialClosure A) i) (MvPolynomial.X j)

/-- [source] CLS2011 [locator] (2.1.6), p.60.
[relation] actual localization at the specified chart character.
[status] definition [scope] when i=j this is localization at χ^0=1. -/
abbrev ChartOverlapLocalization (A : Fin s → Lattice n) (i j : Fin s) :=
  Localization.Away (chartCharacter A i j)

/-- [source] CLS2011 [locator] (2.1.6)--(2.1.7), p.60.
[relation] specified inverse graph, localization, and transition of normalized coordinates.
[status] statement; unproved [scope] all original coordinates and the added inverse coordinate are matched by one algebra isomorphism. -/
def chartOverlapStatement (A : Fin s → Lattice n) (i j : Fin s) : Prop :=
  (∃ e : CoordinateRing (chartOverlapGraph A i j) ≃ₐ[ℂ] ChartOverlapLocalization A i j,
    (∀ l : Fin s,
      e (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ (chartOverlapGraph A i j))
        (MvPolynomial.X l.castSucc)) =
          algebraMap (AddMonoidAlgebra ℂ (chartSemigroup A i))
            (ChartOverlapLocalization A i j) (chartCharacter A i l)) ∧
    e (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ (chartOverlapGraph A i j))
      (MvPolynomial.X (Fin.last s))) *
      algebraMap (AddMonoidAlgebra ℂ (chartSemigroup A i))
        (ChartOverlapLocalization A i j) (chartCharacter A i j) = 1) ∧
  (∃ e : ProjectiveAffineIso (projectiveChartOverlap (projectiveMonomialClosure A) i j)
      (chartOverlapGraph A i j),
    ∀ p, (∀ l : Fin s, (e.toEquiv p).val l.castSucc = normalizedRepresentative i p.val l) ∧
      (e.toEquiv p).val (Fin.last s) = (normalizedRepresentative i p.val j)⁻¹) ∧
  ∀ p ∈ projectiveChartOverlap (projectiveMonomialClosure A) i j,
    normalizedRepresentative j p = fun l =>
      normalizedRepresentative i p l / normalizedRepresentative i p j

/-- [source] CLS2011 [locator] Proposition 2.1.9, p.61.
[relation] the actual vertex-indexed affine cover, including the stronger chart containment from the proof.
[status] statement; unproved [scope] duplicate columns are allowed; being a vertex refers to the realized configuration point. -/
def proposition2_1_9Statement (A : Fin s → Lattice n) : Prop :=
  0 < s →
    (∀ p ∈ projectiveMonomialClosure A,
      ∃ j : Fin s, Polytopes.IsVertex (configurationPolytope A) (realize (A j)) ∧ p.rep j ≠ 0) ∧
    (∀ i : Fin s, ∃ j : Fin s,
      Polytopes.IsVertex (configurationPolytope A) (realize (A j)) ∧
      projectiveChart (projectiveMonomialClosure A) i ⊆
        projectiveChart (projectiveMonomialClosure A) j)

end Toric.CLS.Chapter02.ProjectiveToric
