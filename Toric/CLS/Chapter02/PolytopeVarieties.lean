module

public import Toric.CLS.Chapter02.ProjectiveToric
public import Toric.CLS.Chapter02.NormalFanExamples
public import Toric.CLS.Chapter01.Normality
public import Toric.Scheme

/-!
# CLS §2.3: polytope varieties and the specified affine gluing

Finite lattice-point enumerations and very ample dilations are explicit data.
Their existence is a conclusion to be proved, never an assumed global choice.
Every chart-algebra isomorphism fixes the images of the actual coordinate
classes. Overlaps use the closed graph of the reciprocal coordinate and the
actual localization map induced by inclusion of exponent semigroups.

Canonical toric isomorphisms are required to agree with the same torus
parametrizations. Consequently their meaning is stronger than the bare
existence of some isomorphism between varieties of the same dimension.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Toric.CLS.Chapter02.PolytopeVarieties

open Polytopes NormalFans ProjectiveToric
open Toric.ConeFaceStatements

variable {n s t : ℕ}

/-- [source] CLS2011 [locator] §2.3, p.75, the semigroups S_i.
[relation] the finite coordinate-difference configuration generates exactly the polytope's vertex semigroup.
[status] statement; unproved [scope] this comparison does not assume very ampleness. -/
def polytopeChartSemigroupStatement (P : Set (RealSpace n))
    (A : Fin s → Lattice n) (i : Fin s) : Prop :=
  IsLatticePointConfiguration P A →
    chartSemigroup A i = vertexSemigroup P (A i)

/-- [source] CLS2011 [locator] Theorem 2.3.1(a), pp.75--76, semigroup equality in the proof.
[relation] the actual chart semigroup equals the full lattice-point semigroup of the dual normal cone.
[status] statement; unproved [scope] ambient saturation in M is supplied by VeryAmple, rather than silently replaced by intrinsic saturation. -/
def veryAmpleVertexSemigroupStatement (P : Set (RealSpace n))
    (A : Fin s → Lattice n) (i : Fin s) : Prop :=
  VeryAmple P → FullDimensional P → IsLatticePointConfiguration P A →
    IsVertex P (realize (A i)) →
      chartSemigroup A i = latticePoints (dualCone (normalCone P {realize (A i)}))

/-- [source] CLS2011 [locator] Theorem 2.3.1(a), p.75, affine chart coordinates.
[relation] actual residue class of x_j/x_i in the normalized affine chart ring.
[status] definition [scope] the distinguished coordinate i has value one on the chart; no ring equality is assumed. -/
def chartCoordinateClass (V : Set (ProjectivePoint s)) (i j : Fin s) :
    CoordinateRing (affinePiece V i) :=
  Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ (affinePiece V i)) (MvPolynomial.X j)

/-- [source] CLS2011 [locator] Theorem 2.3.1(a), pp.75--76.
[relation] actual normalized chart, prescribed coordinate-algebra isomorphism, and the Spec isomorphism induced by that same ring map.
[status] statement; unproved [scope] all cone properties are conclusions; the C-algebra map sends the jth coordinate ratio to χ^(m_j-m_i). -/
def theorem_2_3_1a_Statement (P : Set (RealSpace n))
    (A : Fin s → Lattice n) (i : Fin s) : Prop :=
  VeryAmple P → FullDimensional P → IsLatticePointConfiguration P A →
    IsVertex P (realize (A i)) →
    let C := normalCone P {realize (A i)}
    let V := projectiveMonomialClosure A
    let S := latticePoints (dualCone C)
    RationalPolyhedral C ∧ StronglyConvex C ∧ coneDimension C = n ∧
      Chapter01.IsAffineVariety (affinePiece V i) ∧
      ∃ e : CoordinateRing (affinePiece V i) ≃ₐ[ℂ] AddMonoidAlgebra ℂ S,
        (∀ j : Fin s, ∃ h : A j - A i ∈ S,
          e (chartCoordinateClass V i j) = chi (k := ℂ) (⟨A j - A i, h⟩ : S)) ∧
        ∃ φ : Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)) ≅
            Spec (CommRingCat.of (CoordinateRing (affinePiece V i))),
          φ.hom = Spec.map (CommRingCat.ofHom e.toRingHom)

/-- [source] CLS2011 [locator] Theorem 2.3.1(b), pp.75--76.
[relation] the actual geometric torus embedding is the specified monomial map from T_N, with full character lattice M.
[status] statement; unproved [scope] existence and injectivity come from the independent toric-structure definition; equal rank alone is not substituted for equality of lattices. -/
def theorem_2_3_1b_Statement (P : Set (RealSpace n))
    (A : Fin s → Lattice n) : Prop :=
  VeryAmple P → FullDimensional P → IsLatticePointConfiguration P A →
    ∃ hs : 0 < s, ∃ D : ProjectiveToricStructure (projectiveMonomialClosure A) n,
      D.embedding = projectiveMonomialPoint A hs ∧ differenceLattice A = ⊤

/-- [source] CLS2011 [locator] §2.3, p.75, vertex affine cover; Equation (2.4.2), p.91.
[relation] each actual projective point lies in the chart of an actual vertex of P.
[status] statement; unproved [scope] the chart uses the same lattice-point enumeration as the projective embedding. -/
def polytopeVertexChartsCoverStatement (P : Set (RealSpace n))
    (A : Fin s → Lattice n) : Prop :=
  LatticePolytope P → IsLatticePointConfiguration P A →
    ∀ p ∈ projectiveMonomialClosure A, ∃ i : Fin s,
      IsVertex P (realize (A i)) ∧ p ∈ projectiveChart (projectiveMonomialClosure A) i

/-- [source] CLS2011 [locator] Proposition 2.3.13 and Equation (2.3.4), pp.82--83.
[relation] actual monomial localization under the prescribed identity-on-exponents inclusion.
[status] definition [scope] the algebra structure is induced by this same semigroup map; no arbitrary localization algebra is supplied. -/
def MonomialLocalization (C D : Cone n) (a : Lattice n) : Prop :=
  ∃ ha : a ∈ latticePoints (dualCone C),
    ∃ j : latticePoints (dualCone C) →+ latticePoints (dualCone D),
      (∀ b, (j b : Lattice n) = (b : Lattice n)) ∧
      letI : Algebra (AddMonoidAlgebra ℂ (latticePoints (dualCone C)))
          (AddMonoidAlgebra ℂ (latticePoints (dualCone D))) :=
        (algebraMapOf (k := ℂ) j).toRingHom.toAlgebra
      IsLocalization.Away (chi (k := ℂ) (⟨a, ha⟩ : latticePoints (dualCone C)))
        (AddMonoidAlgebra ℂ (latticePoints (dualCone D)))

/-- [source] CLS2011 [locator] Proposition 2.3.13, pp.82--83, cone identity and localizations.
[relation] the specified overlap cone is both the intersection and the appropriate exposed face; both canonical monomial localizations are required.
[status] statement; unproved [scope] i and j are different vertices in the same full lattice-point enumeration. -/
def vertexOverlapLocalizationsStatement (P : Set (RealSpace n))
    (A : Fin s → Lattice n) (i j : Fin s) : Prop :=
  VeryAmple P → FullDimensional P → IsLatticePointConfiguration P A →
    IsVertex P (realize (A i)) → IsVertex P (realize (A j)) → i ≠ j →
    let C := normalCone P {realize (A i)}
    let D := normalCone P {realize (A j)}
    let F := normalCone P (faceJoin P {realize (A i)} {realize (A j)})
    F = C ⊓ D ∧ F = exposedFace C (realPairing (realize (A j - A i))) ∧
      MonomialLocalization C F (A j - A i) ∧ MonomialLocalization D F (A i - A j)

/-- [source] CLS2011 [locator] Proposition 2.3.13, pp.82--83, the affine overlap.
[relation] the actual reciprocal-coordinate graph has the cone-overlap algebra with every generator prescribed.
[status] statement; unproved [scope] the last coordinate corresponds to χ^(m_i-m_j), so the inversion and the chosen direction of the inclusion are fixed. -/
def vertexOverlapCoordinateAlgebraStatement (P : Set (RealSpace n))
    (A : Fin s → Lattice n) (i j : Fin s) : Prop :=
  VeryAmple P → FullDimensional P → IsLatticePointConfiguration P A →
    IsVertex P (realize (A i)) → IsVertex P (realize (A j)) → i ≠ j →
    let V := projectiveMonomialClosure A
    let W := affineChartOverlap V i j
    let F := normalCone P (faceJoin P {realize (A i)} {realize (A j)})
    let S := latticePoints (dualCone F)
    Chapter01.IsAffineVariety W ∧
      (∃ E : ProjectiveAffineIso (projectiveChart V i ∩ projectiveChart V j) W,
        (∀ p, ∀ k : Fin s, (E.toEquiv p).val k.castSucc = normalizedRepresentative i p.val k) ∧
        (∀ p, (E.toEquiv p).val (Fin.last s) = (normalizedRepresentative i p.val j)⁻¹)) ∧
      ∃ e : CoordinateRing W ≃ₐ[ℂ] AddMonoidAlgebra ℂ S,
        (∀ k : Fin s, ∃ h : A k - A i ∈ S,
          e (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ W) (MvPolynomial.X k.castSucc)) =
            chi (k := ℂ) (⟨A k - A i, h⟩ : S)) ∧
        (∃ h : A i - A j ∈ S,
          e (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ W) (MvPolynomial.X (Fin.last s))) =
            chi (k := ℂ) (⟨A i - A j, h⟩ : S))

/-- [source] CLS2011 [locator] Equation (2.3.4), pp.82--83, changing between the two reciprocal graphs.
[relation] explicit polynomial coordinate change: multiply old coordinates by the stored inverse, and store the old jth coordinate as the new inverse.
[status] definition [scope] it is a total raw coordinate map; the graph-membership and inverse properties are separate targets. -/
def overlapTransitionRaw (j : Fin s) (q : Fin (s + 1) → ℂ) : Fin (s + 1) → ℂ :=
  fun k => if h : k.val < s then
    q (Fin.castSucc ⟨k.val, h⟩) * q (Fin.last s)
    else q j.castSucc

/-- [source] CLS2011 [locator] Equation (2.3.4), pp.82--83, canonical overlap identification.
[relation] the actual reciprocal graphs are polynomially isomorphic by the specified coordinate changes.
[status] statement; unproved [scope] both directions and inverse identities refer to the same maps. -/
def overlapTransitionStatement (V : Set (ProjectivePoint s)) (i j : Fin s) : Prop :=
  IsProjectiveVariety V → i ≠ j →
    ∃ e : Chapter01.AffineIso (affineChartOverlap V i j) (affineChartOverlap V j i),
      (∀ q, (e.toEquiv q).val = overlapTransitionRaw j q.val) ∧
      (∀ q, (e.toEquiv.symm q).val = overlapTransitionRaw i q.val)

/-- [source] CLS2011 [locator] §2.3, p.83, gluing by Equation (2.3.4).
[relation] actual change of normalized affine coordinates.
[status] definition [scope] the required nonzero denominator is imposed in the gluing target. -/
def normalizedChange (j : Fin s) (x : Fin s → ℂ) : Fin s → ℂ :=
  fun k => x k / x j

/-- [source] CLS2011 [locator] §2.3, p.83, compatibility of the specified affine gluing.
[relation] chart membership, two-chart inverse, and triple-chart cocycle for the actual ratio maps.
[status] statement; unproved [scope] every denominator occurring in the triple overlap is required to be nonzero. -/
def normalizedGluingCocycleStatement (V : Set (ProjectivePoint s)) (i j k : Fin s) : Prop :=
  IsProjectiveVariety V →
    ∀ x ∈ affinePiece V i, x j ≠ 0 → x k ≠ 0 →
      normalizedChange j x ∈ affinePiece V j ∧
      normalizedChange i (normalizedChange j x) = x ∧
      normalizedChange k (normalizedChange j x) = normalizedChange k x

/-- [source] CLS2011 [locator] Definition 2.3.14 and subsequent well-definedness discussion, p.83.
[relation] explicit choice data for a very ample positive dilation and its full finite lattice-point enumeration.
[status] structure definition [scope] existence of such data is a separate theorem target; no unproved theorem is used to construct a global choice. -/
structure PolytopeEmbeddingData (P : Set (RealSpace n)) where
  scale : ℕ
  scale_pos : 0 < scale
  very_ample : VeryAmple (dilate (scale : ℝ) P)
  coordinateCount : ℕ
  coordinateCount_pos : 0 < coordinateCount
  configuration : Fin coordinateCount → Lattice n
  enumerates : IsLatticePointConfiguration (dilate (scale : ℝ) P) configuration

/-- [source] CLS2011 [locator] Definition 2.3.14, p.83.
[relation] the actual monomial-image closure for the selected very ample dilation.
[status] definition [scope] explicitly retains the embedding data; abstract independence is proved only by its separate target. -/
def embeddedPolytopeVariety {P : Set (RealSpace n)} (E : PolytopeEmbeddingData P) :
    Set (ProjectivePoint E.coordinateCount) :=
  projectiveMonomialClosure E.configuration

/-- [source] CLS2011 [locator] §2.3, p.83, existence after Definition 2.3.14, using Corollary 2.2.19.
[relation] actual very ample dilation and actual finite enumeration exist.
[status] statement; unproved [scope] all existence fields of PolytopeEmbeddingData are conclusions here. -/
def polytopeEmbeddingExistsStatement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → FullDimensional P → Nonempty (PolytopeEmbeddingData P)

/-- [source] CLS2011 [locator] §2.3, p.83, canonical gluing and the distinguished torus.
[relation] the given projective isomorphism commutes with the two specified monomial maps on every torus point.
[status] definition [scope] both torus images are explicitly required to lie in their varieties, preventing vacuous compatibility assertions. -/
def IsCanonicalToricIso (A : Fin s → Lattice n) (hs : 0 < s)
    (B : Fin t → Lattice n) (ht : 0 < t)
    (e : ProjectiveIso (projectiveMonomialClosure A) (projectiveMonomialClosure B)) : Prop :=
  (∀ z, projectiveMonomialPoint A hs z ∈ projectiveMonomialClosure A) ∧
    (∀ z, projectiveMonomialPoint B ht z ∈ projectiveMonomialClosure B) ∧
    ∀ z : Torus ℂ n, ∀ p : projectiveMonomialClosure A,
      p.val = projectiveMonomialPoint A hs z →
        (e.toEquiv p).val = projectiveMonomialPoint B ht z

/-- [source] CLS2011 [locator] §2.3, p.83, the normal fan completely determines the abstract toric variety.
[relation] equal actual normal fans give an actual regular isomorphism fixing the distinguished torus pointwise in the specified parametrizations.
[status] statement; unproved [scope] embeddings may have different coordinate counts; both use the same ambient character lattice. -/
def sameNormalFanToricIsoStatement (P Q : Set (RealSpace n))
    (A : Fin s → Lattice n) (hs : 0 < s) (B : Fin t → Lattice n) (ht : 0 < t) : Prop :=
  VeryAmple P → FullDimensional P → IsLatticePointConfiguration P A →
    VeryAmple Q → FullDimensional Q → IsLatticePointConfiguration Q B →
    normalFan P = normalFan Q →
      ∃ e : ProjectiveIso (projectiveMonomialClosure A) (projectiveMonomialClosure B),
        IsCanonicalToricIso A hs B ht e

/-- [source] CLS2011 [locator] Definition 2.3.14 and its explanation, p.83.
[relation] the two actual choices of a very ample dilation give canonically toric-isomorphic embedded realizations.
[status] statement; unproved [scope] this is independence up to a regular isomorphism, not literal equality of different ambient projective point types. -/
def polytopeEmbeddingIndependenceStatement (P : Set (RealSpace n))
    (E F : PolytopeEmbeddingData P) : Prop :=
  LatticePolytope P → FullDimensional P →
    ∃ e : ProjectiveIso (embeddedPolytopeVariety E) (embeddedPolytopeVariety F),
      IsCanonicalToricIso E.configuration E.coordinateCount_pos
        F.configuration F.coordinateCount_pos e

end Toric.CLS.Chapter02.PolytopeVarieties
