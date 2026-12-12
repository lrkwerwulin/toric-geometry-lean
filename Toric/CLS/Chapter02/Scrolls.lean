module

public import Toric.CLS.Chapter02.Veronese

/-!
# CLS §2.3, Example 2.3.16: rational normal scrolls

The two blocks of coordinates are fixed by `Fin.addCases`. Both the torus
parametrization and the ruled parametrization use those same blocks. The
determinantal ideal is built from the actual displayed two-row matrix.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace Toric.CLS.Chapter02.Scrolls

open Polytopes NormalFans ProjectiveToric PolytopeVarieties

/-- [source] CLS2011 [locator] Example 2.3.16, p.85, the two lattice-point rows.
[relation] exact finite configuration in the source coordinate order: (0,0),...,(a,0),(0,1),...,(b,1).
[status] definition [scope] coordinate count is (a+1)+(b+1), definitionally matching the two blocks. -/
def scrollConfiguration (a b : ℕ) : Fin ((a + 1) + (b + 1)) → Lattice 2 :=
  Fin.addCases (fun i : Fin (a + 1) => ![(i.val : ℤ), 0])
    (fun j : Fin (b + 1) => ![(j.val : ℤ), 1])

/-- [source] CLS2011 [locator] Example 2.3.16, pp.84--85, S_(a,b).
[relation] actual monomial-image closure of the specified two-row configuration.
[status] definition [scope] its equality to the toric variety of P_(a,b) is supplied through the explicit lattice enumeration target. -/
def scrollVariety (a b : ℕ) : Set (ProjectivePoint ((a + 1) + (b + 1))) :=
  projectiveMonomialClosure (scrollConfiguration a b)

/-- [source] CLS2011 [locator] Example 2.3.16, pp.84--85.
[relation] the exact configuration enumerates all lattice points and the polygon is full dimensional and very ample.
[status] statement; unproved [scope] 1 ≤ a ≤ b; the very-ampleness assertion is not built into scrollVariety's definition. -/
def scrollConfigurationStatement (a b : ℕ) : Prop :=
  0 < a → a ≤ b →
    IsLatticePointConfiguration (scrollPolytope a b) (scrollConfiguration a b) ∧
      FullDimensional (scrollPolytope a b) ∧ VeryAmple (scrollPolytope a b)

/-- [source] CLS2011 [locator] Example 2.3.16, p.85, the ruled parametrization.
[relation] actual vector [λ,sλ,...,s^a λ,μ,sμ,...,s^b μ].
[status] definition [scope] linear in the two ruling coordinates and polynomial in the affine base parameter. -/
def rulingVector (a b : ℕ) (s : ℂ) (u : Fin 2 → ℂ) :
    Fin ((a + 1) + (b + 1)) → ℂ :=
  Fin.addCases (fun i : Fin (a + 1) => s ^ i.val * u 0)
    (fun j : Fin (b + 1) => s ^ j.val * u 1)

/-- [source] CLS2011 [locator] Example 2.3.16, p.85, well-definedness of the ruling map.
[relation] elementary nonzero-vector proof using the first coordinate in each block.
[status] proved construction lemma [scope] no source theorem about the scroll is used. -/
theorem rulingVector_ne_zero (a b : ℕ) (s : ℂ) (u : Fin 2 → ℂ) (hu : u ≠ 0) :
    rulingVector a b s u ≠ 0 := by
  intro hz
  have h₀ : u 0 = 0 := by
    simpa [rulingVector] using congrFun hz ((0 : Fin (a + 1)).castAdd (b + 1))
  have h₁ : u 1 = 0 := by
    simpa [rulingVector] using congrFun hz (Fin.natAdd (a + 1) (0 : Fin (b + 1)))
  apply hu
  funext i
  fin_cases i
  · exact h₀
  · exact h₁

/-- [source] CLS2011 [locator] Example 2.3.16, p.85.
[relation] actual projectivization of the specified ruled coordinate vector.
[status] construction [scope] source-representative formulas and regularity are independent targets. -/
def rulingMap (a b : ℕ) (s : ℂ) (p : ProjectivePoint 2) :
    ProjectivePoint ((a + 1) + (b + 1)) :=
  projectiveMk (rulingVector a b s p.rep) (rulingVector_ne_zero a b s p.rep p.rep_ne_zero)

/-- [source] CLS2011 [locator] Example 2.3.16, p.85, the two-variable monomial map.
[relation] exact equality of the torus coordinate vector with the displayed ruled vector at [1:t].
[status] statement; unproved [scope] the first torus coordinate is s and the second is t. -/
def scrollMonomialCoordinatesStatement (a b : ℕ) : Prop :=
  ∀ z : Torus ℂ 2,
    parametrization (scrollConfiguration a b) z =
      rulingVector a b (z 0 : ℂ) ![1, (z 1 : ℂ)]

/-- [source] CLS2011 [locator] Example 2.3.16, p.85, descent of (s,[λ:μ]) to projective coordinates.
[relation] the actual map has the prescribed formula on every nonzero representative.
[status] statement; unproved [scope] the affine base parameter s is unchanged when scaling the ruling coordinates. -/
def rulingRepresentativeStatement (a b : ℕ) : Prop :=
  ∀ s : ℂ, ∀ u : Fin 2 → ℂ, ∀ hu : u ≠ 0,
    rulingMap a b s (projectiveMk u hu) =
      projectiveMk (rulingVector a b s u) (rulingVector_ne_zero a b s u hu)

/-- [source] CLS2011 [locator] Example 2.3.16, p.85, the domain C×P¹.
[relation] the actual standard affine chart in the first factor of P¹×P¹.
[status] definition [scope] its affine coordinate is x₁/x₀; the second factor is the ruling parameter. -/
def rulingBiprojectiveDomain : Set (ProjectivePoint 2 × ProjectivePoint 2) :=
  { p | p.1.rep 0 ≠ 0 }

/-- [source] CLS2011 [locator] Example 2.3.16, p.85, the ruled map and its closure.
[relation] actual containment, closure of the actual ruled image, and joint regularity in the two source factors.
[status] statement; unproved [scope] the ruled affine-base image need not be the entire scroll; its projective closure is asserted. -/
def rulingImageStatement (a b : ℕ) : Prop :=
  0 < a → a ≤ b →
    (∀ s : ℂ, ∀ p : ProjectivePoint 2, rulingMap a b s p ∈ scrollVariety a b) ∧
    projectiveClosure (Set.range (fun q : ℂ × ProjectivePoint 2 => rulingMap a b q.1 q.2)) =
      scrollVariety a b ∧
    RegularBiprojectiveMap rulingBiprojectiveDomain Set.univ
      (fun p => ⟨rulingMap a b (p.val.1.rep 1 / p.val.1.rep 0) p.val.2, Set.mem_univ _⟩)

/-- [source] CLS2011 [locator] Example 2.3.16, p.85, the line joining the two edge points.
[relation] actual two-vector linear span in homogeneous coordinate space.
[status] definition [scope] its projectivization is defined by membership of a representative in the same linear subspace. -/
def rulingSpan (a b : ℕ) (s : ℂ) :
    Submodule ℂ (Fin ((a + 1) + (b + 1)) → ℂ) :=
  Submodule.span ℂ {rulingVector a b s ![1, 0], rulingVector a b s ![0, 1]}

/-- [source] CLS2011 [locator] Example 2.3.16, p.85, each ruling is a projective line.
[relation] the fixed-base map parametrizes exactly the projectivization of the actual two-dimensional span.
[status] statement; unproved [scope] both dimension and regular inverse are conclusions, not assumed line data. -/
def rulingLineStatement (a b : ℕ) (s : ℂ) : Prop :=
  Module.finrank ℂ (rulingSpan a b s) = 2 ∧
    Set.range (rulingMap a b s) = {p | p.rep ∈ rulingSpan a b s} ∧
    ∃ e : ProjectiveIso (Set.univ : Set (ProjectivePoint 2)) (Set.range (rulingMap a b s)),
      ∀ p, (e.toEquiv p).val = rulingMap a b s p.val

/-- [source] CLS2011 [locator] Example 2.3.16, p.85, the first rational normal curve block.
[relation] actual linear inclusion obtained by appending a zero block.
[status] construction [scope] nonzeroness is inherited from the original projective representative. -/
def leftBlockPoint (a b : ℕ) (p : ProjectivePoint (a + 1)) :
    ProjectivePoint ((a + 1) + (b + 1)) :=
  projectiveMk (Fin.addCases p.rep (fun _ : Fin (b + 1) => 0)) (by
    intro h
    apply p.rep_ne_zero
    funext i
    simpa using congrFun h (i.castAdd (b + 1)))

/-- [source] CLS2011 [locator] Example 2.3.16, p.85, the second rational normal curve block.
[relation] actual linear inclusion obtained by prepending a zero block.
[status] construction [scope] the two block positions agree with scrollConfiguration. -/
def rightBlockPoint (a b : ℕ) (p : ProjectivePoint (b + 1)) :
    ProjectivePoint ((a + 1) + (b + 1)) :=
  projectiveMk (Fin.addCases (fun _ : Fin (a + 1) => 0) p.rep) (by
    intro h
    apply p.rep_ne_zero
    funext i
    simpa using congrFun h (Fin.natAdd (a + 1) i))

/-- [source] CLS2011 [locator] Example 2.3.16, p.85, the two edge curves.
[relation] exact coordinate-section equalities identify the two rational normal curves in their prescribed blocks.
[status] statement; unproved [scope] positivity ensures both source edge curves have dimension one. -/
def scrollEdgeCurvesStatement (a b : ℕ) : Prop :=
  0 < a → a ≤ b →
    leftBlockPoint a b '' rationalNormalCurve a =
      scrollVariety a b ∩ {p | ∀ j : Fin (b + 1), p.rep (Fin.natAdd (a + 1) j) = 0} ∧
    rightBlockPoint a b '' rationalNormalCurve b =
      scrollVariety a b ∩ {p | ∀ i : Fin (a + 1), p.rep (i.castAdd (b + 1)) = 0}

/-- [source] CLS2011 [locator] Example 2.3.16, p.85, top row of the two-by-(a+b) matrix.
[relation] actual entries x₀,...,x_(a-1),y₀,...,y_(b-1) in the fixed coordinate ring.
[status] definition [scope] an empty block when a or b is zero has no entries. -/
def scrollMatrixUpper (a b : ℕ) : Fin (a + b) → ProjectivePolynomial ((a + 1) + (b + 1)) :=
  Fin.addCases (fun i : Fin a => MvPolynomial.X (i.castSucc.castAdd (b + 1)))
    (fun j : Fin b => MvPolynomial.X (Fin.natAdd (a + 1) j.castSucc))

/-- [source] CLS2011 [locator] Example 2.3.16, p.85, bottom row of the two-by-(a+b) matrix.
[relation] actual entries x₁,...,x_a,y₁,...,y_b in the same coordinate ring.
[status] definition [scope] the row shift uses Fin.succ, preserving the source order. -/
def scrollMatrixLower (a b : ℕ) : Fin (a + b) → ProjectivePolynomial ((a + 1) + (b + 1)) :=
  Fin.addCases (fun i : Fin a => MvPolynomial.X (i.succ.castAdd (b + 1)))
    (fun j : Fin b => MvPolynomial.X (Fin.natAdd (a + 1) j.succ))

/-- [source] CLS2011 [locator] Example 2.3.16, p.85, two-by-two minors.
[relation] actual determinant of the two indicated columns.
[status] definition [scope] repeated columns give zero and reversed columns give the opposite generator. -/
def scrollMinor (a b : ℕ) (i j : Fin (a + b)) : ProjectivePolynomial ((a + 1) + (b + 1)) :=
  scrollMatrixUpper a b i * scrollMatrixLower a b j -
    scrollMatrixUpper a b j * scrollMatrixLower a b i

/-- [source] CLS2011 [locator] Example 2.3.16, p.85, defining ideal of the scroll.
[relation] actual ideal generated by all two-column determinants of the displayed matrix.
[status] definition [scope] no equality with the vanishing ideal is assumed. -/
def scrollDeterminantalIdeal (a b : ℕ) : Ideal (ProjectivePolynomial ((a + 1) + (b + 1))) :=
  Ideal.span {f | ∃ i j : Fin (a + b), f = scrollMinor a b i j}

/-- [source] CLS2011 [locator] Example 2.3.16, p.85, cited determinantal ideal assertion.
[relation] equality of the actual homogeneous vanishing ideal and the actual minors ideal.
[status] statement; unproved [scope] 1 ≤ a ≤ b; ideal equality is stronger than equality of zero sets and is retained. -/
def scrollIdealStatement (a b : ℕ) : Prop :=
  0 < a → a ≤ b → projectiveVanishingIdeal (scrollVariety a b) = scrollDeterminantalIdeal a b

/-- [source] CLS2011 [locator] Example 2.3.16, p.85, scrolls with the same difference.
[relation] an actual regular isomorphism compatible with the same two-dimensional torus parametrization.
[status] statement; unproved [scope] coordinate counts may differ, and equality of differences uses ordinary integer equality through cross-addition. -/
def scrollSameDifferenceIsoStatement (a b a' b' : ℕ)
    (hs : 0 < (a + 1) + (b + 1)) (ht : 0 < (a' + 1) + (b' + 1)) : Prop :=
  0 < a → a ≤ b → 0 < a' → a' ≤ b' → b + a' = b' + a →
    ∃ e : ProjectiveIso (scrollVariety a b) (scrollVariety a' b'),
      IsCanonicalToricIso (scrollConfiguration a b) hs (scrollConfiguration a' b') ht e

/-- [source] CLS2011 [locator] Example 2.3.16, p.85, the sequence X_(P_(1,r+1))=X_(P_(2,r+2))=...; forward reference to Example 3.1.16, p.112.
[relation] a specified projective representative of the source Hirzebruch fan, using its first scroll polygon.
[status] definition [scope] this is a named projective model; its comparison with the abstract fan-glued scheme belongs to Chapter 3, not to this definition. -/
def HirzebruchProjectiveModel (r : ℕ) : Set (ProjectivePoint ((1 + 1) + ((r + 1) + 1))) :=
  scrollVariety 1 (r + 1)

/-- [source] CLS2011 [locator] Example 2.3.16, p.85.
[relation] every scroll with difference r is regularly isomorphic to the specified first projective model for that fan.
[status] statement; unproved [scope] does not assert a currently unconstructed abstract scheme is definitionally equal to this embedded model. -/
def scrollHirzebruchModelStatement (a r : ℕ) : Prop :=
  0 < a → Nonempty (ProjectiveIso (scrollVariety a (a + r)) (HirzebruchProjectiveModel r))

/-- [source] CLS2011 [locator] §2.3, p.85, paragraph after Example 2.3.16.
[relation] the rational normal curve is the actual monomial closure of the interval lattice-point configuration.
[status] statement; unproved [scope] its regular isomorphism with P¹ is the already specified rationalNormalCurveMap. -/
def rationalNormalCurveIntervalStatement (d : ℕ) : Prop :=
  0 < d →
    IsLatticePointConfiguration (dilate (d : ℝ) (standardSimplex 1))
      (fun i : Fin (d + 1) => fun _ : Fin 1 => (i.val : ℤ)) ∧
    projectiveMonomialClosure (fun i : Fin (d + 1) => fun _ : Fin 1 => (i.val : ℤ)) =
      rationalNormalCurve d ∧
    ∃ e : ProjectiveIso (Set.univ : Set (ProjectivePoint 2)) (rationalNormalCurve d),
      ∀ p, (e.toEquiv p).val = rationalNormalCurveMap d p.val

end Toric.CLS.Chapter02.Scrolls
