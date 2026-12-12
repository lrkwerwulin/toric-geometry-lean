module
public import Toric.PrzyjalkowskiNewtonStatements
public import Toric.PrzyjalkowskiPeriodStatements
public import Toric.PrzyjalkowskiAnalyticPeriodStatements
public import Toric.Scheme
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Grassmannian quivers, BCFKS models, weights, and integral statements

The review Section 7.3 is read together with Przyjalkowski--Shramov,
Laurent phenomenon for Landau--Ginzburg models of complete intersections in
Grassmannians, arXiv:1503.05525v3. The latter is the primary source for
Theorem 7.42 and the weight/residue constructions.

Two printed formulas need care: mixed block size is (k-r)+(s-1), and the
normalized coordinates preserving the boundary ratios are a_ij=tilde(a_ij)/
tilde(a_kn), a=1/tilde(a_kn). Both corrections are explicit below.
The actual finite quiver, Laurent ring, ideal, affine scheme, potential,
function-field presentation and Bochner integrals are constructed.
All names ending Statement denote unproved propositions, not axioms.
-/

@[expose] public noncomputable section

namespace Toric.PrzyjalkowskiGrassmannianStatements

open FanoMirrorStatements PrzyjalkowskiNewtonStatements PrzyjalkowskiPeriodStatements
open CategoryTheory MeasureTheory
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

/-- Interior vertices indexing the kn torus variables.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1; PSh2015bV3 Section 2.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Finite indices are zero-based internally; geometric labels below add one.
-/
abbrev GridIndex (k n : ℕ) := Fin k × Fin n

/-- Integer exponents on the grid variables.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The actual free integer lattice has rank kn.
-/
abbrev GridExponent (k n : ℕ) := GridIndex k n → ℤ

/-- The actual Laurent ring of the Grassmannian grid torus.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The exponent lattice is an actual finite product of copies of Z.
-/
abbrev GridLaurentRing (k n : ℕ) := AddMonoidAlgebra ℂ (GridExponent k n)

/-- The grid torus as units-valued points.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Negative Laurent exponents evaluate on nonzero coordinates.
-/
abbrev GridTorus (k n : ℕ) := GridIndex k n → ℂˣ

/-- One-based geometric label of an interior vertex.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1, vertex set.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] This makes every zero/one-based conversion explicit.
-/
def gridLabel {k n : ℕ} (i : GridIndex k n) : ℕ × ℕ := (i.1.val + 1, i.2.val + 1)

/-- The actual finite vertex set, including entrance and exit.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1, displayed Ver(Q).
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Standard geometric use assumes k,n at least two.
-/
def gridVertices (k n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 k).product (Finset.Icc 1 n) ∪ {(0, 1), (k, n + 1)}

/-- The actual directed arrow set.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1, definition of vertical/horizontal arrows.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Arrows are pairs (tail,head); the two boundary arrows are explicitly inserted.
-/
def gridArrows (k n : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (((Finset.Icc 1 (k - 1)).product (Finset.Icc 1 n)).image
    (fun p => (p, (p.1 + 1, p.2)))) ∪
  (((Finset.Icc 1 k).product (Finset.Icc 1 (n - 1))).image
    (fun p => (p, (p.1, p.2 + 1)))) ∪
  {((0, 1), (1, 1)), ((k, n), (k, n + 1))}

/-- The entrance arrow.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Independent of k,n; it belongs to the intended quiver when k,n are positive.
-/
def entranceArrow : (ℕ × ℕ) × (ℕ × ℕ) := ((0, 1), (1, 1))

/-- The exit arrow.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] This arrow is excluded from the defining blocks in the Fano construction.
-/
def exitArrow (k n : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) := ((k, n), (k, n + 1))

/-- A horizontal block consists of vertical arrows in a row interval.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1, HB(r,s).
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The apparent naming reversal agrees with the source.
-/
def horizontalBlock (k n r s : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (gridArrows k n).filter (fun a => a.1.2 = a.2.2 ∧ r ≤ a.1.1 ∧ a.1.1 < s)

/-- A vertical block consists of horizontal arrows in a column interval.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1, VB(r,s).
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The apparent naming reversal agrees with the source.
-/
def verticalBlock (k n r s : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (gridArrows k n).filter (fun a => a.1.1 = a.2.1 ∧ r ≤ a.1.2 ∧ a.1.2 < s)

/-- A mixed block.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1, MB(r,s).
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Actual union HB(r,k) with VB(1,s).
-/
def mixedBlock (k n r s : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  horizontalBlock k n r k ∪ verticalBlock k n 1 s

/-- A syntactic block with explicit endpoints.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Admissible endpoint ranges are recorded separately.
-/
inductive GridBlock where
  | horizontal (r s : ℕ)
  | vertical (r s : ℕ)
  | mixed (r s : ℕ)
  deriving DecidableEq

/-- The arrow set represented by a block.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] No hidden classification of arbitrary arrow subsets is assumed.
-/
def blockArrows (k n : ℕ) : GridBlock → Finset ((ℕ × ℕ) × (ℕ × ℕ))
  | .horizontal r s => horizontalBlock k n r s
  | .vertical r s => verticalBlock k n r s
  | .mixed r s => mixedBlock k n r s

/-- Allowed endpoint ranges for blocks.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1; PSh2015bV3 Section 2.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Degenerate mixed pieces are allowed when the combined block is nonempty.
-/
def ValidGridBlock (k n : ℕ) : GridBlock → Prop
  | .horizontal r s => r < s ∧ s ≤ k
  | .vertical r s => 1 ≤ r ∧ r < s ∧ s ≤ n + 1
  | .mixed r s => r ≤ k ∧ 1 ≤ s ∧ s ≤ n + 1 ∧ (r < k ∨ 1 < s)

/-- The degree or size of a block.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1; PSh2015bV3 Section 2.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] For a mixed block the correct value is (k-r)+(s-1). The review prints s+k-r, off by one relative to HB(r,k) union VB(1,s); the displayed weight formulas in both papers require the value used here. This is an explicit consistency correction, not a quotation of a published erratum.
-/
def blockSize (k : ℕ) : GridBlock → ℕ
  | .horizontal r s => s - r
  | .vertical r s => s - r
  | .mixed r s => (k - r) + (s - 1)

/-- The union of a finite prefix of defining blocks.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1, consecutive blocks.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The prefix length is a natural number; only indices below it are included.
-/
def blockPrefix {l : ℕ} (k n : ℕ) (B : Fin l → GridBlock) (p : ℕ) :
    Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (Finset.univ.filter (fun i : Fin l => i.val < p)).biUnion (fun i => blockArrows k n (B i))

/-- Consecutive, pairwise disjoint, Fano block data.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1; PSh2015bV3 Theorem 2.2.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Pairwise disjointness is explicit: the review prefix-union sentence alone does not logically imply it. The exit arrow is retained for the residual potential.
-/
def AdmissibleGridBlocks {l : ℕ} (k n : ℕ) (B : Fin l → GridBlock) : Prop :=
  (∀ i, ValidGridBlock k n (B i)) ∧
  (∀ i j, i ≠ j → Disjoint (blockArrows k n (B i)) (blockArrows k n (B j))) ∧
  (0 < l → ∃ i : Fin l, i.val = 0 ∧ entranceArrow ∈ blockArrows k n (B i)) ∧
  (∀ p : Fin l, ∃ b, ValidGridBlock k n b ∧ blockPrefix k n B (p.val + 1) = blockArrows k n b) ∧
  (∀ i, exitArrow k n ∉ blockArrows k n (B i)) ∧
  (∑ i, blockSize k (B i)) < k + n

/-- The residual arrow set B_0.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] It is the complement of the actual union of defining blocks.
-/
def residualArrows {l : ℕ} (k n : ℕ) (B : Fin l → GridBlock) :
    Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  gridArrows k n \ (Finset.univ.biUnion (fun i => blockArrows k n (B i)))

/-- The exponent of the original tilde coordinate at a geometric vertex.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Boundary vertices have zero exponent, hence value one.
-/
def vertexExponent (k n : ℕ) (p : ℕ × ℕ) : GridExponent k n :=
  fun i => if gridLabel i = p then 1 else 0

/-- Original arrow monomial as head divided by tail.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1, tilde F_A.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Division is performed by subtracting exponent vectors in the Laurent group algebra.
-/
def originalArrowPolynomial {k n : ℕ} (a : (ℕ × ℕ) × (ℕ × ℕ)) : GridLaurentRing k n :=
  chi (vertexExponent k n a.2 - vertexExponent k n a.1)

/-- Original BCFKS arrow polynomial for a finite arrow set.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1, tilde F_A.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Actual finite sum of Laurent characters.
-/
def originalArrowSum {k n : ℕ} (A : Finset ((ℕ × ℕ) × (ℕ × ℕ))) : GridLaurentRing k n :=
  ∑ a ∈ A, originalArrowPolynomial a

/-- Normalized vertex exponent in the new variable system.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Equation (7.44), corrected by comparing the arrow ratios with PSh2015bV3 Section 3.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The corner variable is repurposed as a; the bottom interior vertex has value one and both boundary vertices have value a.
-/
def normalizedVertexExponent (k n : ℕ) (p : ℕ × ℕ) : GridExponent k n :=
  if p = (0, 1) ∨ p = (k, n + 1) then vertexExponent k n (k, n)
  else if p = (k, n) then 0 else vertexExponent k n p

/-- Normalized arrow monomial.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1, F_A following (7.44).
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Actual ratio of the new vertex coordinates.
-/
def normalizedArrowPolynomial {k n : ℕ} (a : (ℕ × ℕ) × (ℕ × ℕ)) : GridLaurentRing k n :=
  chi (normalizedVertexExponent k n a.2 - normalizedVertexExponent k n a.1)

/-- Normalized arrow sum.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Actual Laurent polynomial.
-/
def normalizedArrowSum {k n : ℕ} (A : Finset ((ℕ × ℕ) × (ℕ × ℕ))) : GridLaurentRing k n :=
  ∑ a ∈ A, normalizedArrowPolynomial a

/-- Correct exponent substitution from normalized variables to tilde variables.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Equation (7.44), compared with PSh2015bV3 equation (2.1), which prints the same formulas.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] a_ij=tilde(a_ij)/tilde(a_kn), a=1/tilde(a_kn). Multiplication and a=tilde(a_kn), as printed in both papers, fail to preserve the boundary ratios.
-/
def normalizationExponent (k n : ℕ) (m : GridExponent k n) : GridExponent k n :=
  fun i => if gridLabel i = (k, n) then -(∑ j, m j) else m i

/-- Actual finite-support pullback under the corrected monomial substitution.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Equation (7.44), corrected via the arrow-ratio identities.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Its algebra-homomorphism properties and inverse are stated below.
-/
def normalizationPullback {k n : ℕ} (f : GridLaurentRing k n) : GridLaurentRing k n :=
  f.coeff.sum (fun m c => c • chi (normalizationExponent k n m))

/-- The nonnegative vertex weight of a block.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1, displayed weight formulas after Lemma 7.45.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Boundary weights agree; natural subtraction implements the source piecewise formulas.
-/
def blockVertexWeight (k n : ℕ) (b : GridBlock) (p : ℕ × ℕ) : ℕ :=
  if p = (0, 1) ∨ p = (k, n + 1) then blockSize k b else
  match b with
  | .horizontal r s => s - max r p.1
  | .vertical r s => s - max r p.2
  | .mixed r s => (k - max r p.1) + (s - max 1 p.2)

/-- The distinguished weight vertex.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1, paragraph preceding Example 7.46.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] For HB(0,1) this is the entrance vertex and its coordinate is a.
-/
def blockWeightVertex (k : ℕ) : GridBlock → ℕ × ℕ
  | .horizontal _ s => (s - 1, 1)
  | .vertical _ s => (k, s - 1)
  | .mixed _ s => (k, s - 1)

/-- Weight of each actual independent normalized coordinate.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1, torus action.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The corner index represents a, hence uses the entrance weight.
-/
def blockVariableWeight {k n : ℕ} (b : GridBlock) (i : GridIndex k n) : ℕ :=
  if gridLabel i = (k, n) then blockVertexWeight k n b (0, 1)
  else blockVertexWeight k n b (gridLabel i)

/-- Evaluation of a grid character at a torus point.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1; local Toric.Torus construction generalized to grid indices.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] A product of integer powers of actual units.
-/
def gridCharacter {k n : ℕ} (m : GridExponent k n) (x : GridTorus k n) : ℂˣ :=
  ∏ i, x i ^ m i

/-- The character-evaluation monoid homomorphism.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Mathlib AddMonoidAlgebra.lift; local Toric.Torus.torusEvaluation.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Only elementary finite-product identities are proved to construct the map.
-/
def gridCharacterHom {k n : ℕ} (x : GridTorus k n) : Multiplicative (GridExponent k n) →* ℂ where
  toFun m := (gridCharacter m.toAdd x : ℂ)
  map_one' := by simp [gridCharacter]
  map_mul' m m' := by
    simp [gridCharacter, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

/-- The actual Laurent evaluation algebra homomorphism.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1; Mathlib AddMonoidAlgebra.lift.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Evaluation preserves Laurent addition and multiplication by construction.
-/
def evaluateGrid {k n : ℕ} (x : GridTorus k n) : GridLaurentRing k n →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (GridExponent k n) (gridCharacterHom x)

/-- The weight action of the l-dimensional torus.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1, action preceding Lemma 7.47.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The independent coordinate indexed by the corner means a, not a_kn=1.
-/
def gridWeightAction {k n l : ℕ} (B : Fin l → GridBlock)
    (t : Fin l → ℂˣ) (x : GridTorus k n) : GridTorus k n :=
  fun i => (∏ j, t j ^ blockVariableWeight (B j) i) * x i

/-- The defining ideal of the normalized BCFKS model.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1, L given by F_Bj=1.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] An actual ideal of the grid Laurent ring.
-/
def bcfksIdeal {k n l : ℕ} (B : Fin l → GridBlock) : Ideal (GridLaurentRing k n) :=
  Ideal.span (Set.range (fun i => normalizedArrowSum (blockArrows k n (B i)) - 1))

/-- The actual coordinate ring of the BCFKS model.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Reducedness, integrality and dimension are not assumed by this abbreviation.
-/
abbrev BCFKSRing {k n l : ℕ} (B : Fin l → GridBlock) := GridLaurentRing k n ⧸ bcfksIdeal B

/-- The affine BCFKS scheme.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Spec of the actual quotient.
-/
def bcfksScheme {k n l : ℕ} (B : Fin l → GridBlock) : AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Spec (CommRingCat.of (BCFKSRing (k := k) (n := n) B))

/-- The residual superpotential of the BCFKS model.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The potential is the quotient class of F_B0.
-/
def bcfksPotential {k n l : ℕ} (B : Fin l → GridBlock) : BCFKSRing (k := k) (n := n) B :=
  Ideal.Quotient.mk (bcfksIdeal B) (normalizedArrowSum (residualArrows k n B))

/-- The actual superpotential morphism to the affine line.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Obtained by Spec from Polynomial.aeval of the quotient potential.
-/
def bcfksPotentialMap {k n l : ℕ} (B : Fin l → GridBlock) :
    bcfksScheme (k := k) (n := n) B ⟶ AlgebraicGeometry.Spec (CommRingCat.of (Polynomial ℂ)) :=
  AlgebraicGeometry.Spec.map (CommRingCat.ofHom
    (Polynomial.aeval (bcfksPotential (k := k) (n := n) B)).toRingHom)

/-- A function-field presentation with a Laurent pullback of the potential.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Theorem 7.42; PSh2015bV3 Theorem 2.2.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] This uses actual fraction rings, an algebra equivalence, and an actual Laurent polynomial; no arbitrary birationality predicate is supplied.
-/
def HasBCFKSLaurentPresentation {k n l : ℕ} (B : Fin l → GridBlock) : Prop :=
  IsDomain (BCFKSRing (k := k) (n := n) B) ∧
  ∃ e : FractionRing (BCFKSRing (k := k) (n := n) B) ≃ₐ[ℂ]
      FractionRing (LaurentAlgebra ℂ (k * n - l)),
    ∃ f : LaurentAlgebra ℂ (k * n - l),
      e (algebraMap (BCFKSRing (k := k) (n := n) B) _ (bcfksPotential B)) =
        algebraMap (LaurentAlgebra ℂ (k * n - l)) _ f

/-- Theorem 7.42 as an explicit function-field and potential statement.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Theorem 7.42; PSh2015bV3 Theorem 2.2.
[relation] literature_statement
[status] statement; proposition defined without a proof.
[scope] All block disjointness and Fano hypotheses are retained; proving this remains future work.
-/
def grassmannianLaurentPresentationStatement {k n l : ℕ} (B : Fin l → GridBlock) : Prop :=
  2 ≤ k → 2 ≤ n → AdmissibleGridBlocks k n B →
    HasBCFKSLaurentPresentation (k := k) (n := n) B

/-- Every arrow endpoint is an actual grid vertex.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] Explicit positive grid-size hypotheses avoid degenerate boundary labels.
-/
def arrowEndpointsStatement (k n : ℕ) : Prop :=
  0 < k → 0 < n → ∀ a ∈ gridArrows k n, a.1 ∈ gridVertices k n ∧ a.2 ∈ gridVertices k n

/-- The corrected monomial substitution is involutive.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Equation (7.44), explicit ratio-compatibility correction.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] The formula is an actual map of the integer exponent lattice.
-/
def normalizationInvolutionStatement (k n : ℕ) : Prop :=
  Function.Involutive (normalizationExponent k n)

/-- The corrected substitution is additive.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Equation (7.44), explicit ratio-compatibility correction.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] This supplies the lattice homomorphism property required for a torus coordinate change.
-/
def normalizationAdditiveStatement (k n : ℕ) : Prop :=
  ∀ u v : GridExponent k n,
    normalizationExponent k n (u + v) = normalizationExponent k n u + normalizationExponent k n v

/-- Normalized arrow sums pull back to the original arrow sums.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Equation (7.44); PSh2015bV3 Section 3.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] The equality is required only for actual quiver arrows.
-/
def normalizedArrowComparisonStatement {k n : ℕ}
    (A : Finset ((ℕ × ℕ) × (ℕ × ℕ))) : Prop :=
  0 < k → 0 < n → A ⊆ gridArrows k n →
    normalizationPullback (normalizedArrowSum (k := k) (n := n) A) = originalArrowSum A

/-- The weights have the prescribed differences along all non-exit arrows.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Section 7.3.1, weight characterization.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] The exit arrow is exceptional and is explicitly removed from this identity.
-/
def blockWeightDifferenceStatement {k n : ℕ} (b : GridBlock) : Prop :=
  2 ≤ k → 2 ≤ n → ValidGridBlock k n b → exitArrow k n ∉ blockArrows k n b →
    ∀ a ∈ gridArrows k n, a ≠ exitArrow k n →
      (blockVertexWeight k n b a.2 : ℤ) - (blockVertexWeight k n b a.1 : ℤ) =
        if a ∈ blockArrows k n b then -1 else 0

/-- Lemma 7.47: defining block functions are semi-invariant.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Lemma 7.47; PSh2015bV3 Lemma 3.3.
[relation] literature_statement
[status] statement; proposition defined without a proof.
[scope] The exact character is t_p inverse; pairwise disjointness is essential.
-/
def blockSemiInvariantStatement {k n l : ℕ} (B : Fin l → GridBlock) : Prop :=
  2 ≤ k → 2 ≤ n → AdmissibleGridBlocks k n B →
    ∀ (p : Fin l) (t : Fin l → ℂˣ) (x : GridTorus k n),
      evaluateGrid (gridWeightAction B t x) (normalizedArrowSum (blockArrows k n (B p))) =
        ((t p)⁻¹ : ℂˣ) * evaluateGrid x (normalizedArrowSum (blockArrows k n (B p)))

/-- Lemma 7.48: the residual sum with the exit term removed is invariant.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Lemma 7.48; PSh2015bV3 Lemma 3.4.
[relation] literature_statement
[status] statement; proposition defined without a proof.
[scope] The omitted exit term is a and is generally semi-invariant, not invariant.
-/
def residualInvariantStatement {k n l : ℕ} (B : Fin l → GridBlock) : Prop :=
  2 ≤ k → 2 ≤ n → AdmissibleGridBlocks k n B →
    ∀ (t : Fin l → ℂˣ) (x : GridTorus k n),
      evaluateGrid (gridWeightAction B t x)
        (normalizedArrowSum ((residualArrows k n B).erase (exitArrow k n))) =
      evaluateGrid x (normalizedArrowSum ((residualArrows k n B).erase (exitArrow k n)))

/-- Positive radii for the actual grid torus.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Definition 7.52.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The finite indexing set is the set of kn independent coordinates.
-/
abbrev GridPositiveRadii (k n : ℕ) := GridIndex k n → {r : ℝ // 0 < r}

/-- Angular parametrization of a grid polycircle.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Definition 7.52.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Each angle is measured in turns, matching the normalized logarithmic form.
-/
def gridAngularPoint {k n : ℕ} (r : GridPositiveRadii k n)
    (θ : GridIndex k n → ℝ) : GridTorus k n :=
  fun i => PrzyjalkowskiAnalyticPeriodStatements.radiusUnit (r i) *
    PrzyjalkowskiAnalyticPeriodStatements.angularUnit (θ i)

/-- The actual normalized angular measure on the grid cube.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Definition 7.52; Mathlib Lebesgue product measure.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The domain is the closed unit cube; orientation is the positive order of coordinate circles.
-/
def gridAngularMeasure (k n : ℕ) : MeasureTheory.Measure (GridIndex k n → ℝ) :=
  MeasureTheory.volume.restrict (Set.Icc 0 1)

/-- The BCFKS Givental integrand.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Definition 7.52.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Uses the normalized coordinate presentation; the original presentation is compared by the corrected monomial map.
-/
def bcfksIntegrand {k n l : ℕ} (B : Fin l → GridBlock)
    (r : GridPositiveRadii k n) (t : ℂ) (θ : GridIndex k n → ℝ) : ℂ :=
  let x := gridAngularPoint r θ
  ((∏ i, (1 - evaluateGrid x (normalizedArrowSum (blockArrows k n (B i))))) *
    (1 - t * evaluateGrid x (normalizedArrowSum (residualArrows k n B))))⁻¹

/-- The actual BCFKS Givental integral.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Definition 7.52.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Its analytic validity is restricted by the explicit denominator conditions below.
-/
def bcfksIntegral {k n l : ℕ} (B : Fin l → GridBlock)
    (r : GridPositiveRadii k n) (t : ℂ) : ℂ :=
  ∫ θ, bcfksIntegrand B r t θ ∂(gridAngularMeasure k n)

/-- The actual coefficient integral obtained by expanding the residual denominator.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Definition 7.52.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Only the residual t-dependent geometric series is expanded in this definition.
-/
def bcfksIntegralCoefficient {k n l : ℕ} (B : Fin l → GridBlock)
    (r : GridPositiveRadii k n) (d : ℕ) : ℂ :=
  ∫ θ, (evaluateGrid (gridAngularPoint r θ) (normalizedArrowSum (residualArrows k n B))) ^ d /
    (∏ i, (1 - evaluateGrid (gridAngularPoint r θ) (normalizedArrowSum (blockArrows k n (B i)))))
    ∂(gridAngularMeasure k n)

/-- The formal BCFKS Givental series.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Definition 7.52.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] The coefficients are actual integrals, not a user-supplied sequence.
-/
def bcfksIntegralSeries {k n l : ℕ} (B : Fin l → GridBlock)
    (r : GridPositiveRadii k n) : PowerSeries ℂ :=
  PowerSeries.mk (bcfksIntegralCoefficient B r)

/-- A sufficient contour condition for the defining-block geometric expansions.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Definition 7.52; PSh2015bV3 Section 4.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] Uniform pointwise strict bounds on a compact cube keep every block denominator away from zero.
-/
def IsBCFKSAdmissibleRadius {k n l : ℕ} (B : Fin l → GridBlock)
    (r : GridPositiveRadii k n) : Prop :=
  ∀ θ : GridIndex k n → ℝ, ∀ i,
    ‖evaluateGrid (gridAngularPoint r θ) (normalizedArrowSum (blockArrows k n (B i)))‖ < 1

/-- The explicit parameter disk determined by the residual potential on a contour.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Definition 7.52.
[relation] coordinate_implementation
[status] definition; actual mathematical object or predicate.
[scope] It is stated using the actual sup norm over the compact angular cube.
-/
def bcfksParameterDomain {k n l : ℕ} (B : Fin l → GridBlock)
    (r : GridPositiveRadii k n) : Set ℂ :=
  {t | ∀ θ : GridIndex k n → ℝ,
    ‖t * evaluateGrid (gridAngularPoint r θ) (normalizedArrowSum (residualArrows k n B))‖ < 1}

/-- Existence of suitable BCFKS polycircle radii.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] PSh2015bV3 Section 4; weight action used in Lemmas 3.3 and 3.4.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] This well-definedness statement is needed before claiming the contour prescription can be fulfilled.
-/
def bcfksAdmissibleRadiusExistsStatement {k n l : ℕ} (B : Fin l → GridBlock) : Prop :=
  2 ≤ k → 2 ≤ n → AdmissibleGridBlocks k n B →
    ∃ r : GridPositiveRadii k n, IsBCFKSAdmissibleRadius B r

/-- Actual integrability on the admissible parameter disk.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Definition 7.52.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] The statement prevents treating a total Bochner integral through a pole as the intended period.
-/
def bcfksIntegrableStatement {k n l : ℕ} (B : Fin l → GridBlock)
    (r : GridPositiveRadii k n) (t : ℂ) : Prop :=
  IsBCFKSAdmissibleRadius B r → t ∈ bcfksParameterDomain B r →
    MeasureTheory.Integrable (bcfksIntegrand B r t) (gridAngularMeasure k n)

/-- The actual integral has the stated coefficient expansion.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Definition 7.52.
[relation] derived_well_definedness
[status] statement; proposition defined without a proof.
[scope] The series is univariate in the anticanonical parameter t.
-/
def bcfksIntegralExpansionStatement {k n l : ℕ} (B : Fin l → GridBlock)
    (r : GridPositiveRadii k n) (t : ℂ) : Prop :=
  IsBCFKSAdmissibleRadius B r → t ∈ bcfksParameterDomain B r →
    HasSum (fun d : ℕ => bcfksIntegralCoefficient B r d * t ^ d) (bcfksIntegral B r t)

/-- The residue reduction produces a Laurent polynomial with the same period.

[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Proposition 7.54; PSh2015bV3 Theorem 4.3.
[relation] literature_statement
[status] statement; proposition defined without a proof.
[scope] The statement identifies actual Givental integral series and actual Laurent constant-term series. It does not assert a geometric quantum period without Gromov--Witten foundations.
-/
def grassmannianPeriodReductionStatement {k n l : ℕ} (B : Fin l → GridBlock) : Prop :=
  2 ≤ k → 2 ≤ n → AdmissibleGridBlocks k n B →
    ∃ f : LaurentAlgebra ℂ (k * n - l),
      ∀ r : GridPositiveRadii k n, IsBCFKSAdmissibleRadius B r →
        bcfksIntegralSeries B r = constantTermSeries f

/-- The exit-coordinate part of Lemma 7.48.
[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Lemma 7.48, second assertion; PSh2015bV3 Lemma 3.4.
[relation] literature_statement
[status] statement; proposition defined without proof.
[scope] The degree character uses the consistent block size, including the mixed-block correction.
-/
def cornerSemiInvariantStatement {k n l : ℕ} (B : Fin l → GridBlock) : Prop :=
  2 ≤ k → 2 ≤ n → AdmissibleGridBlocks k n B →
    ∀ (t : Fin l → ℂˣ) (x : GridTorus k n),
      evaluateGrid (gridWeightAction B t x) (chi (vertexExponent k n (k, n))) =
        ((∏ i, t i ^ blockSize k (B i) : ℂˣ) : ℂ) *
          evaluateGrid x (chi (vertexExponent k n (k, n)))

/-- Boundary condition on the array in the Grassmannian period formula.
[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Theorem 7.53; PSh2015bV3 Theorem 4.3.
[relation] coordinate_implementation
[status] definition; actual arithmetic expression or series.
[scope] The last row and last column both equal d. Interior labels are arbitrary natural numbers at this stage.
-/
def GridArrayBoundary {k n : ℕ} (d : ℕ) (s : GridIndex k n → ℕ) : Prop :=
  ∀ i j, i.val + 1 = k ∨ j.val + 1 = n → s (i, j) = d

/-- Product of the actual binomial coefficients in the grid formula.
[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Theorem 7.53; PSh2015bV3 equation (4.1).
[relation] coordinate_implementation
[status] definition; actual arithmetic expression or series.
[scope] Only interior vertices contribute; Nat.choose automatically vanishes when its lower argument exceeds its upper one.
-/
def gridBinomialWeight {k n : ℕ} (s : GridIndex k n → ℕ) : ℕ :=
  ∏ i : Fin k, ∏ j : Fin n,
    if hi : i.val + 1 < k then
      if hj : j.val + 1 < n then
        Nat.choose (s (⟨i.val + 1, hi⟩, j)) (s (i, j)) *
          Nat.choose (s (i, ⟨j.val + 1, hj⟩)) (s (i, j))
      else 1
    else 1

/-- The nonzero grid terms are supported in the finite box bounded by d.
[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Theorem 7.53; elementary binomial support along paths to the boundary.
[relation] derived_well_definedness
[status] statement; proposition defined without proof.
[scope] This supplies the well-definedness bridge from the printed infinite array sum to the finite sum below.
-/
def gridBinomialFiniteSupportStatement {k n : ℕ} (d : ℕ)
    (s : GridIndex k n → ℕ) : Prop :=
  0 < k → 0 < n → GridArrayBoundary d s → gridBinomialWeight s ≠ 0 →
    ∀ i, s i ≤ d

/-- The actual finite combinatorial coefficient in the Grassmannian period.
[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Theorem 7.53; PSh2015bV3 equation (4.1).
[relation] coordinate_implementation
[status] definition; actual arithmetic expression or series.
[scope] The complete finite function space is summed, with last-row and last-column conditions checked explicitly.
-/
def gridBinomialSum (k n d : ℕ) : ℕ :=
  ∑ s : GridIndex k n → Fin (d + 1),
    if GridArrayBoundary d (fun i => (s i).val) then
      gridBinomialWeight (fun i => (s i).val) else 0

/-- The anticanonical index determined by the block degrees.
[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Theorem 7.53.
[relation] coordinate_implementation
[status] definition; actual arithmetic expression or series.
[scope] Positivity follows from AdmissibleGridBlocks and is a separate target.
-/
def grassmannianFanoIndex {l : ℕ} (k n : ℕ) (B : Fin l → GridBlock) : ℕ :=
  k + n - ∑ i, blockSize k (B i)

/-- The degree-d hypergeometric coefficient before placing it at t^(d0*d).
[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Theorem 7.53; PSh2015bV3 equation (4.1).
[relation] coordinate_implementation
[status] definition; actual arithmetic expression or series.
[scope] The denominator (d!)^(k+n) is retained in full and lives in C.
-/
def grassmannianHypergeometricCoefficient {l : ℕ} (k n : ℕ)
    (B : Fin l → GridBlock) (d : ℕ) : ℂ :=
  (gridBinomialSum k n d : ℂ) *
    ((Nat.factorial (grassmannianFanoIndex k n B * d) : ℂ) *
      ∏ i, (Nat.factorial (blockSize k (B i) * d) : ℂ)) /
    (Nat.factorial d : ℂ) ^ (k + n)

/-- The actual univariate factorial-binomial series.
[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Theorem 7.53.
[relation] coordinate_implementation
[status] definition; actual arithmetic expression or series.
[scope] The zero-index case is assigned zero explicitly; the Fano hypotheses exclude it in comparison statements.
-/
def grassmannianHypergeometricSeries {l : ℕ} (k n : ℕ)
    (B : Fin l → GridBlock) : PowerSeries ℂ :=
  PowerSeries.mk (fun m =>
    let d₀ := grassmannianFanoIndex k n B
    if d₀ = 0 then 0 else if d₀ ∣ m then
      grassmannianHypergeometricCoefficient k n B (m / d₀) else 0)

/-- The Fano index is positive for admissible defining blocks.
[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Theorem 7.53, Fano hypothesis.
[relation] derived_well_definedness
[status] statement; proposition defined without proof.
[scope] Uses the actual sum of block degrees.
-/
def grassmannianFanoIndexPositiveStatement {k n l : ℕ} (B : Fin l → GridBlock) : Prop :=
  AdmissibleGridBlocks k n B → 0 < grassmannianFanoIndex k n B

/-- Theorem 7.53, Givental-integral half, as equality of actual formal series.
[source] Przyjalkowski2018v2; PSh2015bV3; MathlibPinned
[locator] Theorem 7.53; PSh2015bV3 Theorem 4.3.
[relation] partial_literature_statement
[status] statement; proposition defined without proof.
[scope] This does not claim the separate equality with a geometrically defined Gromov--Witten series, whose virtual-class construction is not present.
-/
def grassmannianIntegralFormulaStatement {k n l : ℕ} (B : Fin l → GridBlock)
    (r : GridPositiveRadii k n) : Prop :=
  2 ≤ k → 2 ≤ n → AdmissibleGridBlocks k n B → IsBCFKSAdmissibleRadius B r →
    bcfksIntegralSeries B r = grassmannianHypergeometricSeries k n B

end Toric.PrzyjalkowskiGrassmannianStatements
