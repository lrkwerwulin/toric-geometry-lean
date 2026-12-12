module

public import Toric.CLS.Chapter02.ProjectiveProperties
public import Toric.CLS.Chapter01.NormalityExercises

/-!
# CLS §2.4: products of polytopes and projective toric varieties

All products use the same two coordinate blocks.  The product configuration
uses exactly the `finProdFinEquiv` ordering of the actual Segre map.  The cone
product is the object already defined in Chapter 1; no second product cone or
unexplained product-variety predicate is introduced.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace Toric.CLS.Chapter02.Products

open Polytopes NormalFans ProjectiveToric PolytopeVarieties
open Toric.ConeFaceStatements

variable {n m s t : ℕ}

/-- [source] CLS2011 [locator] §2.4, pp.89--90, the product real vector space.
[relation] actual concatenation into the first n and last m coordinates.
[status] definition [scope] the coordinate convention agrees with Chapter 1's product cone. -/
def combineReal (x : RealSpace n) (y : RealSpace m) : RealSpace (n + m) :=
  Fin.addCases x y

/-- [source] CLS2011 [locator] §2.4, pp.89--90, M₁×M₂.
[relation] actual concatenation of integral vectors in the same two blocks.
[status] definition [scope] the embedding into the real space is the existing realize map. -/
def combineLattice (a : Lattice n) (b : Lattice m) : Lattice (n + m) :=
  Fin.addCases a b

/-- [source] CLS2011 [locator] §2.4, pp.89--90, the actual identification M₁×M₂=M.
[relation] additive equivalence with explicit concatenation and coordinate projections.
[status] proved construction [scope] the inverse identities and additivity are proved from the finite coordinate decomposition. -/
def latticeProductEquiv (n m : ℕ) : (Lattice n × Lattice m) ≃+ Lattice (n + m) where
  toFun p := combineLattice p.1 p.2
  invFun x := (fun i => x (i.castAdd m), fun j => x (Fin.natAdd n j))
  left_inv p := by
    apply Prod.ext <;> funext i <;> simp [combineLattice]
  right_inv x := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp [combineLattice]
    · intro j; simp [combineLattice]
  map_add' p q := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp [combineLattice]
    · intro j; simp [combineLattice]

/-- [source] CLS2011 [locator] §2.4, pp.89--90, the product of the real lattice spaces.
[relation] actual real-linear equivalence with the same two coordinate blocks.
[status] proved construction [scope] this fixes the ambient identification used by every product-polytope and product-cone formula. -/
def realProductEquiv (n m : ℕ) : (RealSpace n × RealSpace m) ≃ₗ[ℝ] RealSpace (n + m) where
  toFun p := combineReal p.1 p.2
  invFun x := (fun i => x (i.castAdd m), fun j => x (Fin.natAdd n j))
  left_inv p := by
    apply Prod.ext <;> funext i <;> simp [combineReal]
  right_inv x := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp [combineReal]
    · intro j; simp [combineReal]
  map_add' p q := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp [combineReal]
    · intro j; simp [combineReal]
  map_smul' c p := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp [combineReal]
    · intro j; simp [combineReal]

/-- [source] CLS2011 [locator] Theorem 2.4.7, p.90, the product polytope.
[relation] the literal coordinate product of the two subsets of real vector spaces.
[status] definition [scope] convexity, finite generation and very ampleness are independent conclusions. -/
def productPolytope (P : Set (RealSpace n)) (Q : Set (RealSpace m)) :
    Set (RealSpace (n + m)) :=
  {x | (fun i : Fin n => x (i.castAdd m)) ∈ P ∧
    (fun j : Fin m => x (Fin.natAdd n j)) ∈ Q}

/-- [source] CLS2011 [locator] Proposition 2.4.9 and Exercise 1.3.13, pp.47,90.
[relation] reuse of the previously defined actual coordinate cone product.
[status] definition [scope] no additional product-cone axiom is assumed. -/
abbrev productCone (C : Cone n) (D : Cone m) : Cone (n + m) :=
  Chapter01.Section13.productCone C D

/-- [source] CLS2011 [locator] Proposition 2.4.9, p.90.
[relation] the set of all products of a cone in each specified collection.
[status] definition [scope] the fan axioms for this set are an independent target. -/
def productFan (fanSet : Set (Cone n)) (otherFan : Set (Cone m)) : Set (Cone (n + m)) :=
  {C | ∃ σ ∈ fanSet, ∃ τ ∈ otherFan, C = productCone σ τ}

/-- [source] CLS2011 [locator] §2.4, p.89; Theorem 2.4.7(a), p.90.
[relation] actual lattice-polytope, full-dimension and lattice-point product identities.
[status] statement; unproved [scope] the equality of lattice points uses the same coordinate concatenation as the geometric product. -/
def productPolytopeBasicStatement (P : Set (RealSpace n)) (Q : Set (RealSpace m)) : Prop :=
  LatticePolytope P → LatticePolytope Q → FullDimensional P → FullDimensional Q →
    LatticePolytope (productPolytope P Q) ∧ FullDimensional (productPolytope P Q) ∧
    LatticePoints (productPolytope P Q) =
      (fun p : Lattice n × Lattice m => combineLattice p.1 p.2) ''
        (LatticePoints P ×ˢ LatticePoints Q)

/-- [source] CLS2011 [locator] Theorem 2.4.7(a), p.90.
[relation] very ampleness of the actual product polytope.
[status] statement; unproved [scope] the source's full-dimensional context is stated explicitly. -/
def theorem_2_4_7a_Statement (P : Set (RealSpace n)) (Q : Set (RealSpace m)) : Prop :=
  VeryAmple P → VeryAmple Q → FullDimensional P → FullDimensional Q →
    VeryAmple (productPolytope P Q)

/-- [source] CLS2011 [locator] Theorem 2.4.7(a), proof, p.90.
[relation] the actual semigroup generated by product lattice-point differences is the product of the two generated semigroups.
[status] statement; unproved [scope] the two base points belong to their polytopes, so both difference generating sets contain zero. -/
def productVertexSemigroupStatement (P : Set (RealSpace n)) (Q : Set (RealSpace m))
    (v : Lattice n) (w : Lattice m) : Prop :=
  v ∈ LatticePoints P → w ∈ LatticePoints Q →
    vertexSemigroup (productPolytope P Q) (combineLattice v w) =
      Chapter01.Section13.productSemigroup (vertexSemigroup P v) (vertexSemigroup Q w)

/-- [source] CLS2011 [locator] Theorem 2.4.7(a), proof, p.90.
[relation] saturation in the actual ambient product lattice.
[status] statement; unproved [scope] intrinsic saturation in a smaller difference lattice is not substituted for ambient saturation. -/
def productSaturationStatement (S : AddSubmonoid (Lattice n))
    (T : AddSubmonoid (Lattice m)) : Prop :=
  IsSaturated S → IsSaturated T → IsSaturated (Chapter01.Section13.productSemigroup S T)

/-- [source] CLS2011 [locator] Theorem 2.4.7(b), p.90, χ^(m,m').
[relation] actual finite product configuration ordered by the same equivalence as the Segre coordinates.
[status] definition [scope] both component coordinate counts remain explicit. -/
def productConfiguration (A : Fin s → Lattice n) (B : Fin t → Lattice m) :
    Fin (s * t) → Lattice (n + m) :=
  fun k => combineLattice (A (finProdFinEquiv.symm k).1) (B (finProdFinEquiv.symm k).2)

/-- [source] CLS2011 [locator] Theorem 2.4.7(a), p.90, the coordinate count s=s₁s₂.
[relation] exact enumeration of the actual product lattice points and their finite cardinality.
[status] statement; unproved [scope] finiteness is asserted separately from ncard, whose default value on infinite sets is not used. -/
def productConfigurationStatement (P : Set (RealSpace n)) (Q : Set (RealSpace m))
    (A : Fin s → Lattice n) (B : Fin t → Lattice m) : Prop :=
  IsLatticePointConfiguration P A → IsLatticePointConfiguration Q B →
    IsLatticePointConfiguration (productPolytope P Q) (productConfiguration A B) ∧
    (LatticePoints (productPolytope P Q)).Finite ∧
    (LatticePoints (productPolytope P Q)).ncard = s * t

/-- [source] CLS2011 [locator] Theorem 2.4.7(b), proof, p.90, the product torus.
[relation] actual concatenation of invertible complex coordinates.
[status] definition [scope] no choice of an unrelated torus identification is made. -/
def productTorusPoint (z : Torus ℂ n) (w : Torus ℂ m) : Torus ℂ (n + m) :=
  Fin.addCases z w

/-- [source] CLS2011 [locator] Theorem 2.4.7(b), proof, p.90.
[relation] the specified product character evaluates as the product of the specified component characters.
[status] statement; unproved [scope] equality is in ℂˣ before any projectivization. -/
def productCharacterStatement (a : Lattice n) (b : Lattice m)
    (z : Torus ℂ n) (w : Torus ℂ m) : Prop :=
  character (combineLattice a b) (productTorusPoint z w) = character a z * character b w

/-- [source] CLS2011 [locator] Theorem 2.4.7(b) and Equation (2.4.1), pp.89--90.
[relation] exact equality between the Segre composition and the projective monomial map of the product configuration.
[status] statement; unproved [scope] positive coordinate counts and the actual nonzero-vector construction are retained. -/
def productSegreParametrizationStatement (A : Fin s → Lattice n) (B : Fin t → Lattice m)
    (hs : 0 < s) (ht : 0 < t) : Prop :=
  ∀ z : Torus ℂ n, ∀ w : Torus ℂ m,
    segreMap (projectiveMonomialPoint A hs z, projectiveMonomialPoint B ht w) =
      projectiveMonomialPoint (productConfiguration A B) (Nat.mul_pos hs ht) (productTorusPoint z w)

/-- [source] CLS2011 [locator] Theorem 2.4.7(b), proof, p.90, density of the product torus.
[relation] the projective Zariski closure of the actual Segre image of the two torus images is the product of their closures.
[status] statement; unproved [scope] this uses projective algebraic closure, not the classical Euclidean topology. -/
def productTorusDensityStatement (A : Fin s → Lattice n) (B : Fin t → Lattice m) : Prop :=
  0 < s → 0 < t →
    projectiveClosure (segreMap '' (projectiveMonomialImage A ×ˢ projectiveMonomialImage B)) =
      projectiveProduct (projectiveMonomialClosure A) (projectiveMonomialClosure B)

/-- [source] CLS2011 [locator] Theorem 2.4.7(b), p.90.
[relation] literal equality of the two projective subvarieties in the same Segre-ordered ambient space.
[status] statement; unproved [scope] the coordinate enumeration is fixed on both sides rather than compared only up to permutation. -/
def theorem_2_4_7b_Statement (P : Set (RealSpace n)) (Q : Set (RealSpace m))
    (A : Fin s → Lattice n) (B : Fin t → Lattice m) : Prop :=
  VeryAmple P → VeryAmple Q → FullDimensional P → FullDimensional Q →
    IsLatticePointConfiguration P A → IsLatticePointConfiguration Q B →
    projectiveMonomialClosure (productConfiguration A B) =
      projectiveProduct (projectiveMonomialClosure A) (projectiveMonomialClosure B)

/-- [source] CLS2011 [locator] Theorem 2.4.7(c), p.90.
[relation] the actual Segre map induces a regular isomorphism with regular inverse factor maps.
[status] statement; unproved [scope] this is the source's very ample embedding, with a specified map rather than an arbitrary equivalence. -/
def theorem_2_4_7c_Statement (P : Set (RealSpace n)) (Q : Set (RealSpace m))
    (A : Fin s → Lattice n) (B : Fin t → Lattice m) : Prop :=
  VeryAmple P → VeryAmple Q → FullDimensional P → FullDimensional Q →
    IsLatticePointConfiguration P A → IsLatticePointConfiguration Q B →
    ∃ e : BiprojectiveIso (projectiveMonomialClosure A ×ˢ projectiveMonomialClosure B)
        (projectiveMonomialClosure (productConfiguration A B)),
      ∀ p, (e.toEquiv p).val = segreMap p.val

/-- [source] CLS2011 [locator] Theorem 2.4.7(c), pp.89--90, replacement by suitable multiples.
[relation] arbitrary specified very ample realizations of the three polytopes are isomorphic by a map fixing the product torus.
[status] statement; unproved [scope] the three scales need not coincide; torus membership is explicit, preventing vacuous compatibility. -/
def productEmbeddingIndependenceStatement (P : Set (RealSpace n)) (Q : Set (RealSpace m))
    (E : PolytopeEmbeddingData P) (F : PolytopeEmbeddingData Q)
    (G : PolytopeEmbeddingData (productPolytope P Q)) : Prop :=
  LatticePolytope P → LatticePolytope Q → FullDimensional P → FullDimensional Q →
    (∀ z, projectiveMonomialPoint E.configuration E.coordinateCount_pos z ∈ embeddedPolytopeVariety E) ∧
    (∀ w, projectiveMonomialPoint F.configuration F.coordinateCount_pos w ∈ embeddedPolytopeVariety F) ∧
    ∃ e : BiprojectiveIso (embeddedPolytopeVariety E ×ˢ embeddedPolytopeVariety F)
        (embeddedPolytopeVariety G),
      ∀ z w, ∀ p : embeddedPolytopeVariety E ×ˢ embeddedPolytopeVariety F,
        p.val.1 = projectiveMonomialPoint E.configuration E.coordinateCount_pos z →
        p.val.2 = projectiveMonomialPoint F.configuration F.coordinateCount_pos w →
        (e.toEquiv p).val = projectiveMonomialPoint G.configuration G.coordinateCount_pos (productTorusPoint z w)

/-- [source] CLS2011 [locator] Exercise 2.4.4(a), p.92.
[relation] every pair of actual vertices gives a vertex of the actual product.
[status] statement; unproved [scope] all vertex predicates refer to supporting affine hyperplanes. -/
def exercise_2_4_4a_Statement (P : Set (RealSpace n)) (Q : Set (RealSpace m))
    (v : RealSpace n) (w : RealSpace m) : Prop :=
  LatticePolytope P → LatticePolytope Q → FullDimensional P → FullDimensional Q →
    IsVertex P v → IsVertex Q w → IsVertex (productPolytope P Q) (combineReal v w)

/-- [source] CLS2011 [locator] Exercise 2.4.4(b), p.92.
[relation] both the convex-hull presentation and exact vertex-set equality for the product.
[status] statement; unproved [scope] the two conclusions share the same actual image of vertex pairs. -/
def exercise_2_4_4b_Statement (P : Set (RealSpace n)) (Q : Set (RealSpace m)) : Prop :=
  LatticePolytope P → LatticePolytope Q → FullDimensional P → FullDimensional Q →
    let S := (fun p : RealSpace n × RealSpace m => combineReal p.1 p.2) '' (vertices P ×ˢ vertices Q)
    productPolytope P Q = convexHull ℝ S ∧ vertices (productPolytope P Q) = S

/-- [source] CLS2011 [locator] Exercise 2.4.5(a), p.92.
[relation] tangent cones and their dual normal cones commute with the actual vertex product.
[status] statement; unproved [scope] the vertex normal cones are defined independently using actual facet normals. -/
def exercise_2_4_5a_Statement (P : Set (RealSpace n)) (Q : Set (RealSpace m))
    (v : RealSpace n) (w : RealSpace m) : Prop :=
  LatticePolytope P → LatticePolytope Q → FullDimensional P → FullDimensional Q →
    IsVertex P v → IsVertex Q w →
    tangentCone (productPolytope P Q) (combineReal v w) = productCone (tangentCone P v) (tangentCone Q w) ∧
    normalCone (productPolytope P Q) {combineReal v w} = productCone (normalCone P {v}) (normalCone Q {w})

/-- [source] CLS2011 [locator] Exercise 2.4.5(b), p.92.
[relation] all and only faces of the product cone are products of component faces.
[status] statement; unproved [scope] rational polyhedral cones need not be strongly convex or full dimensional here. -/
def exercise_2_4_5b_Statement (C : Cone n) (D : Cone m) (F : Cone (n + m)) : Prop :=
  RationalPolyhedral C → RationalPolyhedral D →
    (Chapter01.Cones.IsFace F (productCone C D) ↔
      ∃ C' : Cone n, ∃ D' : Cone m, Chapter01.Cones.IsFace C' C ∧
        Chapter01.Cones.IsFace D' D ∧ F = productCone C' D')

/-- [source] CLS2011 [locator] Proposition 2.4.9 and Exercise 2.4.5(c), pp.90,92.
[relation] literal equality of the independently defined normal fan and product fan.
[status] statement; unproved [scope] the two polytopes have their full-dimensional lattice-polytope hypotheses. -/
def proposition_2_4_9_Statement (P : Set (RealSpace n)) (Q : Set (RealSpace m)) : Prop :=
  LatticePolytope P → LatticePolytope Q → FullDimensional P → FullDimensional Q →
    normalFan (productPolytope P Q) = productFan (normalFan P) (normalFan Q)

/-- [source] CLS2011 [locator] Proposition 2.4.9, p.90; Definition 3.1.2, p.106, product fans.
[relation] the actual collection of product cones satisfies the independently defined fan axioms.
[status] statement; unproved [scope] includes empty fans and rank-zero lattices. -/
def productFanAxiomsStatement (fanSet : Set (Cone n)) (otherFan : Set (Cone m)) : Prop :=
  IsFan fanSet → IsFan otherFan → IsFan (productFan fanSet otherFan)

/-- [source] CLS2011 [locator] Equation (2.4.2) and its product-cover argument, p.91.
[relation] the actual Segre product is covered by standard affine charts indexed by pairs of vertices.
[status] statement; unproved [scope] the nonvanishing coordinate is exactly the product of the chosen component coordinates. -/
def productVertexChartCoverStatement (P : Set (RealSpace n)) (Q : Set (RealSpace m))
    (A : Fin s → Lattice n) (B : Fin t → Lattice m) : Prop :=
  LatticePolytope P → LatticePolytope Q → IsLatticePointConfiguration P A →
    IsLatticePointConfiguration Q B →
    ∀ p ∈ projectiveProduct (projectiveMonomialClosure A) (projectiveMonomialClosure B),
      ∃ i : Fin s, ∃ j : Fin t, IsVertex P (realize (A i)) ∧ IsVertex Q (realize (B j)) ∧
        p ∈ projectiveChart (projectiveProduct (projectiveMonomialClosure A) (projectiveMonomialClosure B))
          (finProdFinEquiv (i, j))

/-- [source] CLS2011 [locator] Equation (2.4.2) and the affine-product gluing argument, p.91.
[relation] normalization in a Segre chart is the product of the two normalized affine coordinate vectors.
[status] statement; unproved [scope] the formula fixes every coordinate and holds on the actual overlapping affine chart domains. -/
def productAffineChartCoordinatesStatement (p : ProjectivePoint s) (q : ProjectivePoint t)
    (i : Fin s) (j : Fin t) : Prop :=
  p.rep i ≠ 0 → q.rep j ≠ 0 →
    ∀ k : Fin s, ∀ l : Fin t,
      normalizedRepresentative (finProdFinEquiv (i, j)) (segreMap (p, q)) (finProdFinEquiv (k, l)) =
        normalizedRepresentative i p k * normalizedRepresentative j q l

/-- [source] CLS2011 [locator] Example 2.4.8, p.90, Δ_n×Δ_m.
[relation] the exact product of the two standard simplex configurations has Segre image P^n×P^m.
[status] statement; unproved [scope] this fixes the product embedding and its actual lattice-point enumeration. -/
def example_2_4_8_SimplexProductStatement (n m : ℕ) : Prop :=
  IsLatticePointConfiguration (productPolytope (standardSimplex n) (standardSimplex m))
    (productConfiguration (standardProjectiveConfiguration n) (standardProjectiveConfiguration m)) ∧
  projectiveMonomialClosure (productConfiguration (standardProjectiveConfiguration n) (standardProjectiveConfiguration m)) =
    projectiveProduct (Set.univ : Set (ProjectivePoint (n + 1))) (Set.univ : Set (ProjectivePoint (m + 1)))

/-- [source] CLS2011 [locator] Example 2.4.8, p.90, the cube and three copies of P¹.
[relation] the threefold product configuration gives the iterated Segre image of three actual projective lines.
[status] statement; unproved [scope] the cube is [0,1]^3; translation and positive dilation relate it to Figure 8's symmetric cube. -/
def example_2_4_8_CubeStatement : Prop :=
  let A := standardProjectiveConfiguration 1
  IsLatticePointConfiguration (unitCube 3) (productConfiguration (productConfiguration A A) A) ∧
    projectiveMonomialClosure (productConfiguration (productConfiguration A A) A) =
      projectiveProduct (projectiveProduct (Set.univ : Set (ProjectivePoint 2))
        (Set.univ : Set (ProjectivePoint 2))) (Set.univ : Set (ProjectivePoint 2))

/-- [source] CLS2011 [locator] Example 2.4.10, p.91, the interval [a,b].
[relation] actual closed interval in the fixed rank-one lattice coordinate.
[status] definition [scope] a<b is required by the subsequent fan and variety assertions. -/
def latticeInterval (a b : ℤ) : Set (RealSpace 1) :=
  {x | (a : ℝ) ≤ x 0 ∧ x 0 ≤ (b : ℝ)}

/-- [source] CLS2011 [locator] Example 2.4.10 and Figure 12, p.91.
[relation] exact three-cone fan of an interval and its four-quadrant product fan for a rectangle.
[status] statement; unproved [scope] all endpoints are integral and both intervals are nondegenerate. -/
def example_2_4_10_FanStatement (a b c d : ℤ) : Prop :=
  a < b → c < d →
    normalFan (latticeInterval a b) = simplexFan 1 ∧
    normalFan (productPolytope (latticeInterval a b) (latticeInterval c d)) =
      productFan (simplexFan 1) (simplexFan 1)

/-- [source] CLS2011 [locator] Example 2.4.10, p.91.
[relation] every actual embedded interval variety is regularly isomorphic to P¹, and each rectangle realization to P¹×P¹.
[status] statement; unproved [scope] the isomorphisms concern explicit very ample embedding data, with no chosen unproved abstract quotient. -/
def example_2_4_10_VarietyStatement (a b c d : ℤ)
    (E : PolytopeEmbeddingData (latticeInterval a b))
    (F : PolytopeEmbeddingData (productPolytope (latticeInterval a b) (latticeInterval c d))) : Prop :=
  a < b → c < d →
    Nonempty (ProjectiveIso (embeddedPolytopeVariety E) (Set.univ : Set (ProjectivePoint 2))) ∧
    Nonempty (BiprojectiveIso ((Set.univ : Set (ProjectivePoint 2)) ×ˢ (Set.univ : Set (ProjectivePoint 2)))
      (embeddedPolytopeVariety F))

end Toric.CLS.Chapter02.Products
