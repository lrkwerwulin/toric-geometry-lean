module
public import Toric.ProjectiveLineFibrationStatements
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# The algebraic P1 Laurent potential as an actual scheme morphism

The source is Spec k[z,z^{-1}], constructed from Mathlib's LaurentPolynomial
ring, and the target is Spec k[t]. The k-algebra map t maps to z+q*z^{-1}
defines an actual scheme morphism over Spec k. A second actual scheme is
Spec (k[t][x]/(x^2-t*x+q)); the evaluation x maps to z gives a prescribed
comparison morphism over the same target.

For q a unit, the quotient root is a unit with the explicitly proved inverse
q^{-1}*(t-x), so the reverse Laurent ring map is constructed as well. The
comparison's bijectivity and its inverse identities remain named propositions.
The monic quotient already has a constructed two-element basis over a nonzero
base ring, and its finite, free and flat module structures and finite/flat
scheme structure map are proved using existing Mathlib APIs. The transfer of
these properties to the Laurent potential remains a separate collection of
targets, with q a unit explicit.

The k[t]-action used in those targets is explicitly t maps to W. Both its
Algebra structure and its Algebra.toModule structure are specified, since
LaurentPolynomial also has an independent default polynomial Module instance
with t maps to z. Installing the Algebra instance alone does not override it. Rank two is stated
as bijectivity of the actual coordinate map (a,b) maps to a(W)+b(W)*z; this
avoids an unsupported numerical-rank assertion over the zero ring.

The actual Laurent evaluation at complex units is proved equal to the earlier
whole-torus superpotential and to its annulus restriction. Finite/flat targets
refer to the algebraic scheme map on the whole torus. They make no such claim
about the analytic annulus restriction, no scheme analytification comparison,
and no critical-locus, properness, enumerative, Fano or mirror-equivalence claim.

Primary sources: Auroux2007 v2, Proposition 4.3 and equation (4.2), p.15,
and the restricted-domain discussion, p.17; the monic quotient basis recalled
in the proof of Stacks Lemma 10.29.9, tag 00FD; Stacks Definition 29.45.1(2),
tag 01WH, and Lemma 29.49.2, tag 02KB. The quadratic presentation is an
explicit algebraic consequence of the Laurent formula, not a quoted theorem
about arbitrary coefficient rings in Auroux.
-/

open CategoryTheory AlgebraicGeometry
open scoped Polynomial LaurentPolynomial

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
@[expose] public noncomputable section
namespace Toric.ProjectiveLineLGAlgebraStatements
universe u
variable (k : Type u) [CommRing k]

/-- The actual Laurent coordinate ring k[z,z^{-1}].

[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[status] definition
[scope] An actual construction over the stated commutative coefficient ring. No geometric mirror equivalence is assumed.
-/
abbrev LaurentCoordinateAlgebra := LaurentPolynomial k

/-- The Laurent monomial z.

[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[status] definition
[scope] An actual construction over the stated commutative coefficient ring. No geometric mirror equivalence is assumed.
-/
def coordinate : LaurentCoordinateAlgebra k := LaurentPolynomial.T 1

/-- The Laurent monomial z^{-1}.

[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[status] definition
[scope] An actual construction over the stated commutative coefficient ring. No geometric mirror equivalence is assumed.
-/
def inverseCoordinate : LaurentCoordinateAlgebra k := LaurentPolynomial.T (-1)

/-- The two named Laurent coordinates are mutual inverses.

[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[status] proved
[scope] An actual construction over the stated commutative coefficient ring. No geometric mirror equivalence is assumed.
-/
theorem coordinate_mul_inverse : coordinate k * inverseCoordinate k = 1 := by
  rw [coordinate, inverseCoordinate, ← LaurentPolynomial.T_add]
  norm_num

/-- The actual Laurent polynomial z+q*z^{-1}.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[status] definition
[scope] Auroux supplies the complex toric formula; this implementation extends the finite algebraic expression to an arbitrary commutative ring and arbitrary parameter q. No Fano or disc-count claim is transferred to that generality.
-/
def potential (q : k) : LaurentCoordinateAlgebra k :=
  coordinate k + LaurentPolynomial.C q * inverseCoordinate k

/-- The actual k-algebra map k[t] to the Laurent ring sending t to W.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/AlgebraMap.lean, Polynomial.aeval, aeval_X and aeval_C.
[relation] existing polynomial universal algebra map
[status] definition
[scope] Auroux supplies the complex toric formula; this implementation extends the finite algebraic expression to an arbitrary commutative ring and arbitrary parameter q. No Fano or disc-count claim is transferred to that generality.
-/
def potentialHom (q : k) : Polynomial k →ₐ[k] LaurentCoordinateAlgebra k :=
  Polynomial.aeval (potential k q)

/-- The target coordinate pulls back to the specified Laurent potential.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/AlgebraMap.lean, Polynomial.aeval, aeval_X and aeval_C.
[relation] existing polynomial universal algebra map
[status] proved
[scope] Auroux supplies the complex toric formula; this implementation extends the finite algebraic expression to an arbitrary commutative ring and arbitrary parameter q. No Fano or disc-count claim is transferred to that generality.
-/
@[simp] theorem potentialHom_X (q : k) : potentialHom k q Polynomial.X = potential k q :=
  Polynomial.aeval_X _

/-- The potential homomorphism preserves the given coefficient embedding.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/AlgebraMap.lean, Polynomial.aeval, aeval_X and aeval_C.
[relation] existing polynomial universal algebra map
[status] proved
[scope] Auroux supplies the complex toric formula; this implementation extends the finite algebraic expression to an arbitrary commutative ring and arbitrary parameter q. No Fano or disc-count claim is transferred to that generality.
-/
@[simp] theorem potentialHom_C (q r : k) :
    potentialHom k q (Polynomial.C r) = LaurentPolynomial.C r := by
  exact Polynomial.aeval_C _ _

/-- The actual affine scheme Spec k[z,z^{-1}].

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Scheme.lean, AlgebraicGeometry.Spec.map and Spec.map_comp; Mathlib/Algebra/Category/Ring/Basic.lean, CommRingCat.ofHom.
[relation] existing contravariant spectrum and ring-map API
[status] definition
[scope] Actual Scheme objects and the spectrum of an explicit ring map. The source is the whole Laurent scheme. No analytic annulus or analytification identification is an input.
-/
def mirrorScheme : Scheme := Spec (CommRingCat.of (LaurentCoordinateAlgebra k))

/-- The actual affine-line scheme Spec k[t].

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Scheme.lean, AlgebraicGeometry.Spec.map and Spec.map_comp; Mathlib/Algebra/Category/Ring/Basic.lean, CommRingCat.ofHom.
[relation] existing contravariant spectrum and ring-map API
[status] definition
[scope] Actual Scheme objects and the spectrum of an explicit ring map. The source is the whole Laurent scheme. No analytic annulus or analytification identification is an input.
-/
def potentialTarget : Scheme := Spec (CommRingCat.of (Polynomial k))

/-- The algebraic Landau-Ginzburg map induced by the specified Laurent polynomial.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Scheme.lean, AlgebraicGeometry.Spec.map and Spec.map_comp; Mathlib/Algebra/Category/Ring/Basic.lean, CommRingCat.ofHom.
[relation] existing contravariant spectrum and ring-map API
[status] definition
[scope] Actual Scheme objects and the spectrum of an explicit ring map. The source is the whole Laurent scheme. No analytic annulus or analytification identification is an input.
-/
def potentialMorphism (q : k) : mirrorScheme k ⟶ potentialTarget k :=
  Spec.map (CommRingCat.ofHom (potentialHom k q).toRingHom)

/-- The coefficient-ring structure map of the algebraic mirror source.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Scheme.lean, AlgebraicGeometry.Spec.map and Spec.map_comp; Mathlib/Algebra/Category/Ring/Basic.lean, CommRingCat.ofHom.
[relation] existing contravariant spectrum and ring-map API
[status] definition
[scope] Actual Scheme objects and the spectrum of an explicit ring map. The source is the whole Laurent scheme. No analytic annulus or analytification identification is an input.
-/
def mirrorStructureMap : mirrorScheme k ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (LaurentCoordinateAlgebra k)))

/-- The coefficient-ring structure map of the affine-line target.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Scheme.lean, AlgebraicGeometry.Spec.map and Spec.map_comp; Mathlib/Algebra/Category/Ring/Basic.lean, CommRingCat.ofHom.
[relation] existing contravariant spectrum and ring-map API
[status] definition
[scope] Actual Scheme objects and the spectrum of an explicit ring map. The source is the whole Laurent scheme. No analytic annulus or analytification identification is an input.
-/
def targetStructureMap : potentialTarget k ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))

/-- The algebraic Laurent-potential morphism is over Spec k.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Scheme.lean, AlgebraicGeometry.Spec.map and Spec.map_comp; Mathlib/Algebra/Category/Ring/Basic.lean, CommRingCat.ofHom.
[relation] existing contravariant spectrum and ring-map API
[status] proved
[scope] Actual Scheme objects and the spectrum of an explicit ring map. The source is the whole Laurent scheme. No analytic annulus or analytification identification is an input.
-/
theorem potentialMorphism_over (q : k) :
    potentialMorphism k q ≫ targetStructureMap k = mirrorStructureMap k := by
  dsimp only [potentialMorphism, targetStructureMap, mirrorStructureMap, mirrorScheme, potentialTarget]
  erw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact (potentialHom k q).commutes r

/-- The explicit two-variable relation x^2-t*x+q, viewed over k[t].

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot, mk, root, eval₂_root, liftAlgHom, liftAlgHom_root and liftAlgHom_of.
[relation] existing principal-ideal quotient and its universal map
[status] definition
[scope] Explicit algebraic construction derived by multiplying t=z+q/z by z. The relation and map exist for arbitrary q; their being an isomorphism requires the separate unit-parameter target.
-/
def quadraticPolynomial (q : k) : Polynomial (Polynomial k) :=
  Polynomial.X ^ 2 - Polynomial.C Polynomial.X * Polynomial.X +
    Polynomial.C (Polynomial.C q)

/-- The displayed relation is monic in x over every commutative coefficient ring.

[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Monic.lean, Polynomial.monic_X_pow_add; Mathlib/Algebra/Polynomial/Degree/SmallDegree.lean, degree_linear_lt and natDegree_quadratic.
[relation] existing monicity and degree calculation
[status] proved
[scope] Explicit algebraic construction derived by multiplying t=z+q/z by z. The relation and map exist for arbitrary q; their being an isomorphism requires the separate unit-parameter target.
-/
theorem quadraticPolynomial_monic (q : k) : (quadraticPolynomial k q).Monic := by
  have heq : quadraticPolynomial k q = Polynomial.X ^ 2 +
      (Polynomial.C (-Polynomial.X) * Polynomial.X + Polynomial.C (Polynomial.C q)) := by
    simp only [quadraticPolynomial, map_neg]
    ring
  rw [heq]
  exact Polynomial.monic_X_pow_add Polynomial.degree_linear_lt

/-- Over a nonzero coefficient ring the displayed relation has degree exactly two in x.

[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Monic.lean, Polynomial.monic_X_pow_add; Mathlib/Algebra/Polynomial/Degree/SmallDegree.lean, degree_linear_lt and natDegree_quadratic.
[relation] existing monicity and degree calculation
[status] proved
[scope] Explicit algebraic construction derived by multiplying t=z+q/z by z. The relation and map exist for arbitrary q; their being an isomorphism requires the separate unit-parameter target.
-/
theorem quadraticPolynomial_natDegree [Nontrivial k] (q : k) :
    (quadraticPolynomial k q).natDegree = 2 := by
  have heq : quadraticPolynomial k q = Polynomial.C 1 * Polynomial.X ^ 2 +
      Polynomial.C (-Polynomial.X) * Polynomial.X + Polynomial.C (Polynomial.C q) := by
    simp only [quadraticPolynomial, map_neg, map_one]
    ring
  rw [heq]
  exact Polynomial.natDegree_quadratic one_ne_zero

/-- The actual quotient k[t][x]/(x^2-t*x+q).

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot, mk, root, eval₂_root, liftAlgHom, liftAlgHom_root and liftAlgHom_of.
[relation] existing principal-ideal quotient and its universal map
[status] definition
[scope] Explicit algebraic construction derived by multiplying t=z+q/z by z. The relation and map exist for arbitrary q; their being an isomorphism requires the separate unit-parameter target.
-/
abbrev QuadraticAlgebra (q : k) := AdjoinRoot (quadraticPolynomial k q)

/-- The actual principal-ideal quotient ring map.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot, mk, root, eval₂_root, liftAlgHom, liftAlgHom_root and liftAlgHom_of.
[relation] existing principal-ideal quotient and its universal map
[status] definition
[scope] Explicit algebraic construction derived by multiplying t=z+q/z by z. The relation and map exist for arbitrary q; their being an isomorphism requires the separate unit-parameter target.
-/
def quadraticQuotientMap (q : k) :
    Polynomial (Polynomial k) →+* QuadraticAlgebra k q :=
  AdjoinRoot.mk (quadraticPolynomial k q)

/-- The image of x in the actual quadratic quotient.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot, mk, root, eval₂_root, liftAlgHom, liftAlgHom_root and liftAlgHom_of.
[relation] existing principal-ideal quotient and its universal map
[status] definition
[scope] Explicit algebraic construction derived by multiplying t=z+q/z by z. The relation and map exist for arbitrary q; their being an isomorphism requires the separate unit-parameter target.
-/
def quadraticRoot (q : k) : QuadraticAlgebra k q :=
  AdjoinRoot.root (quadraticPolynomial k q)

/-- The chosen quotient root satisfies its displayed quadratic equation.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot, mk, root, eval₂_root, liftAlgHom, liftAlgHom_root and liftAlgHom_of.
[relation] existing principal-ideal quotient and its universal map
[status] proved
[scope] Explicit algebraic construction derived by multiplying t=z+q/z by z. The relation and map exist for arbitrary q; their being an isomorphism requires the separate unit-parameter target.
-/
theorem quadraticRelation (q : k) :
    quadraticRoot k q ^ 2 -
        algebraMap (Polynomial k) (QuadraticAlgebra k q) Polynomial.X * quadraticRoot k q +
        algebraMap k (QuadraticAlgebra k q) q = 0 := by
  have h := AdjoinRoot.eval₂_root (quadraticPolynomial k q)
  change Polynomial.eval₂ (algebraMap (Polynomial k) (QuadraticAlgebra k q))
    (quadraticRoot k q)
    (Polynomial.X ^ 2 - Polynomial.C Polynomial.X * Polynomial.X +
      Polynomial.C (Polynomial.C q)) = 0 at h
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
  exact h

/-- Substituting t=W and x=z annihilates the quadratic relation.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot, mk, root, eval₂_root, liftAlgHom, liftAlgHom_root and liftAlgHom_of.
[relation] existing principal-ideal quotient and its universal map
[status] proved
[scope] Explicit algebraic construction derived by multiplying t=z+q/z by z. The relation and map exist for arbitrary q; their being an isomorphism requires the separate unit-parameter target.
-/
theorem quadraticEvaluation (q : k) :
    (quadraticPolynomial k q).eval₂ (potentialHom k q).toRingHom (coordinate k) = 0 := by
  simp only [quadraticPolynomial, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, potentialHom_X, potentialHom_C]
  dsimp [potential]
  calc
    _ = LaurentPolynomial.C q * (1 - coordinate k * inverseCoordinate k) := by ring
    _ = 0 := by rw [coordinate_mul_inverse]; ring

/-- The prescribed quotient-to-Laurent k-algebra map, obtained by the quotient universal property.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot, mk, root, eval₂_root, liftAlgHom, liftAlgHom_root and liftAlgHom_of.
[relation] existing principal-ideal quotient and its universal map
[status] definition
[scope] Explicit algebraic construction derived by multiplying t=z+q/z by z. The relation and map exist for arbitrary q; their being an isomorphism requires the separate unit-parameter target.
-/
def quadraticToLaurent (q : k) : QuadraticAlgebra k q →ₐ[k] LaurentCoordinateAlgebra k :=
  AdjoinRoot.liftAlgHom (quadraticPolynomial k q) (potentialHom k q) (coordinate k)
    (quadraticEvaluation k q)

/-- The prescribed quotient comparison sends its root to z.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot, mk, root, eval₂_root, liftAlgHom, liftAlgHom_root and liftAlgHom_of.
[relation] existing principal-ideal quotient and its universal map
[status] proved
[scope] Explicit algebraic construction derived by multiplying t=z+q/z by z. The relation and map exist for arbitrary q; their being an isomorphism requires the separate unit-parameter target.
-/
@[simp] theorem quadraticToLaurent_root (q : k) :
    quadraticToLaurent k q (quadraticRoot k q) = coordinate k := by
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The prescribed comparison is compatible with the base coordinate t maps to W.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot, mk, root, eval₂_root, liftAlgHom, liftAlgHom_root and liftAlgHom_of.
[relation] existing principal-ideal quotient and its universal map
[status] proved
[scope] Explicit algebraic construction derived by multiplying t=z+q/z by z. The relation and map exist for arbitrary q; their being an isomorphism requires the separate unit-parameter target.
-/
@[simp] theorem quadraticToLaurent_base (q : k) (p : Polynomial k) :
    quadraticToLaurent k q (algebraMap (Polynomial k) (QuadraticAlgebra k q) p) =
      potentialHom k q p := by
  exact AdjoinRoot.liftAlgHom_of _ _ _ _ _

/-- The actual affine scheme of the quadratic quotient.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot, mk, root, eval₂_root, liftAlgHom, liftAlgHom_root and liftAlgHom_of.
[relation] existing principal-ideal quotient and its universal map
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Scheme.lean, AlgebraicGeometry.Spec.map and Spec.map_comp; Mathlib/Algebra/Category/Ring/Basic.lean, CommRingCat.ofHom.
[relation] existing contravariant spectrum and ring-map API
[status] definition
[scope] Explicit algebraic construction derived by multiplying t=z+q/z by z. The relation and map exist for arbitrary q; their being an isomorphism requires the separate unit-parameter target.
-/
def quadraticScheme (q : k) : Scheme := Spec (CommRingCat.of (QuadraticAlgebra k q))

/-- The actual quadratic scheme map to Spec k[t].

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot, mk, root, eval₂_root, liftAlgHom, liftAlgHom_root and liftAlgHom_of.
[relation] existing principal-ideal quotient and its universal map
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Scheme.lean, AlgebraicGeometry.Spec.map and Spec.map_comp; Mathlib/Algebra/Category/Ring/Basic.lean, CommRingCat.ofHom.
[relation] existing contravariant spectrum and ring-map API
[status] definition
[scope] Explicit algebraic construction derived by multiplying t=z+q/z by z. The relation and map exist for arbitrary q; their being an isomorphism requires the separate unit-parameter target.
-/
def quadraticStructureMap (q : k) : quadraticScheme k q ⟶ potentialTarget k :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) (QuadraticAlgebra k q)))

/-- The actual scheme comparison induced by the quotient-to-Laurent map.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot, mk, root, eval₂_root, liftAlgHom, liftAlgHom_root and liftAlgHom_of.
[relation] existing principal-ideal quotient and its universal map
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Scheme.lean, AlgebraicGeometry.Spec.map and Spec.map_comp; Mathlib/Algebra/Category/Ring/Basic.lean, CommRingCat.ofHom.
[relation] existing contravariant spectrum and ring-map API
[status] definition
[scope] Explicit algebraic construction derived by multiplying t=z+q/z by z. The relation and map exist for arbitrary q; their being an isomorphism requires the separate unit-parameter target.
-/
def presentationMorphism (q : k) : mirrorScheme k ⟶ quadraticScheme k q :=
  Spec.map (CommRingCat.ofHom (quadraticToLaurent k q).toRingHom)

/-- The prescribed presentation morphism commutes with the maps to the affine line.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot, mk, root, eval₂_root, liftAlgHom, liftAlgHom_root and liftAlgHom_of.
[relation] existing principal-ideal quotient and its universal map
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Scheme.lean, AlgebraicGeometry.Spec.map and Spec.map_comp; Mathlib/Algebra/Category/Ring/Basic.lean, CommRingCat.ofHom.
[relation] existing contravariant spectrum and ring-map API
[status] proved
[scope] Explicit algebraic construction derived by multiplying t=z+q/z by z. The relation and map exist for arbitrary q; their being an isomorphism requires the separate unit-parameter target.
-/
theorem presentationMorphism_over (q : k) :
    presentationMorphism k q ≫ quadraticStructureMap k q = potentialMorphism k q := by
  dsimp only [presentationMorphism, quadraticStructureMap, potentialMorphism, mirrorScheme,
    quadraticScheme, potentialTarget]
  erw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  exact quadraticToLaurent_base k q p


/-- The explicit candidate inverse q^{-1}*(t-x) in the quotient, for q a unit.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot, mk, root, eval₂_root, liftAlgHom, liftAlgHom_root and liftAlgHom_of.
[relation] existing principal-ideal quotient and its universal map
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[status] definition
[scope] The parameter is an actual unit of k. Invertibility of the quotient root is proved from its equation using the displayed inverse q^{-1}*(t-x); no isomorphism or domain assumption is supplied.
-/
def quadraticRootInverse (q : kˣ) : QuadraticAlgebra k (q : k) :=
  algebraMap k (QuadraticAlgebra k (q : k)) (↑(q⁻¹) : k) *
    (algebraMap (Polynomial k) (QuadraticAlgebra k (q : k)) Polynomial.X -
      quadraticRoot k (q : k))

/-- The quadratic relation proves that the specified candidate is an inverse of x.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot, mk, root, eval₂_root, liftAlgHom, liftAlgHom_root and liftAlgHom_of.
[relation] existing principal-ideal quotient and its universal map
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[status] proved
[scope] The parameter is an actual unit of k. Invertibility of the quotient root is proved from its equation using the displayed inverse q^{-1}*(t-x); no isomorphism or domain assumption is supplied.
-/
theorem quadraticRoot_mul_inverse (q : kˣ) :
    quadraticRoot k (q : k) * quadraticRootInverse k q = 1 := by
  have hrel : quadraticRoot k (q : k) *
      (algebraMap (Polynomial k) (QuadraticAlgebra k (q : k)) Polynomial.X -
        quadraticRoot k (q : k)) = algebraMap k (QuadraticAlgebra k (q : k)) (q : k) := by
    linear_combination -(quadraticRelation k (q : k))
  unfold quadraticRootInverse
  calc
    _ = algebraMap k (QuadraticAlgebra k (q : k)) (↑(q⁻¹) : k) *
        (quadraticRoot k (q : k) *
          (algebraMap (Polynomial k) (QuadraticAlgebra k (q : k)) Polynomial.X -
            quadraticRoot k (q : k))) := by ring
    _ = 1 := by rw [hrel, ← map_mul]; simp

/-- The actual quotient root packaged as a unit using the proved inverse identity.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot, mk, root, eval₂_root, liftAlgHom, liftAlgHom_root and liftAlgHom_of.
[relation] existing principal-ideal quotient and its universal map
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[status] definition
[scope] The parameter is an actual unit of k. Invertibility of the quotient root is proved from its equation using the displayed inverse q^{-1}*(t-x); no isomorphism or domain assumption is supplied.
-/
def quadraticRootUnit (q : kˣ) : (QuadraticAlgebra k (q : k))ˣ where
  val := quadraticRoot k (q : k)
  inv := quadraticRootInverse k q
  val_inv := quadraticRoot_mul_inverse k q
  inv_val := by rw [mul_comm]; exact quadraticRoot_mul_inverse k q

/-- The reverse Laurent ring map evaluated at the actual quotient root unit.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot, mk, root, eval₂_root, liftAlgHom, liftAlgHom_root and liftAlgHom_of.
[relation] existing principal-ideal quotient and its universal map
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[status] definition
[scope] The parameter is an actual unit of k. Invertibility of the quotient root is proved from its equation using the displayed inverse q^{-1}*(t-x); no isomorphism or domain assumption is supplied.
-/
def laurentToQuadratic (q : kˣ) : LaurentCoordinateAlgebra k →+* QuadraticAlgebra k (q : k) :=
  LaurentPolynomial.eval₂ (algebraMap k (QuadraticAlgebra k (q : k))) (quadraticRootUnit k q)

/-- The reverse map sends z to the prescribed quadratic root.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot, mk, root, eval₂_root, liftAlgHom, liftAlgHom_root and liftAlgHom_of.
[relation] existing principal-ideal quotient and its universal map
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[status] proved
[scope] The parameter is an actual unit of k. Invertibility of the quotient root is proved from its equation using the displayed inverse q^{-1}*(t-x); no isomorphism or domain assumption is supplied.
-/
@[simp] theorem laurentToQuadratic_coordinate (q : kˣ) :
    laurentToQuadratic k q (coordinate k) = quadraticRoot k (q : k) := by
  change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T (1 : ℤ)) = _
  rw [LaurentPolynomial.eval₂_T]
  simp [quadraticRootUnit]

/-- The reverse map respects the coefficient embedding.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot, mk, root, eval₂_root, liftAlgHom, liftAlgHom_root and liftAlgHom_of.
[relation] existing principal-ideal quotient and its universal map
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[status] proved
[scope] The parameter is an actual unit of k. Invertibility of the quotient root is proved from its equation using the displayed inverse q^{-1}*(t-x); no isomorphism or domain assumption is supplied.
-/
@[simp] theorem laurentToQuadratic_C (q : kˣ) (r : k) :
    laurentToQuadratic k q (LaurentPolynomial.C r) =
      algebraMap k (QuadraticAlgebra k (q : k)) r :=
  LaurentPolynomial.eval₂_C _ _ r

/-- The constructed two-element power basis of the monic quotient over k[t].

[source] Stacks00FD
[locator] Lemma 10.29.9, first paragraph of proof: quotient by a polynomial with unit leading coefficient has the displayed power basis.
[relation] specialization of the explicitly recalled monic-quotient basis fact, not of the lemma's image theorem
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot.powerBasis', Polynomial.Monic.finite_adjoinRoot and free_adjoinRoot; Mathlib/LinearAlgebra/Basis/Defs.lean, Module.Basis.reindex.
[relation] existing constructed quotient basis and finite/free consequences
[status] definition
[scope] This result concerns the monic quadratic quotient itself, for arbitrary q. It does not use the Laurent presentation isomorphism proved independently in ProjectiveLineLGPresentationStatements. Nontrivial k is explicit for the proved natDegree=2 reindexing; the basis comes from powers of the prescribed root.
-/
def quadraticBasis [Nontrivial k] (q : k) :
    Module.Basis (Fin 2) (Polynomial k) (QuadraticAlgebra k q) :=
  (AdjoinRoot.powerBasis' (quadraticPolynomial_monic k q)).basis.reindex
    (finCongr (quadraticPolynomial_natDegree k q))

/-- The monic quotient is a finite module over k[t].

[source] Stacks00FD
[locator] Lemma 10.29.9, first paragraph of proof: quotient by a polynomial with unit leading coefficient has the displayed power basis.
[relation] specialization of the explicitly recalled monic-quotient basis fact, not of the lemma's image theorem
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot.powerBasis', Polynomial.Monic.finite_adjoinRoot and free_adjoinRoot; Mathlib/LinearAlgebra/Basis/Defs.lean, Module.Basis.reindex.
[relation] existing constructed quotient basis and finite/free consequences
[status] proved
[scope] This result concerns the monic quadratic quotient itself, for arbitrary q. It does not use the Laurent presentation isomorphism proved independently in ProjectiveLineLGPresentationStatements.
-/
theorem quadraticFinite (q : k) : Module.Finite (Polynomial k) (QuadraticAlgebra k q) :=
  (quadraticPolynomial_monic k q).finite_adjoinRoot

/-- The monic quotient is a free module over k[t].

[source] Stacks00FD
[locator] Lemma 10.29.9, first paragraph of proof: quotient by a polynomial with unit leading coefficient has the displayed power basis.
[relation] specialization of the explicitly recalled monic-quotient basis fact, not of the lemma's image theorem
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot.powerBasis', Polynomial.Monic.finite_adjoinRoot and free_adjoinRoot; Mathlib/LinearAlgebra/Basis/Defs.lean, Module.Basis.reindex.
[relation] existing constructed quotient basis and finite/free consequences
[status] proved
[scope] This result concerns the monic quadratic quotient itself, for arbitrary q. It does not use the Laurent presentation isomorphism proved independently in ProjectiveLineLGPresentationStatements.
-/
theorem quadraticFree (q : k) : Module.Free (Polynomial k) (QuadraticAlgebra k q) :=
  (quadraticPolynomial_monic k q).free_adjoinRoot

/-- The monic quotient is a flat module over k[t].

[source] Stacks00FD
[locator] Lemma 10.29.9, first paragraph of proof: quotient by a polynomial with unit leading coefficient has the displayed power basis.
[relation] specialization of the explicitly recalled monic-quotient basis fact, not of the lemma's image theorem
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot.powerBasis', Polynomial.Monic.finite_adjoinRoot and free_adjoinRoot; Mathlib/LinearAlgebra/Basis/Defs.lean, Module.Basis.reindex.
[relation] existing constructed quotient basis and finite/free consequences
[source] Mathlib401d
[locator] Mathlib/RingTheory/Flat/Basic.lean, Module.Flat.of_free; Mathlib/RingTheory/RingHom/Flat.lean, RingHom.Flat and flat_algebraMap_iff.
[relation] existing module and ring-map flatness API
[status] proved
[scope] This result concerns the monic quadratic quotient itself, for arbitrary q. It does not use the Laurent presentation isomorphism proved independently in ProjectiveLineLGPresentationStatements.
-/
theorem quadraticFlat (q : k) : Module.Flat (Polynomial k) (QuadraticAlgebra k q) := by
  let := quadraticFree k q
  infer_instance

/-- The actual quadratic structure morphism is finite.

[source] Stacks00FD
[locator] Lemma 10.29.9, first paragraph of proof: quotient by a polynomial with unit leading coefficient has the displayed power basis.
[relation] specialization of the explicitly recalled monic-quotient basis fact, not of the lemma's image theorem
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot.powerBasis', Polynomial.Monic.finite_adjoinRoot and free_adjoinRoot; Mathlib/LinearAlgebra/Basis/Defs.lean, Module.Basis.reindex.
[relation] existing constructed quotient basis and finite/free consequences
[source] Stacks01WH
[locator] Definition 29.45.1(2), tag 01WH; Section 29.45, Lemma 29.45.3, tag 01WG.
[relation] finite scheme morphism and affine-local criterion
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Morphisms/Finite.lean, IsFinite and IsFinite.SpecMap_iff; Mathlib/RingTheory/Finiteness/Defs.lean, RingHom.Finite and finite_algebraMap.
[relation] existing finite ring-map/scheme-map comparison
[status] proved
[scope] This result concerns the monic quadratic quotient itself, for arbitrary q. It does not use the Laurent presentation isomorphism proved independently in ProjectiveLineLGPresentationStatements.
-/
theorem quadraticStructureMap_finite (q : k) : IsFinite (quadraticStructureMap k q) := by
  apply (IsFinite.SpecMap_iff _).mpr
  change (algebraMap (Polynomial k) (QuadraticAlgebra k q)).Finite
  rw [RingHom.finite_algebraMap]
  exact quadraticFinite k q

/-- The actual quadratic structure morphism is flat.

[source] Stacks00FD
[locator] Lemma 10.29.9, first paragraph of proof: quotient by a polynomial with unit leading coefficient has the displayed power basis.
[relation] specialization of the explicitly recalled monic-quotient basis fact, not of the lemma's image theorem
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot.powerBasis', Polynomial.Monic.finite_adjoinRoot and free_adjoinRoot; Mathlib/LinearAlgebra/Basis/Defs.lean, Module.Basis.reindex.
[relation] existing constructed quotient basis and finite/free consequences
[source] Mathlib401d
[locator] Mathlib/RingTheory/Flat/Basic.lean, Module.Flat.of_free; Mathlib/RingTheory/RingHom/Flat.lean, RingHom.Flat and flat_algebraMap_iff.
[relation] existing module and ring-map flatness API
[source] Stacks02KB
[locator] Lemma 29.49.2, equivalence of finite locally free with finite, flat and locally of finite presentation.
[relation] finite-free affine algebra implies the cited geometric properties; finite alone is not substituted for finite locally free
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Morphisms/Flat.lean, AlgebraicGeometry.Flat and Flat.SpecMap_iff.
[relation] existing flat ring-map/scheme-map comparison
[status] proved
[scope] This result concerns the monic quadratic quotient itself, for arbitrary q. It does not use the Laurent presentation isomorphism proved independently in ProjectiveLineLGPresentationStatements.
-/
theorem quadraticStructureMap_flat (q : k) : Flat (quadraticStructureMap k q) := by
  apply Flat.SpecMap_iff.mpr
  change (algebraMap (Polynomial k) (QuadraticAlgebra k q)).Flat
  rw [RingHom.flat_algebraMap_iff]
  exact quadraticFlat k q

/-- The explicitly selected k[t]-algebra structure on the Laurent ring, with t acting by W.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Stacks00FD
[locator] Lemma 10.29.9, first paragraph of proof: quotient by a polynomial with unit leading coefficient has the displayed power basis.
[relation] specialization of the explicitly recalled monic-quotient basis fact, not of the lemma's image theorem
[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Defs.lean, RingHom.toAlgebra; Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean, Finsupp.linearCombination.
[relation] explicit Algebra and Algebra.toModule structures; actual finite linear-combination map
[status] definition
[scope] The local Algebra instance is exactly the potential ring map t maps to W. Whenever a Module structure is used directly, its Algebra.toModule is installed explicitly as well: LaurentPolynomial has an independent default Module instance with t maps to z, so changing only the Algebra instance would be insufficient. The rank-two target is a bijectivity assertion for the displayed linear map, not a bare finrank equation over a possibly zero ring.
-/
@[instance_reducible] def potentialAlgebra (q : k) : Algebra (Polynomial k) (LaurentCoordinateAlgebra k) :=
  (potentialHom k q).toRingHom.toAlgebra

/-- The actual k[t]-linear map (a,b) maps to a(W)+b(W)*z.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Stacks00FD
[locator] Lemma 10.29.9, first paragraph of proof: quotient by a polynomial with unit leading coefficient has the displayed power basis.
[relation] specialization of the explicitly recalled monic-quotient basis fact, not of the lemma's image theorem
[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Defs.lean, RingHom.toAlgebra; Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean, Finsupp.linearCombination.
[relation] explicit Algebra and Algebra.toModule structures; actual finite linear-combination map
[status] definition
[scope] The local Algebra instance is exactly the potential ring map t maps to W. Whenever a Module structure is used directly, its Algebra.toModule is installed explicitly as well: LaurentPolynomial has an independent default Module instance with t maps to z, so changing only the Algebra instance would be insufficient. The rank-two target is a bijectivity assertion for the displayed linear map, not a bare finrank equation over a possibly zero ring.
-/
def rankTwoCoordinates (q : k) :
    letI := potentialAlgebra k q
    letI : Module (Polynomial k) (LaurentCoordinateAlgebra k) :=
      (potentialAlgebra k q).toModule
    (Fin 2 →₀ Polynomial k) →ₗ[Polynomial k] LaurentCoordinateAlgebra k := by
  letI := potentialAlgebra k q
  letI : Module (Polynomial k) (LaurentCoordinateAlgebra k) :=
    (potentialAlgebra k q).toModule
  exact Finsupp.linearCombination (Polynomial k) ![1, coordinate k]

/-- The prescribed quotient-to-Laurent map is bijective when q is a unit.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot, mk, root, eval₂_root, liftAlgHom, liftAlgHom_root and liftAlgHom_of.
[relation] existing principal-ideal quotient and its universal map
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[status] statement
[scope] Target proposition stated without proof in this module; its independent proof is in ProjectiveLineLGPresentationStatements and indexed in discharged_targets. The parameter q is explicitly a unit. No arbitrary isomorphism witness or truth certificate is an input; no characteristic or field assumption is needed.
-/
def quadraticPresentationStatement (q : kˣ) : Prop :=
  Function.Bijective (quadraticToLaurent k (q : k))

/-- The two prescribed ring maps are mutual inverses when q is a unit.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot, mk, root, eval₂_root, liftAlgHom, liftAlgHom_root and liftAlgHom_of.
[relation] existing principal-ideal quotient and its universal map
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[status] statement
[scope] Target proposition stated without proof in this module; its independent proof is in ProjectiveLineLGPresentationStatements and indexed in discharged_targets. The parameter q is explicitly a unit. No arbitrary isomorphism witness or truth certificate is an input; no characteristic or field assumption is needed.
-/
def presentationInverseStatement (q : kˣ) : Prop :=
  Function.LeftInverse (laurentToQuadratic k q) (quadraticToLaurent k (q : k)) ∧
  Function.RightInverse (laurentToQuadratic k q) (quadraticToLaurent k (q : k))

/-- The actual two-coordinate linear map is bijective for q a unit.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Stacks00FD
[locator] Lemma 10.29.9, first paragraph of proof: quotient by a polynomial with unit leading coefficient has the displayed power basis.
[relation] specialization of the explicitly recalled monic-quotient basis fact, not of the lemma's image theorem
[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Defs.lean, RingHom.toAlgebra; Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean, Finsupp.linearCombination.
[relation] explicit Algebra and Algebra.toModule structures; actual finite linear-combination map
[status] statement
[scope] The local Algebra instance is exactly the potential ring map t maps to W. Whenever a Module structure is used directly, its Algebra.toModule is installed explicitly as well: LaurentPolynomial has an independent default Module instance with t maps to z, so changing only the Algebra instance would be insufficient. The rank-two target is a bijectivity assertion for the displayed linear map, not a bare finrank equation over a possibly zero ring.
-/
def potentialRankTwoStatement (q : kˣ) : Prop :=
  Function.Bijective (rankTwoCoordinates k (q : k))

/-- The Laurent coordinate algebra is finite over k[t] via the potential map.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Stacks00FD
[locator] Lemma 10.29.9, first paragraph of proof: quotient by a polynomial with unit leading coefficient has the displayed power basis.
[relation] specialization of the explicitly recalled monic-quotient basis fact, not of the lemma's image theorem
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Morphisms/Finite.lean, IsFinite and IsFinite.SpecMap_iff; Mathlib/RingTheory/Finiteness/Defs.lean, RingHom.Finite and finite_algebraMap.
[relation] existing finite ring-map/scheme-map comparison
[status] statement
[scope] Target proposition stated without proof in this module; its independent proof is in ProjectiveLineLGPresentationStatements and indexed in discharged_targets. It concerns the actual whole-Laurent potential map with q a unit and uses the specified monic quotient presentation. No finite or flat conclusion is made for the analytic annulus restriction.
-/
def potentialFiniteModuleStatement (q : kˣ) : Prop :=
  (potentialHom k (q : k)).toRingHom.Finite

/-- The Laurent coordinate algebra is free over k[t] via the potential map.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Stacks00FD
[locator] Lemma 10.29.9, first paragraph of proof: quotient by a polynomial with unit leading coefficient has the displayed power basis.
[relation] specialization of the explicitly recalled monic-quotient basis fact, not of the lemma's image theorem
[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Defs.lean, RingHom.toAlgebra; Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean, Finsupp.linearCombination.
[relation] explicit Algebra and Algebra.toModule structures; actual finite linear-combination map
[status] statement
[scope] The local Algebra instance is exactly the potential ring map t maps to W. Whenever a Module structure is used directly, its Algebra.toModule is installed explicitly as well: LaurentPolynomial has an independent default Module instance with t maps to z, so changing only the Algebra instance would be insufficient. The rank-two target is a bijectivity assertion for the displayed linear map, not a bare finrank equation over a possibly zero ring.
-/
def potentialFreeModuleStatement (q : kˣ) : Prop :=
  letI := potentialAlgebra k (q : k)
  letI : Module (Polynomial k) (LaurentCoordinateAlgebra k) :=
    (potentialAlgebra k (q : k)).toModule
  Module.Free (Polynomial k) (LaurentCoordinateAlgebra k)

/-- The potential ring homomorphism is flat.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Stacks00FD
[locator] Lemma 10.29.9, first paragraph of proof: quotient by a polynomial with unit leading coefficient has the displayed power basis.
[relation] specialization of the explicitly recalled monic-quotient basis fact, not of the lemma's image theorem
[source] Mathlib401d
[locator] Mathlib/RingTheory/Flat/Basic.lean, Module.Flat.of_free; Mathlib/RingTheory/RingHom/Flat.lean, RingHom.Flat and flat_algebraMap_iff.
[relation] existing module and ring-map flatness API
[status] statement
[scope] Target proposition stated without proof in this module; its independent proof is in ProjectiveLineLGPresentationStatements and indexed in discharged_targets. It concerns the actual whole-Laurent potential map with q a unit and uses the specified monic quotient presentation. No finite or flat conclusion is made for the analytic annulus restriction.
-/
def potentialFlatModuleStatement (q : kˣ) : Prop :=
  (potentialHom k (q : k)).toRingHom.Flat

/-- The actual whole-torus algebraic potential morphism is finite.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Stacks00FD
[locator] Lemma 10.29.9, first paragraph of proof: quotient by a polynomial with unit leading coefficient has the displayed power basis.
[relation] specialization of the explicitly recalled monic-quotient basis fact, not of the lemma's image theorem
[source] Stacks01WH
[locator] Definition 29.45.1(2), tag 01WH; Section 29.45, Lemma 29.45.3, tag 01WG.
[relation] finite scheme morphism and affine-local criterion
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Morphisms/Finite.lean, IsFinite and IsFinite.SpecMap_iff; Mathlib/RingTheory/Finiteness/Defs.lean, RingHom.Finite and finite_algebraMap.
[relation] existing finite ring-map/scheme-map comparison
[status] statement
[scope] Target proposition stated without proof in this module; its independent proof is in ProjectiveLineLGPresentationStatements and indexed in discharged_targets. It concerns the actual whole-Laurent potential map with q a unit and uses the specified monic quotient presentation. No finite or flat conclusion is made for the analytic annulus restriction.
-/
def potentialFiniteMorphismStatement (q : kˣ) : Prop :=
  IsFinite (potentialMorphism k (q : k))

/-- The actual whole-torus algebraic potential morphism is flat.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Stacks00FD
[locator] Lemma 10.29.9, first paragraph of proof: quotient by a polynomial with unit leading coefficient has the displayed power basis.
[relation] specialization of the explicitly recalled monic-quotient basis fact, not of the lemma's image theorem
[source] Stacks02KB
[locator] Lemma 29.49.2, equivalence of finite locally free with finite, flat and locally of finite presentation.
[relation] finite-free affine algebra implies the cited geometric properties; finite alone is not substituted for finite locally free
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Morphisms/Flat.lean, AlgebraicGeometry.Flat and Flat.SpecMap_iff.
[relation] existing flat ring-map/scheme-map comparison
[status] statement
[scope] Target proposition stated without proof in this module; its independent proof is in ProjectiveLineLGPresentationStatements and indexed in discharged_targets. It concerns the actual whole-Laurent potential map with q a unit and uses the specified monic quotient presentation. No finite or flat conclusion is made for the analytic annulus restriction.
-/
def potentialFlatMorphismStatement (q : kˣ) : Prop :=
  Flat (potentialMorphism k (q : k))

/-- The actual evaluation ring map from Laurent polynomials at a unit-valued point.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[status] definition
[scope] Evaluation at an actual unit is a ring homomorphism. The complex comparison is an equality of explicit functions, not an unconstructed equivalence between scheme points and analytic spaces. The annulus assertion only restricts this same function.
-/
def pointEvaluation (z : kˣ) : LaurentCoordinateAlgebra k →+* k :=
  LaurentPolynomial.eval₂ (RingHom.id k) z

/-- Evaluating the Laurent polynomial gives the explicit unit-valued formula.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[status] proved
[scope] Evaluation at an actual unit is a ring homomorphism. The complex comparison is an equality of explicit functions, not an unconstructed equivalence between scheme points and analytic spaces. The annulus assertion only restricts this same function.
-/
theorem pointEvaluation_potential (q : k) (z : kˣ) :
    pointEvaluation k z (potential k q) = (z : k) + q * (↑(z⁻¹) : k) := by
  simp [pointEvaluation, potential, coordinate, inverseCoordinate,
    LaurentPolynomial.eval₂_T]

/-- The algebraic Laurent expression evaluates to the earlier whole-complex-torus superpotential.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[status] proved
[scope] Evaluation at an actual unit is a ring homomorphism. The complex comparison is an equality of explicit functions, not an unconstructed equivalence between scheme points and analytic spaces. The annulus assertion only restricts this same function.
-/
theorem complexPotentialComparison (L : ℝ) (z : ℂˣ) :
    pointEvaluation ℂ z (potential ℂ
      (ProjectiveLineFibrationStatements.mirrorParameter L : ℂ)) =
      ProjectiveLineFibrationStatements.algebraicSuperpotential L z := by
  rw [pointEvaluation_potential]
  simp only [ProjectiveLineFibrationStatements.algebraicSuperpotential,
    div_eq_mul_inv, Units.val_inv_eq_inv_val]

/-- The same algebraic Laurent expression evaluates to the earlier annulus-restricted superpotential.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; Section 4.2, restricted-domain discussion, p.17.
[relation] rank-one Laurent formula; arbitrary coefficient-ring implementation explicitly generalized
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial, C, T, T_add, eval₂, eval₂_T and eval₂_C.
[relation] existing Laurent ring and evaluation API
[status] proved
[scope] Evaluation at an actual unit is a ring homomorphism. The complex comparison is an equality of explicit functions, not an unconstructed equivalence between scheme points and analytic spaces. The annulus assertion only restricts this same function.
-/
theorem annulusPotentialComparison (L : ℝ)
    (z : ProjectiveLineFibrationStatements.MirrorAnnulus L) :
    pointEvaluation ℂ z.val (potential ℂ
      (ProjectiveLineFibrationStatements.mirrorParameter L : ℂ)) =
      ProjectiveLineFibrationStatements.annulusSuperpotential L z :=
  complexPotentialComparison L z.val

end Toric.ProjectiveLineLGAlgebraStatements
