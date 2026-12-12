module

public import Toric.CLS.Chapter02.ProjectivePropertyExamples

/-!
# The finite quotient preview in CLS Example 2.4.5

The preview is made concrete by the map
`[z₀:...:zₙ] ↦ [z₀^(n+1):...:zₙ^(n+1):z₀...zₙ]`.
The projective group is the subgroup of the normalized diagonal torus whose
coordinates are (n+1)-st roots of unity and whose product is one.  The larger
homogeneous diagonal group is used only in the separate invariant-polynomial
target; this distinction matters because its central scalars act trivially on
projective space but not on the homogeneous coordinate ring.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace Toric.CLS.Chapter02.SimplexQuotient

open Polytopes NormalFans ProjectiveToric PolytopeVarieties ProjectivePropertyExamples
open Toric.ConeFaceStatements

/-- [source] CLS2011 [locator] Example 2.4.5, p.88, finite group quotient preview.
[relation] the actual subgroup of the normalized diagonal torus with root-of-unity coordinates and determinant one.
[status] construction [scope] the subgroup laws are proved directly; no quotient theorem is assumed. -/
def simplexQuotientGroup (n : ℕ) : Subgroup (Torus ℂ n) where
  carrier := {z | (∀ i, z i ^ (n + 1) = 1) ∧ ∏ i, z i = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    constructor
    · intro i
      simp [mul_pow, ha.1 i, hb.1 i]
    · simpa only [Pi.mul_apply, Finset.prod_mul_distrib, ha.2, hb.2, one_mul]
  inv_mem' := by
    intro a ha
    constructor
    · intro i
      simp [inv_pow, ha.1 i]
    · simpa only [Pi.inv_apply, Finset.prod_inv_distrib, ha.2, inv_one]

/-- [source] CLS2011 [locator] Example 2.4.5, p.88, the action on P^n.
[relation] actual diagonal action [z₀:z₁:...:zₙ]↦[z₀:g₁z₁:...:gₙzₙ].
[status] definition [scope] the leading homogeneous coordinate has multiplier one, so the central projective redundancy has been removed. -/
def simplexQuotientAction (n : ℕ) (g : simplexQuotientGroup n)
    (p : ProjectivePoint (n + 1)) : ProjectivePoint (n + 1) :=
  diagonalProjectiveAction (Fin.cases 1 g.val) p

/-- [source] CLS2011 [locator] Example 2.4.5, p.88, the indicated finite abelian group.
[relation] finiteness and actual multiplicative group isomorphism with (Z/(n+1)Z)^(n-1).
[status] statement; unproved [scope] n=r+1 avoids ambiguous truncated dimensions; roots of unity are actual complex units. -/
def simplexQuotientGroupStatement (r : ℕ) : Prop :=
  Finite (simplexQuotientGroup (r + 1)) ∧
    Nonempty (simplexQuotientGroup (r + 1) ≃* Multiplicative (Fin r → ZMod (r + 2)))

/-- [source] CLS2011 [locator] Example 2.4.5, p.88, quotient action preview.
[relation] group laws and faithfulness of the specified actual projective action.
[status] statement; unproved [scope] faithfulness quantifies over all projective points, not only a dense torus. -/
def simplexQuotientActionStatement (n : ℕ) : Prop :=
  (∀ p, simplexQuotientAction n 1 p = p) ∧
    (∀ g h p, simplexQuotientAction n (g * h) p = simplexQuotientAction n g (simplexQuotientAction n h p)) ∧
    (∀ g : simplexQuotientGroup n, (∀ p, simplexQuotientAction n g p = p) → g = 1)

/-- [source] CLS2011 [locator] Example 2.4.5, p.88, the dual simplex and its quotient model.
[relation] explicit finite configuration e₀,e₁,...,eₙ,0 in the exact coordinate order of the quotient map.
[status] definition [scope] the first n+1 coordinates are the polar vertices, and the final coordinate is its interior lattice point. -/
def polarSimplexConfiguration (n : ℕ) : Fin ((n + 1) + 1) → Lattice n :=
  Fin.addCases (simplexNormalGenerator n) (fun _ : Fin 1 => 0)

/-- [source] CLS2011 [locator] Example 2.4.5, p.88, the actual polar lattice points.
[relation] exact enumeration of all polar lattice points and very ampleness of that polytope.
[status] statement; unproved [scope] positive rank excludes the duplicated zero coordinate of the rank-zero list. -/
def polarSimplexConfigurationStatement (n : ℕ) : Prop :=
  0 < n → IsLatticePointConfiguration (polar (anticanonicalSimplex n)) (polarSimplexConfiguration n) ∧
    VeryAmple (polar (anticanonicalSimplex n))

/-- [source] CLS2011 [locator] Example 2.4.5, p.88, explicit realization of the finite quotient preview.
[relation] homogeneous vector of all (n+1)-st powers followed by the product of all input coordinates.
[status] definition [scope] every component has the same positive total degree n+1. -/
def powerProductCoordinates (n : ℕ) (x : Fin (n + 1) → ℂ) : Fin ((n + 1) + 1) → ℂ :=
  Fin.addCases (fun i => x i ^ (n + 1)) (fun _ : Fin 1 => ∏ i, x i)

/-- [source] CLS2011 [locator] Example 2.4.5, p.88, well-definedness of the explicit quotient map.
[relation] direct nonzero-vector proof from a nonzero power coordinate.
[status] proved construction lemma [scope] this proof supplies no source claim about the quotient's image or fibers. -/
theorem powerProductCoordinates_ne_zero (n : ℕ) (x : Fin (n + 1) → ℂ) (hx : x ≠ 0) :
    powerProductCoordinates n x ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  intro h
  have hp := congrFun h (i.castAdd 1)
  exact pow_ne_zero (n + 1) hi (by simpa [powerProductCoordinates] using hp)

/-- [source] CLS2011 [locator] Example 2.4.5, p.88, concrete finite quotient morphism.
[relation] actual projectivization of the specified homogeneous power-product vector.
[status] construction [scope] the chosen representative is used only to define a function; independence and regularity remain explicit targets. -/
def powerProductMap (n : ℕ) (p : ProjectivePoint (n + 1)) : ProjectivePoint ((n + 1) + 1) :=
  projectiveMk (powerProductCoordinates n p.rep) (powerProductCoordinates_ne_zero n p.rep p.rep_ne_zero)

/-- [source] CLS2011 [locator] Example 2.4.5, p.88, formula for the concrete quotient map.
[relation] the actual map agrees with the same coordinate formula on every nonzero representative.
[status] statement; unproved [scope] no arbitrary choice of representative survives in this conclusion. -/
def powerProductRepresentativeStatement (n : ℕ) : Prop :=
  ∀ x : Fin (n + 1) → ℂ, ∀ hx : x ≠ 0,
    powerProductMap n (projectiveMk x hx) =
      projectiveMk (powerProductCoordinates n x) (powerProductCoordinates_ne_zero n x hx)

/-- [source] CLS2011 [locator] Example 2.4.5, p.88, the homogeneous coordinate substitution for the quotient.
[relation] the exact polynomial family x₀^(n+1),...,xₙ^(n+1),x₀...xₙ.
[status] definition [scope] indices agree with powerProductCoordinates and polarSimplexConfiguration. -/
def powerProductForms (n : ℕ) : Fin ((n + 1) + 1) → MvPolynomial (Fin (n + 1)) ℂ :=
  Fin.addCases (fun i => MvPolynomial.X i ^ (n + 1))
    (fun _ : Fin 1 => ∏ i : Fin (n + 1), MvPolynomial.X i)

/-- [source] CLS2011 [locator] Example 2.4.5, p.88, quotient homogeneous coordinate algebra.
[relation] actual algebra homomorphism obtained by substituting the power-product forms.
[status] construction [scope] its kernel and invariant image are asserted independently. -/
def powerProductPullback (n : ℕ) : MvPolynomial (Fin ((n + 1) + 1)) ℂ →ₐ[ℂ]
    MvPolynomial (Fin (n + 1)) ℂ :=
  MvPolynomial.aeval (powerProductForms n)

/-- [source] CLS2011 [locator] Example 2.4.5, p.88, relation of the explicit polar simplex configuration.
[relation] actual binomial product(y₀,...,yₙ)-t^(n+1).
[status] definition [scope] t is the final coordinate corresponding to the zero lattice point. -/
def polarSimplexRelation (n : ℕ) : MvPolynomial (Fin ((n + 1) + 1)) ℂ :=
  (∏ i : Fin (n + 1), MvPolynomial.X (i.castAdd 1)) -
    MvPolynomial.X (Fin.natAdd (n + 1) (0 : Fin 1)) ^ (n + 1)

/-- [source] CLS2011 [locator] Example 2.4.5, p.88, the polynomial form of the finite quotient preview.
[relation] exact homogeneous kernel and exact image of the specified substitution, identified with invariants under the full homogeneous diagonal group.
[status] statement; unproved [scope] the full group has n+1 root coordinates of product one; it is not incorrectly replaced by the normalized projective group on the affine cone. -/
def powerProductInvariantAlgebraStatement (n : ℕ) : Prop :=
  RingHom.ker (powerProductPullback n).toRingHom = Ideal.span {polarSimplexRelation n} ∧
    (Set.range (powerProductPullback n)) =
      {f | ∀ g : Torus ℂ (n + 1), (∀ i, g i ^ (n + 1) = 1) → (∏ i, g i) = 1 →
        ∀ x : Fin (n + 1) → ℂ,
          MvPolynomial.aeval (fun i => (g i : ℂ) * x i) f = MvPolynomial.aeval x f}

/-- [source] CLS2011 [locator] Example 2.4.5, p.88, actual image of the quotient map.
[relation] the image is exactly the polar simplex toric variety and exactly the displayed projective hypersurface.
[status] statement; unproved [scope] source rank is positive; the same polynomial substitution determines both descriptions. -/
def powerProductImageStatement (n : ℕ) : Prop :=
  0 < n → Set.range (powerProductMap n) = projectiveMonomialClosure (polarSimplexConfiguration n) ∧
    projectiveMonomialClosure (polarSimplexConfiguration n) = projectiveZeroLocus (Ideal.span {polarSimplexRelation n})

/-- [source] CLS2011 [locator] Example 2.4.5, p.88, X_(P°) as a finite group quotient of P^n.
[relation] actual surjective regular quotient map with exactly the orbits of the specified finite group as fibers.
[status] statement; unproved [scope] the invariant-algebra target is separate and supplies the algebraic quotient description; this declaration does not conflate orbit fibers with a categorical universal property. -/
def polarSimplexFiniteQuotientStatement (n : ℕ) : Prop :=
  0 < n →
    ∃ (q : ↑(Set.univ : Set (ProjectivePoint (n + 1))) →
        ↑(projectiveMonomialClosure (polarSimplexConfiguration n))),
      (∀ p, (q p).val = powerProductMap n p.val) ∧
      RegularProjectiveMap Set.univ (projectiveMonomialClosure (polarSimplexConfiguration n)) q ∧
      Function.Surjective q ∧
      ∀ p p', q p = q p' ↔ ∃ g : simplexQuotientGroup n, p'.val = simplexQuotientAction n g p.val

end Toric.CLS.Chapter02.SimplexQuotient
