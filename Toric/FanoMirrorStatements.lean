module
public import Toric.FanCombinatorics
public import Toric.ConeFaceStatements
public import Toric.Torus
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Set.Card

/-!
# Combinatorial anticanonical data and Laurent mirror statement targets

Sources by topic: Cox--Little--Schenck, Chapters 6, 8 and 9 (support functions,
ample divisors and anticanonical geometry). For the geometric interpretation,
see Cho--Oh, "Floer cohomology and disc instantons of Lagrangian torus fibers
in Fano toric manifolds" (arXiv:math/0308225), and Auroux, "Mirror symmetry and
T-duality in the complement of an anticanonical divisor" (arXiv:0706.3207).
The algebraic identity targets below are elementary consequences of the
specified definitions; no disk-counting theorem is asserted by this module.

The fan is an actual finite collection of the existing real cones, with the
usual rationality, strong-convexity, face and intersection conditions. A ray
enumeration records all actual one-dimensional cones and their primitive
lattice generators. It is explicit hypothesis data; its existence is a target.

Coordinates identify the paired lattices with `Lattice n`. Rays lie in the
original cocharacter lattice N. The polytope lies in M_R. On the mirror torus,
N becomes the character lattice, so its ray vectors index Laurent monomials.

The module constructs combinatorial objects, group-algebra elements and torus
functions. It does not construct the global toric variety of a fan, identify
its canonical divisor, prove ampleness or the Fano property, count discs, or
construct either SYZ fibration. Origin-interiority alone is not called Fano.
The normal-fan and strict-support criteria are stated with their exact objects.

Every name ending in `Statement` defines a proposition, not a proof.
-/

@[expose] public noncomputable section

namespace Toric.FanoMirrorStatements

open ConeFaceStatements

variable {n : ℕ}

/-- The actual anticanonical inequality set `P = {m | <m,v_rho> >= -1}`.

[source] CLS2011
[locator] Equation (4.3.2), pp. 189–190; Theorem 8.2.3, p. 366
[relation] specialcase
[status] definition; actual constructed object, map, predicate or structure.
[scope] All ray coefficients are 1. Constructs the inequality set; geometric identification with -K is not supplied.
-/
def anticanonicalPolytope (fan : FiniteRationalFan n) (R : RayEnumeration fan) :
    Set (RealSpace n) :=
  {m | ∀ i, -1 ≤ realPairing m (realize (R.vector i))}

/-- Minimizing normal cone at a specified point: vectors nonnegative on
all differences `m-p`. The construction is defined even before `p ∈ P`.

[source] CLS2011
[locator] Section 2.3, normal-cone construction; Theorem 2.3.2 and Remark 2.3.3, p. 77
[relation] auxiliary
[status] definition; actual constructed object, map, predicate or structure.
[scope] Uses the dual of cone(P-p), with the inward/minimizing sign. Defined for arbitrary sets and points, broader than the lattice-polytope source.
-/
def minimizingNormalCone (P : Set (RealSpace n)) (p : RealSpace n) : Cone n :=
  dualCone (PointedCone.hull ℝ ((fun m => m - p) '' P))

/-- Equality with the full normal fan, including normal cones to all faces.
Using all points includes the zero cone from interior points.

[source] CLS2011
[locator] Theorem 2.3.2 and Remark 2.3.3, p. 77
[relation] auxiliary
[status] definition; actual constructed object, map, predicate or structure.
[scope] Uses all points p in P rather than an explicit face index. For polytopes, choosing relative-interior points of all faces gives the source normal cones.
-/
def NormalFanMatches (fan : FiniteRationalFan n) (P : Set (RealSpace n)) : Prop :=
  ∀ C : Cone n, C ∈ fan.cones ↔
    ∃ p ∈ P, C = minimizingNormalCone P p

/-- Integral anticanonical support data with strict inequalities off each
maximal cone. This is a concrete combinatorial condition, not a Fano certificate.

[source] CLS2011
[locator] Theorem 4.2.8(c,d), p. 181; Lemma 6.1.13(f), p. 271; Theorem 8.2.3, p. 366
[relation] specialcase
[status] definition; actual constructed object, map, predicate or structure.
[scope] Specializes divisor coefficients to 1 and records integral local parts plus strict off-cone ray inequalities; no ampleness certificate.
-/
def StrictAnticanonicalSupport
    (fan : FiniteRationalFan n) (R : RayEnumeration fan) : Prop :=
  ∀ C : Cone n, IsMaximalCone fan C → ∃ m : Lattice n,
    (∀ i, realize (R.vector i) ∈ C → pairing m (R.vector i) = -1) ∧
    (∀ i, realize (R.vector i) ∉ C → -1 < pairing m (R.vector i))

/-- A finite lattice convex-hull presentation, expressed with the original
realization map.

[source] CLS2011
[locator] Exercise 2.2.2(a,b), p. 73
[relation] definition_generalization
[status] definition; actual constructed object, map, predicate or structure.
[scope] Uses existence of a finite lattice convex-hull presentation. No full-dimension condition is imposed, and the empty finite set is allowed.
-/
def IsLatticePolytope (P : Set (RealSpace n)) : Prop :=
  ∃ A : Finset (Lattice n), P = convexHull ℝ (realize '' (A : Set (Lattice n)))

/-- The Laurent polynomial with the given actual exponent family.

[source] Auroux2007
[locator] Auroux Proposition 4.3, equation (4.2), p. 15; Cho–Oh Section 12, equation (12.6), p. 29
[relation] auxiliary
[source] ChoOh2006
[locator] Auroux Proposition 4.3, equation (4.2), p. 15; Cho–Oh Section 12, equation (12.6), p. 29
[relation] auxiliary
[status] definition; actual constructed object, map, predicate or structure.
[scope] Algebraic finite Laurent sum over any commutative ring with arbitrary coefficients; the sources identify geometric coefficients only under their toric hypotheses.
-/
def laurentPotential {r : ℕ} {k : Type*} [CommRing k]
    (v : Fin r → Lattice n) (c : Fin r → k) :
    AddMonoidAlgebra k (Lattice n) :=
  ∑ i, c i • chi (v i)

/-- Uses the actual primitive ray enumeration as Laurent exponents. No coefficient-area, disk-count or mirror theorem is asserted.

[source] Auroux2007
[locator] Auroux Proposition 4.3, equation (4.2), p. 15; Cho–Oh Section 12, equation (12.6), p. 29
[relation] auxiliary
[source] ChoOh2006
[locator] Auroux Proposition 4.3, equation (4.2), p. 15; Cho–Oh Section 12, equation (12.6), p. 29
[relation] auxiliary
[status] definition; actual constructed object, map, predicate or structure.
[scope] Uses the actual primitive ray enumeration as Laurent exponents. No coefficient-area, disk-count or mirror theorem is asserted.
-/
def fanPotential {k : Type*} [CommRing k]
    (fan : FiniteRationalFan n) (R : RayEnumeration fan) (c : Fin R.count → k) :
    AddMonoidAlgebra k (Lattice n) :=
  laurentPotential R.vector c

/-- The algebraic logarithmic coordinate operator: `chi^m` is weighted by
the integer exponent `m_j`. It is defined on every finite Laurent sum.

[source] Auroux2007
[locator] Auroux equation (4.2), p. 15; Cho–Oh equation (12.6), pp. 29–30, and Proposition 13.2, p. 31
[relation] auxiliary
[source] ChoOh2006
[locator] Auroux equation (4.2), p. 15; Cho–Oh equation (12.6), pp. 29–30, and Proposition 13.2, p. 31
[relation] auxiliary
[status] definition; actual constructed object, map, predicate or structure.
[scope] Defines the coefficient operator D_j(chi^m)=m_j chi^m over any commutative ring. Analytic or symplectic derivatives are not used.
-/
def logarithmicDerivative {k : Type*} [CommRing k] (j : Fin n)
    (f : AddMonoidAlgebra k (Lattice n)) : AddMonoidAlgebra k (Lattice n) :=
  ∑ m ∈ f.coeff.support, ((m j : k) * f.coeff m) • chi m

/-- Vanishing of all actual logarithmic coordinate equations on the torus.

[source] ChoOh2006
[locator] Section 12 after equation (12.6), pp. 29–30; Proposition 13.2, p. 31
[relation] auxiliary
[status] definition; actual constructed object, map, predicate or structure.
[scope] Vanishing of the explicitly defined logarithmic coordinate operators on actual units-valued torus points; no Floer-cohomology identification.
-/
def IsLogCritical {k : Type*} [CommRing k]
    (f : AddMonoidAlgebra k (Lattice n)) (t : Torus k n) : Prop :=
  ∀ j : Fin n, evaluateLaurent t (logarithmicDerivative j f) = 0

/-- Standard exponent vectors for the projective-plane Laurent model.

[source] ChoOh2006
[locator] Cho–Oh Example 2.4, p. 4, n=2; Auroux Proposition 5.5, equation (5.1), p. 22
[relation] specialcase
[source] Auroux2007
[locator] Cho–Oh Example 2.4, p. 4, n=2; Auroux Proposition 5.5, equation (5.1), p. 22
[relation] specialcase
[status] definition; actual constructed object, map, predicate or structure.
[scope] The fixed exponents (1,0),(0,1),(-1,-1), not a construction of the global P^2 scheme or fan.
-/
def p2Exponents : Fin 3 → Lattice 2 :=
  ![![1, 0], ![0, 1], ![-1, -1]]

/-- Replaces the geometric nonzero real coefficient exp(-Lambda) by a formal arbitrary ring parameter q.

[source] Auroux2007
[locator] Proposition 5.5, equation (5.1), p. 22
[relation] auxiliary
[status] definition; actual constructed object, map, predicate or structure.
[scope] Replaces the geometric nonzero real coefficient exp(-Lambda) by a formal arbitrary ring parameter q.
-/
def p2Coefficients {k : Type*} [CommRing k] (q : k) : Fin 3 → k := ![1, 1, q]

/-- Actual group-algebra element with formal q; no chamber isotopy or disk-count theorem.

[source] Auroux2007
[locator] Proposition 5.5, equation (5.1), p. 22
[relation] auxiliary
[status] definition; actual constructed object, map, predicate or structure.
[scope] Actual group-algebra element with formal q; no chamber isotopy or disk-count theorem.
-/
def p2Potential {k : Type*} [CommRing k] (q : k) :
    AddMonoidAlgebra k (Lattice 2) :=
  laurentPotential p2Exponents (p2Coefficients q)

/-- Existence of a complete primitive ray enumeration for the given fan.

[source] CLS2011
[locator] Definition 3.1.2, p. 106; Section 1.2, paragraph after equation (1.2.2) and before Lemma 1.2.15, p. 29; Lemma 1.2.15
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Finiteness of the fan and existence/uniqueness of the primitive generator on each rational ray yield a finite nonredundant enumeration.
-/
def rayEnumerationExistsStatement (fan : FiniteRationalFan n) : Prop :=
  Nonempty (RayEnumeration fan)

/-- Completeness makes the anticanonical inequality set bounded, while
the strict inequalities at zero give an interior point. These facts alone
do not assert the Fano property.

[source] CLS2011
[locator] Equation (4.3.2), pp. 189–190; Proposition 4.3.8(b), p. 193
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Compactness is the complete-fan boundedness clause with coefficients 1; interiority of zero follows separately from finitely many strict inequalities 0>-1. This is not a Fano criterion.
-/
def anticanonicalCompactInteriorStatement
    (fan : FiniteRationalFan n) (R : RayEnumeration fan) : Prop :=
  IsComplete fan →
    IsCompact (anticanonicalPolytope fan R) ∧
      (0 : RealSpace n) ∈ interior (anticanonicalPolytope fan R)

/-- Under strict integral support data, the specified inequality set has
a finite presentation by actual lattice points.

[source] CLS2011
[locator] Theorem 6.1.7, pp. 266–268, especially the p. 268 discussion of integral Cartier-data vertices; Lemma 6.1.13(f), p. 271
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Specialize coefficients to 1. Strict support supplies integral local points and the convex-hull description; smoothness/completeness are retained. No global divisor is constructed.
-/
def anticanonicalLatticePolytopeStatement
    (fan : FiniteRationalFan n) (R : RayEnumeration fan) : Prop :=
  IsComplete fan → IsSmooth fan → StrictAnticanonicalSupport fan R →
    IsLatticePolytope (anticanonicalPolytope fan R)

/-- The exact combinatorial normal-fan criterion for the anticanonical
polytope of a smooth complete fan. Identifying this with ampleness of `-K`
on a global toric variety requires additional geometric constructions.

[source] CLS2011
[locator] Theorem 2.3.2 and Remark 2.3.3, p. 77; Lemma 6.1.13(b,f) and Theorem 6.1.14, p. 271
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] The explicit minimizing-normal-cone equality is the combinatorial counterpart of strict support. Smooth complete hypotheses ensure integral local points. The source ampleness equivalence is not itself formalized.
-/
def anticanonicalNormalFanCriterionStatement
    (fan : FiniteRationalFan n) (R : RayEnumeration fan) : Prop :=
  IsComplete fan → IsSmooth fan →
    (NormalFanMatches fan (anticanonicalPolytope fan R) ↔
      StrictAnticanonicalSupport fan R)

/-- Nonzero coefficients and distinct exponents prevent monomial cancellation.

[source] Auroux2007
[locator] Proposition 4.3, equation (4.2), p. 15; internal definition laurentPotential
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Elementary finite-support coefficient calculation: distinct exponents and nonzero coefficients preclude cancellation. The cited paper supplies the Laurent form, not this general-ring theorem.
-/
def potentialSupportStatement {r : ℕ} {k : Type*} [CommRing k]
    (v : Fin r → Lattice n) (c : Fin r → k) : Prop :=
  Function.Injective v → (∀ i, c i ≠ 0) →
    (laurentPotential v c).coeff.support = Finset.univ.image v

/-- Coefficient calculation at one exponent. Not presented as a theorem numbered in the paper.

[source] ChoOh2006
[locator] Equation (12.6), pp. 29–30; internal definition logarithmicDerivative
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Coefficient calculation at one exponent. Not presented as a theorem numbered in the paper.
-/
def logarithmicDerivativeCharacterStatement {k : Type*} [CommRing k]
    (j : Fin n) (m : Lattice n) : Prop :=
  logarithmicDerivative j (chi (k := k) m) = (m j : k) • chi m

/-- The actual logarithmic operator obeys the product rule.

[source] ChoOh2006
[locator] Equation (12.6), pp. 29–30; internal definition logarithmicDerivative
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Distribute convolution and use (m+m')_j=m_j+m'_j. Independent algebraic target, not the paper's Floer result.
-/
def logarithmicDerivativeLeibnizStatement {k : Type*} [CommRing k]
    (j : Fin n) (f g : AddMonoidAlgebra k (Lattice n)) : Prop :=
  logarithmicDerivative j (f * g) =
    logarithmicDerivative j f * g + f * logarithmicDerivative j g

/-- Finite linearity and the monomial exponent rule, valid over any commutative ring.

[source] Auroux2007
[locator] Auroux equation (4.2), p. 15; Cho–Oh equation (12.6), pp. 29–30; internal laurentPotential and logarithmicDerivative
[relation] derived
[source] ChoOh2006
[locator] Auroux equation (4.2), p. 15; Cho–Oh equation (12.6), pp. 29–30; internal laurentPotential and logarithmicDerivative
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Finite linearity and the monomial exponent rule, valid over any commutative ring.
-/
def logarithmicDerivativePotentialStatement {r : ℕ} {k : Type*} [CommRing k]
    (j : Fin n) (v : Fin r → Lattice n) (c : Fin r → k) : Prop :=
  logarithmicDerivative j (laurentPotential v c) =
    ∑ i, ((v i j : k) * c i) • chi (v i)

/-- The existing algebra homomorphism preserves finite sums, scalars and monomials. No disk count is involved.

[source] Auroux2007
[locator] Equation (4.2), p. 15; internal evaluateLaurent and laurentPotential
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] The existing algebra homomorphism preserves finite sums, scalars and monomials. No disk count is involved.
-/
def potentialEvaluationStatement {r : ℕ} {k : Type*} [CommRing k]
    (v : Fin r → Lattice n) (c : Fin r → k) (t : Torus k n) : Prop :=
  evaluateLaurent t (laurentPotential v c) =
    ∑ i, c i * (character (v i) t : k)

/-- The explicit identity `W(x,y) = x + y + q/(xy)` on the actual torus.

[source] Auroux2007
[locator] Proposition 5.5, equation (5.1), p. 22
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Evaluate the three actual monomials on units-valued points; replace exp(-Lambda) by arbitrary field element q. This is only the algebraic formula.
-/
def p2PotentialEvaluationStatement {k : Type*} [Field k]
    (q : k) (t : Torus k 2) : Prop :=
  evaluateLaurent t (p2Potential q) =
    (t 0 : k) + (t 1 : k) + q / ((t 0 : k) * (t 1 : k))

/-- On the torus the logarithmic critical equations are exactly
`x = y` and `x^3 = q`. Units supply the required nonvanishing coordinates.

[source] Auroux2007
[locator] Proposition 5.5, equation (5.1), p. 22; internal logarithmicDerivative and IsLogCritical
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Compute D_1W=x-q/(xy), D_2W=y-q/(xy); units permit clearing denominators, giving x=y and x^3=q over every field.
-/
def p2CriticalEquationsStatement {k : Type*} [Field k]
    (q : k) (t : Torus k 2) : Prop :=
  IsLogCritical (p2Potential q) t ↔
    (t 0 : k) = (t 1 : k) ∧ (t 0 : k) ^ 3 = q

/-- Over the complex numbers with `q != 0`, there are exactly three critical
torus points. Finiteness is included explicitly; no positive-characteristic
or nondegeneracy claim is hidden in the cardinality.

[source] Auroux2007
[locator] Proposition 5.5, equation (5.1), p. 22; internal p2CriticalEquationsStatement
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Apply the fundamental theorem of algebra to z^3-q. For complex q!=0 its roots are distinct and nonzero; each yields exactly one torus point. This count is an auxiliary consequence, not a quoted paper theorem.
-/
def p2CriticalPointCountStatement (q : ℂ) : Prop :=
  q ≠ 0 →
    Set.Finite {t : Torus ℂ 2 | IsLogCritical (p2Potential q) t} ∧
      Set.ncard {t : Torus ℂ 2 | IsLogCritical (p2Potential q) t} = 3

end Toric.FanoMirrorStatements
