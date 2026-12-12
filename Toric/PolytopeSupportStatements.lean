module
public import Toric.RayCoefficientDefs
public import Toric.FanoMirrorStatements

/-!
# Divisor coefficient polyhedra and local support data

Primary reference: [CLS2011], Cox--Little--Schenck, Toric Varieties,
Graduate Studies in Mathematics 124, AMS, 2011.
Locators below use the printed 2011 pagination, independently checked against
the original text. A local equation vector has pairing -a_rho; the corresponding
geometric local equation would be chi^(-m_sigma), not chi^(m_sigma).

This module constructs coefficient vectors, real inequality sets, lattice
exponent sets and local integral linear data. No global divisor or line bundle
is replaced by these combinatorial objects: the comparison with actual Cartier
divisors and their sheaves is a separate geometric task. Every Statement name
defines a proposition, without supplying a proof.
-/

@[expose] public noncomputable section

namespace Toric.PolytopeSupportStatements

open ConeFaceStatements FanoMirrorStatements

variable {n : ℕ}

/-- The coefficient polyhedron, with the sign convention of the source.

[source] CLS2011
[locator] Section 4.3, equation (4.3.2), pp. 189-190.
[relation] restatement
[status] definition; actual constructed object, map, predicate or structure.
[scope] an actual finite intersection of closed half-spaces.
-/
def coefficientPolyhedron {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) : Set (RealSpace n) :=
  {m | ∀ i, -(a i : ℝ) ≤ realPairing m (realize (R.vector i))}

/-- Integer exponents satisfying the divisor inequalities.

[source] CLS2011
[locator] Section 4.3, equations (4.3.1)-(4.3.2), Proposition 4.3.3, pp. 189-190.
[relation] auxiliary
[status] definition; actual constructed object, map, predicate or structure.
[scope] exponent index set only; no global-section isomorphism.
-/
def sectionExponents {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) : Set (Lattice n) :=
  {m | ∀ i, -a i ≤ pairing m (R.vector i)}

/-- All integral local linear parts compatible with the rays of a cone.

[source] CLS2011
[locator] Theorem 4.2.8(c), p. 181.
[relation] restatement of the combinatorial equation system.
[status] definition; actual constructed object, map, predicate or structure.
[scope] restatement of the combinatorial equation system.
-/
def localEquationSet {fan : FiniteRationalFan n} (R : RayEnumeration fan)
    (a : DivisorCoefficients R) (C : Cone n) : Set (Lattice n) :=
  {m | ∀ i, realize (R.vector i) ∈ C → pairing m (R.vector i) = -a i}

/-- Existence of integral local parts on every actual cone.

[source] CLS2011
[locator] Theorem 4.2.8(c), p. 181.
[relation] auxiliary predicate for the combinatorial clause, not a definition of Cartier divisors on a scheme.
[status] definition; actual constructed object, map, predicate or structure.
[scope] auxiliary predicate for the combinatorial clause, not a definition of Cartier divisors on a scheme.
-/
def HasIntegralLocalEquations (fan : FiniteRationalFan n) (R : RayEnumeration fan)
    (a : DivisorCoefficients R) : Prop :=
  ∀ C ∈ fan.cones, (localEquationSet R a C).Nonempty

/-- Chosen local integral parts, with their actual ray equations.

[source] CLS2011
[locator] Theorem 4.2.8(c) and the Cartier-data discussion, p. 181.
[relation] auxiliary data representation; overlap agreement is a target below, rather than an assumed field.
[status] definition; actual constructed object, map, predicate or structure.
[scope] auxiliary data representation; overlap agreement is a target below, rather than an assumed field.
-/
structure LocalCartierData (fan : FiniteRationalFan n) (R : RayEnumeration fan)
    (a : DivisorCoefficients R) where
  linearPart : {C : Cone n // C ∈ fan.cones} → Lattice n
  localEquation : ∀ C, linearPart C ∈ localEquationSet R a C.val

/-- The union of the cones, as an actual subset of the ambient real vector space.

[source] CLS2011
[locator] Definition 4.2.11 and the preceding support discussion, pp. 183-184.
[relation] restatement of |Sigma|.
[status] definition; actual constructed object, map, predicate or structure.
[scope] restatement of |Sigma|.
-/
def fanSupport (fan : FiniteRationalFan n) : Set (RealSpace n) :=
  {x | ∃ C : Cone n, C ∈ fan.cones ∧ x ∈ C}

/-- An explicitly chosen cone containing a point in the fan support.

[source] CLS2011
[locator] Theorem 4.2.12(a), p. 184.
[relation] auxiliary choice used to define an actual total function; the independence of this choice is not built in and is stated below.
[status] definition; actual constructed object, map, predicate or structure.
[scope] auxiliary choice used to define an actual total function; the independence of this choice is not built in and is stated below.
-/
def chosenContainingCone (fan : FiniteRationalFan n) (x : fanSupport fan) :
    {C : Cone n // C ∈ fan.cones} :=
  ⟨Classical.choose x.property, (Classical.choose_spec x.property).1⟩

/-- Evaluation using the specified cone choice and actual integral local part.

[source] CLS2011
[locator] Theorem 4.2.12(a), p. 184.
[relation] auxiliary construction of the candidate piecewise linear function; restriction and choice-independence remain explicit targets.
[status] definition; actual constructed object, map, predicate or structure.
[scope] auxiliary construction of the candidate piecewise linear function; restriction and choice-independence remain explicit targets.
-/
def chosenSupportFunction {fan : FiniteRationalFan n} {R : RayEnumeration fan}
    {a : DivisorCoefficients R} (data : LocalCartierData fan R a) :
    fanSupport fan → ℝ :=
  fun x => realPairing (realize (data.linearPart (chosenContainingCone fan x))) x.val

/-- Closedness and convexity of the prescribed inequality set.

[source] CLS2011
[locator] Section 4.3, equation (4.3.2) and the half-space discussion, pp. 189-190.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] a finite intersection of closed convex linear half-spaces.
-/
def coefficientPolyhedronClosedConvexStatement {fan : FiniteRationalFan n}
    (R : RayEnumeration fan) (a : DivisorCoefficients R) : Prop :=
  IsClosed (coefficientPolyhedron R a) ∧ Convex ℝ (coefficientPolyhedron R a)

/-- A complete fan gives a compact coefficient polyhedron, possibly empty.

[source] CLS2011
[locator] Proposition 4.3.8(b), p. 193.
[relation] restatement of the bounded-polyhedron clause in finite-dimensional real topology; no nonemptiness is asserted.
[status] statement; target proposition defined, no proof supplied.
[scope] restatement of the bounded-polyhedron clause in finite-dimensional real topology; no nonemptiness is asserted.
-/
def completePolyhedronCompactStatement (fan : FiniteRationalFan n)
    (R : RayEnumeration fan) (a : DivisorCoefficients R) : Prop :=
  IsComplete fan → IsCompact (coefficientPolyhedron R a)

/-- The integer and real inequalities describe the same lattice points.

[source] CLS2011
[locator] Equations (4.3.1)-(4.3.2) and Proposition 4.3.3, pp. 189-190.
[relation] derived coordinate bridge, not the global-section theorem.
[status] statement; target proposition defined, no proof supplied.
[scope] derived coordinate bridge, not the global-section theorem.
-/
def sectionExponentRealizationStatement {fan : FiniteRationalFan n}
    (R : RayEnumeration fan) (a : DivisorCoefficients R) (m : Lattice n) : Prop :=
  m ∈ sectionExponents R a ↔ realize m ∈ coefficientPolyhedron R a

/-- Increasing all divisor coefficients enlarges the inequality set.

[source] CLS2011
[locator] Section 4.3, equation (4.3.2), pp. 189-190.
[relation] derived by comparing each right-hand side -a_rho.
[status] statement; target proposition defined, no proof supplied.
[scope] derived by comparing each right-hand side -a_rho.
-/
def coefficientMonotonicityStatement {fan : FiniteRationalFan n}
    (R : RayEnumeration fan) (a b : DivisorCoefficients R) : Prop :=
  (∀ i, a i ≤ b i) → coefficientPolyhedron R a ⊆ coefficientPolyhedron R b

/-- Adding a principal coefficient vector translates the polyhedron by -m.

[source] CLS2011
[locator] Proposition 4.1.2; Section 4.3, equation (4.3.2).
[relation] derived directly by substituting a_rho+<m,v_rho>; the negative translation is fixed by the source's divisor sign convention.
[status] statement; target proposition defined, no proof supplied.
[scope] derived directly by substituting a_rho+<m,v_rho>; the negative translation is fixed by the source's divisor sign convention.
-/
def principalPolyhedronTranslationStatement {fan : FiniteRationalFan n}
    (R : RayEnumeration fan) (a : DivisorCoefficients R) (m : Lattice n) : Prop :=
  coefficientPolyhedron R (a + principalCoefficients R m) =
    (fun x => x - realize m) '' coefficientPolyhedron R a

/-- The same translation preserves the actual integer exponent sets.

[source] CLS2011
[locator] Proposition 4.1.2; equations (4.3.1)-(4.3.2), pp. 189-190.
[relation] derived integral form of principalPolyhedronTranslationStatement.
[status] statement; target proposition defined, no proof supplied.
[scope] derived integral form of principalPolyhedronTranslationStatement.
-/
def principalExponentTranslationStatement {fan : FiniteRationalFan n}
    (R : RayEnumeration fan) (a : DivisorCoefficients R) (m : Lattice n) : Prop :=
  sectionExponents R (a + principalCoefficients R m) =
    (fun x => x - m) '' sectionExponents R a

/-- Addition of points gives inclusion, without claiming general Minkowski equality.

[source] CLS2011
[locator] Section 4.3, equation (4.3.2).
[relation] derived by adding the two systems of inequalities; no positivity assumptions that would justify an equality are supplied here.
[status] statement; target proposition defined, no proof supplied.
[scope] derived by adding the two systems of inequalities; no positivity assumptions that would justify an equality are supplied here.
-/
def coefficientMinkowskiInclusionStatement {fan : FiniteRationalFan n}
    (R : RayEnumeration fan) (a b : DivisorCoefficients R) : Prop :=
  ∀ x ∈ coefficientPolyhedron R a, ∀ y ∈ coefficientPolyhedron R b,
    x + y ∈ coefficientPolyhedron R (a + b)

/-- Positive integer scaling of coefficients gives the actual real homothety.

[source] CLS2011
[locator] Section 4.3, equation (4.3.2).
[relation] derived by dividing inequalities by a strictly positive integer. The scalar zero is deliberately excluded.
[status] statement; target proposition defined, no proof supplied.
[scope] derived by dividing inequalities by a strictly positive integer. The scalar zero is deliberately excluded.
-/
def coefficientPositiveScalingStatement {fan : FiniteRationalFan n}
    (R : RayEnumeration fan) (a : DivisorCoefficients R) (d : ℕ) : Prop :=
  0 < d →
    coefficientPolyhedron R (fun i => (d : ℤ) * a i) =
      (fun x => (d : ℝ) • x) '' coefficientPolyhedron R a

/-- Local solutions differ exactly by an integral form vanishing on the cone.

[source] CLS2011
[locator] Theorem 4.2.8(1), p. 181.
[relation] restatement of uniqueness modulo sigma-perp intersect M as an explicit solution-set equivalence on the same original cone.
[status] statement; target proposition defined, no proof supplied.
[scope] restatement of uniqueness modulo sigma-perp intersect M as an explicit solution-set equivalence on the same original cone.
-/
def localEquationCosetStatement {fan : FiniteRationalFan n}
    (R : RayEnumeration fan) (a : DivisorCoefficients R)
    (C : Cone n) (m₀ m : Lattice n) : Prop :=
  C ∈ fan.cones → m₀ ∈ localEquationSet R a C →
    (m ∈ localEquationSet R a C ↔
      ∀ x ∈ C, realPairing (realize (m - m₀)) x = 0)

/-- Local integral parts on a cone restrict to each of its faces.

[source] CLS2011
[locator] Theorem 4.2.8(2), p. 181.
[relation] derived existence restriction; it does not claim uniqueness in M.
[status] statement; target proposition defined, no proof supplied.
[scope] derived existence restriction; it does not claim uniqueness in M.
-/
def localEquationFaceRestrictionStatement {fan : FiniteRationalFan n}
    (R : RayEnumeration fan) (a : DivisorCoefficients R)
    (C F : Cone n) : Prop :=
  C ∈ fan.cones → F.IsFaceOf C →
    localEquationSet R a C ⊆ localEquationSet R a F

/-- Smooth cones admit integral solutions for every integral ray coefficient tuple.

[source] CLS2011
[locator] Definition 1.2.16(a), p. 30; Theorem 4.2.8(c), p. 181
[relation] derived_combinatorial_criterion
[status] statement; target proposition defined, no proof supplied.
[scope] assign the coefficients on the basis subset and extend to the dual integral basis.
-/
def smoothIntegralLocalEquationsStatement (fan : FiniteRationalFan n)
    (R : RayEnumeration fan) (a : DivisorCoefficients R) : Prop :=
  IsSmooth fan → HasIntegralLocalEquations fan R a

/-- Choosing all local solutions packages the same existence predicate.

[source] CLS2011
[locator] Theorem 4.2.8(c), p. 181.
[relation] auxiliary choice equivalence for the explicit local-data structure.
[status] statement; target proposition defined, no proof supplied.
[scope] auxiliary choice equivalence for the explicit local-data structure.
-/
def localCartierDataExistsStatement (fan : FiniteRationalFan n)
    (R : RayEnumeration fan) (a : DivisorCoefficients R) : Prop :=
  HasIntegralLocalEquations fan R a ↔ Nonempty (LocalCartierData fan R a)

/-- The prescribed local forms agree on the actual overlap of any two cones.

[source] CLS2011
[locator] Theorem 4.2.8(2), p. 181; proof of Theorem 4.2.12(a), p. 184.
[relation] derived by restricting both linear parts to their common face.
[status] statement; target proposition defined, no proof supplied.
[scope] derived by restricting both linear parts to their common face.
-/
def localCartierOverlapStatement {fan : FiniteRationalFan n}
    {R : RayEnumeration fan} {a : DivisorCoefficients R}
    (data : LocalCartierData fan R a) : Prop :=
  ∀ C D : {C : Cone n // C ∈ fan.cones}, ∀ x ∈ (C.val ⊓ D.val : Cone n),
    realPairing (realize (data.linearPart C)) x =
      realPairing (realize (data.linearPart D)) x

/-- The chosen total function restricts to each specified linear local part.

[source] CLS2011
[locator] Theorem 4.2.12(a), p. 184.
[relation] restatement of the well-definedness and piecewise-linearity clause for the explicit chosen function; no divisor/support-function group isomorphism.
[status] statement; target proposition defined, no proof supplied.
[scope] restatement of the well-definedness and piecewise-linearity clause for the explicit chosen function; no divisor/support-function group isomorphism.
-/
def supportFunctionRestrictionStatement {fan : FiniteRationalFan n}
    {R : RayEnumeration fan} {a : DivisorCoefficients R}
    (data : LocalCartierData fan R a) : Prop :=
  ∀ C : {C : Cone n // C ∈ fan.cones}, ∀ x : fanSupport fan, x.val ∈ C.val →
    chosenSupportFunction data x = realPairing (realize (data.linearPart C)) x.val

/-- The prescribed support function is continuous on the fan support.

[source] CLS2011
[locator] Definition 4.2.11 and Theorem 4.2.12(a), pp. 183-184.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] finitely many closed rational cones and the overlap identity give continuity by the finite closed-cover gluing lemma.
-/
def supportFunctionContinuousStatement {fan : FiniteRationalFan n}
    {R : RayEnumeration fan} {a : DivisorCoefficients R}
    (data : LocalCartierData fan R a) : Prop :=
  Continuous (chosenSupportFunction data)

/-- Principal coefficient data give the globally linear support function -<m,->.

[source] CLS2011
[locator] Proposition 4.1.2; Theorem 4.2.12 and equation (4.2.10), p. 184.
[relation] derived using local part -m; the sign differs from the map in (4.2.10) because principalCoefficients records div(chi^m).
[status] statement; target proposition defined, no proof supplied.
[scope] derived using local part -m; the sign differs from the map in (4.2.10) because principalCoefficients records div(chi^m).
-/
def principalSupportFunctionStatement {fan : FiniteRationalFan n}
    (R : RayEnumeration fan) (m : Lattice n)
    (data : LocalCartierData fan R (principalCoefficients R m)) : Prop :=
  ∀ x : fanSupport fan, chosenSupportFunction data x =
    -realPairing (realize m) x.val

end Toric.PolytopeSupportStatements
