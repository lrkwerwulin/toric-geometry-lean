module

public import Toric.FullBook.SingularHirzebruchFans

/-! # Cartier congruences and ALL actual rational intersections in CLS Exercise 6.4.7(b) -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements
open Toric.PolytopeSupportStatements Toric.ToricBoundaryStatements
open scoped BigOperators Classical

namespace Toric.FullBook.SingularHirzebruchIntersections

variable (r : ℕ)

/-- [source] CLS2011 [locator] the integer Cartier condition requested in Exercise6.4.7(b).
[relation] ORIGINAL coefficients satisfy r divides(a1-a2) AND r divides(a1+a4).
[status] definition [scope] an independent arithmetic predicate, not a definition of geometric Cartierness. Source domain is r>1. -/
def Congruence (a : Fin 4 → ℤ) : Prop := (r : ℤ) ∣ (a 0 - a 1) ∧ (r : ℤ) ∣ (a 0 + a 3)

/-- [source] CLS2011 [locator] local Cartier character calculation for Exercise6.4.7(b).
[relation] exact rational characters on ORIGINAL right cones12,23,34,41, with the original pairing=-coefficient sign.
[status] construction [scope] integral/native/geometric realization is separately targeted; these coordinates are derived calculations. -/
def rightPart (a : Fin 4 → ℤ) : Fin 4 → (Fin 2 → ℚ) :=
  ![![((a 0 - a 1 : ℤ) : ℚ) / r, -(a 1 : ℚ)], ![-(a 2 : ℚ), -(a 1 : ℚ)],
    ![-(a 2 : ℚ), (a 3 : ℚ)], ![((a 0 + a 3 : ℤ) : ℚ) / r, (a 3 : ℚ)]]

/-- [source] CLS2011 [locator] actual rational character/ray evaluation for Exercise6.4.7(b).
[relation] evaluate a rational character on the ORIGINAL integral lattice vector.
[status] construction [scope] this is arithmetic, not a free intersection functional. -/
def rationalPairing (m : Fin 2 → ℚ) (u : Lattice 2) : ℚ := ∑ k : Fin 2, m k * (u k : ℚ)

/-- [source] CLS2011 [locator] the original local ray equations for Exercise6.4.7(b).
[relation] ALL derived rational character parts satisfy the EXACT original two ray equations on their ORIGINAL adjacent cone.
[status] proved [scope] original r>1 ensures nonzero denominator; this does not prove geometric Cartierness or assembly. -/
theorem rightPart_equations (hr : 1 < r) (a : Fin 4 → ℤ) (i : Fin 4) :
    rationalPairing (rightPart r a i) (SingularHirzebruchFans.ray r i) = -(a i : ℚ) ∧
    rationalPairing (rightPart r a i) (SingularHirzebruchFans.ray r (SingularHirzebruchFans.next i)) =
      -(a (SingularHirzebruchFans.next i) : ℚ) := by
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  fin_cases i <;> constructor <;>
    norm_num [rationalPairing, rightPart, SingularHirzebruchFans.ray, SingularHirzebruchFans.next,
      Fin.sum_univ_two] <;> field_simp [hr0] <;> ring

/-- [source] CLS2011 [locator] ALL rational self-intersections in Exercise6.4.7(b).
[relation] original diagonal values (0,-1/r,0,1/r).
[status] construction [scope] actual cohomological intersection is defined independently below. -/
def diagonal : Fin 4 → ℚ := ![0, -(1 / (r : ℚ)), 0, 1 / (r : ℚ)]

/-- [source] CLS2011 [locator] ALL sixteen rational D_i dot D_j values requested in Exercise6.4.7(b).
[relation] original diagonal is (0,-1/r,0,1/r), adjacent12/41 are1/r, adjacent23/34 are1, opposite entries zero.
[status] construction [scope] this is the computed candidate matrix, not a definition of geometric degree. -/
def matrix (i j : Fin 4) : ℚ :=
  if i = j then diagonal r i
  else if j = SingularHirzebruchFans.previous i ∨ j = SingularHirzebruchFans.next i then
    if i = 0 ∨ j = 0 then 1 / (r : ℚ) else 1
  else 0

variable (A : SingularHirzebruchFans.Data r)

/-- [source] CLS2011 [locator] ORIGINAL native integral Cartier criterion in Exercise6.4.7(b).
[relation] EVERY original coefficient vector has native integral local Cartier data EXACTLY when BOTH original congruences hold; EVERY such datum has the exact derived local characters.
[status] statement; unproved [scope] native data existence is a conclusion and actual geometric Cartierness is separately targeted. -/
def localCartierStatement (W : SingularHirzebruchFans.Walls r A) : Prop :=
  ∀ a : Fin 4 → ℤ,
    (Nonempty (LocalCartierData A.fan A.rays (SingularHirzebruchFans.coefficients r A a)) ↔
      Congruence r a) ∧
    ∀ d : LocalCartierData A.fan A.rays (SingularHirzebruchFans.coefficients r A a),
      ∀ i : Fin 4, ∀ k : Fin 2, ((d.linearPart (W.wall i).right k : ℤ) : ℚ) = rightPart r a i k

variable (h : HasColimit (chartDiagram ℂ A.fan)) (G : ToricAmbientVarieties.Geometry A.fan h)
variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient A.fan h G))
variable (D : ToricRayClasses.Data A.fan h G A.rays)

/-- [source] CLS2011 [locator] the ORIGINAL complete invariant curves in Exercise6.4.7(b)(c).
[relation] exact original walls and properties of their canonical complete reduced orbit curves.
[status] structure definition [scope] no divisor lift, degree, matrix, numerical coordinate or extremality is a field. -/
structure Realization where
  walls : SingularHirzebruchFans.Walls r A
  curves : ∀ i : Fin 4, ToricWallCurves.Properties A.fan h (walls.wall i)

/-- [source] CLS2011 [locator] ORIGINAL D_j regarded as a curve in Exercise6.4.7(b).
[relation] the ACTUAL canonical reduced complete curve of the exact original ray wall.
[status] construction [scope] retains its original closed support, scheme inclusion and normalization. -/
def curve (T : Realization r A h) (j : Fin 4) : CompleteCurves.Curve (ToricAmbientVarieties.ambient A.fan h G) :=
  ToricWallCurves.curve A.fan h (T.walls.wall j) G (T.curves j)

/-- [source] CLS2011 [locator] original coefficient Weil divisors in Exercise6.4.7(b).
[relation] the ACTUAL original finite Weil divisor with EVERY original coefficient fixed.
[status] construction [scope] geometric Cartierness and Q-Cartier lifts are not supplied by this coefficient notation. -/
def weilDivisor (a : Fin 4 → ℤ) : AlgebraicCycle.weilDivisors (gluedFanScheme ℂ A.fan h) ℤ :=
  coefficientWeilDivisor ℂ A.fan h A.rays D.codimension (SingularHirzebruchFans.coefficients r A a)

/-- [source] CLS2011 [locator] which ORIGINAL Weil divisors are Cartier in Exercise6.4.7(b).
[relation] the ACTUAL original coefficient Weil divisor is geometrically locally principal EXACTLY when the two ORIGINAL congruences hold.
[status] statement; unproved [scope] independent actual Cartier predicate, not redefined by local arithmetic. -/
def cartierCriterionStatement : Prop :=
  letI : IsIntegral (gluedFanScheme ℂ A.fan h) := G.integralNormal.1
  letI : IsLocallyNoetherian (gluedFanScheme ℂ A.fan h) :=
    CompleteCurves.locallyNoetherian (ToricAmbientVarieties.ambient A.fan h G)
  ∀ a : Fin 4 → ℤ, WeilDivisors.IsCartier (gluedFanScheme ℂ A.fan h) (weilDivisor r A h G D a) ↔
    Congruence r a

/-- [source] CLS2011 [locator] divisor/curve identification used for D_i dot D_j in Exercise6.4.7(b).
[relation] each ACTUAL original ray prime divisor support is EXACTLY its original canonical complete wall-curve support.
[status] statement; unproved [scope] geometric closed-set equality, not only an equality of formal labels. -/
def supportStatement (T : Realization r A h) : Prop := ∀ j : Fin 4,
  rayClosedSet ℂ A.fan h A.rays (SingularHirzebruchFans.rayIndex r A j) =
    ((curve r A h G T j).support : Set (ToricAmbientVarieties.ambient A.fan h G).scheme)

/-- [source] CLS2011 [locator] D_i dot D_j in Exercise6.4.7(b).
[relation] the ORIGINAL actual rational cohomological normalization-pullback intersection, using the original positive exact Cartier lift and original complete wall curve.
[status] construction [scope] candidate matrix entries are NOT used in defining this value. -/
def number (T : Realization r A h) (i j : Fin 4) : ℚ :=
  ToricWallIntersections.number A.fan h G A.rays K D (T.walls.wall j) (T.curves j)
    (SingularHirzebruchFans.rayIndex r A i)

/-- [source] CLS2011 [locator] ALL sixteen ORIGINAL intersections in Exercise6.4.7(b).
[relation] EVERY actual original chosen-lift ray/curve intersection equals the exact derived original rational matrix entry.
[status] statement; unproved [scope] includes every self, adjacent and opposite pair on the actual original surface. -/
def matrixStatement (T : Realization r A h) : Prop := ∀ i j : Fin 4, number r A h G K D T i j = matrix r i j

/-- [source] CLS2011 [locator] intrinsic rational D_i dot D_j in Exercise6.4.7(b), with the positive-multiple definition of6.3.1.
[relation] EVERY positive exact original Cartier lift of EVERY original prime ray divisor gives the SAME explicit original matrix on EVERY original curve.
[status] statement; unproved [scope] lift existence is supplied by D; no desired degree or preferred multiple makes the equality true by definition. -/
def allLiftsStatement (T : Realization r A h) : Prop :=
  (∀ i : Fin 4, Nonempty (RationalCurveIntersections.CartierMultiple
    (ToricAmbientVarieties.ambient A.fan h G) (weilDivisor r A h G D (Pi.single i 1)))) ∧
  ∀ i j : Fin 4,
  ∀ M : RationalCurveIntersections.CartierMultiple (ToricAmbientVarieties.ambient A.fan h G)
    (weilDivisor r A h G D (Pi.single i 1)),
      RationalCurveIntersections.number (ToricAmbientVarieties.ambient A.fan h G)
        (curve r A h G T j) (K.normalization (curve r A h G T j))
        (weilDivisor r A h G D (Pi.single i 1)) M = matrix r i j

/-- [source] CLS2011 [locator] complete actual coefficient/support/intersection answer to Exercise6.4.7(b).
[relation] native Cartier existence/character formulas, independent geometric Cartier criterion, actual divisor/curve supports and ALL chosen/any-lift original matrix values hold together.
[status] statement; unproved [scope] every original integer coefficient vector and every exact positive lift are covered. Main geometric claims remain targets. -/
def conclusions (T : Realization r A h) : Prop := localCartierStatement r A T.walls ∧
  cartierCriterionStatement r A h G D ∧ supportStatement r A h G T ∧
  matrixStatement r A h G K D T ∧ allLiftsStatement r A h G K D T

/-- [source] CLS2011 [locator] Exercise6.4.7(b) from the ORIGINAL modified four rays.
[relation] every original r>1 supplies the original fan/geometry/normalization context, all original prime divisor lifts and complete curve realizations satisfying the full actual Cartier/intersection answer.
[status] statement; unproved [scope] original r is the ONLY input; no actual curve, Cartier lift, congruence certificate or assigned matrix is supplied. -/
def originalInputStatement : Prop := 1 < r → ∃ A : SingularHirzebruchFans.Data r,
  SingularHirzebruchFans.fanProperties r A ∧ ∃ h : HasColimit (chartDiagram ℂ A.fan),
    ∃ G : ToricAmbientVarieties.Geometry A.fan h,
      ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient A.fan h G),
        ∃ D : ToricRayClasses.Data A.fan h G A.rays,
          ∃ T : Realization r A h, conclusions r A h G K D T

end Toric.FullBook.SingularHirzebruchIntersections
