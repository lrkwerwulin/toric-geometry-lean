module

public import Toric.FullBook.ProperCurves
public import Toric.CartierWeilStatements

/-! # Finite curve divisors, coefficient sums and principal degree zero -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory AlgebraicGeometry TopologicalSpace
open Toric.CartierDivisorStatements Toric.PrincipalDivisorStatements

namespace Toric.FullBook.CurveDivisorDegrees

variable (X : Scheme)

/-- [source] CLS2011 [locator] the points p_i in the finite divisor of Definition 6.3.2.
[relation] the actual codimension-one points of the original scheme.
[status] construction [scope] these are exactly the closed points on a proper integral curve, by the separately stated comparison in ProperCurves. -/
abbrev Point := {x : X // Order.coheight x = 1}

/-- [source] CLS2011 [locator] Definition 6.3.2, finite formal sums of curve points.
[relation] a genuinely finite-support integer coefficient function on the original codimension-one points.
[status] construction [scope] the generic point has no coefficient; no arbitrary cycle group or degree map is supplied. -/
abbrev Divisor := Point X →₀ ℤ

/-- [source] CLS2011 [locator] Definition 6.3.2.
[relation] the degree is literally the finite sum of the ORIGINAL integer coefficients.
[status] construction [scope] the unweighted complex-curve convention; no residue-field weights are silently inserted. -/
def degree (D : Divisor X) : ℤ := D.sum (fun _ a => a)

/-- [source] CLS2011 [locator] zero divisor in Definition 6.3.2.
[relation] the degree of the zero finite divisor is zero.
[status] proved [scope] actual coefficient sum. -/
@[simp] theorem degree_zero : degree X 0 = 0 := by simp [degree]

/-- [source] CLS2011 [locator] additivity immediately after Definition 6.3.2.
[relation] adding finite divisors adds their original coefficient sums.
[status] proved [scope] all integer coefficients, including negative ones. -/
theorem degree_add (D E : Divisor X) : degree X (D + E) = degree X D + degree X E := by
  classical
  simp [degree, Finsupp.sum_add_index]

/-- [source] CLS2011 [locator] point divisors in Definition 6.3.2.
[relation] the degree of a times one original point is exactly a.
[status] proved [scope] includes zero and negative coefficients. -/
@[simp] theorem degree_single (p : Point X) (a : ℤ) : degree X (Finsupp.single p a) = a := by
  classical
  simp [degree]

/-- [source] CLS2011 [locator] additive degree map after Definition 6.3.2.
[relation] the actual coefficient sum bundled as an additive group homomorphism.
[status] construction [scope] descents to divisor or Picard classes require the separately stated principal-degree theorem. -/
def degreeHom : Divisor X →+ ℤ where
  toFun := degree X
  map_zero' := degree_zero X
  map_add' := degree_add X

variable (C : ProperCurves.Data)
local instance : IsIntegral C.scheme := C.integral
local instance : IsLocallyNoetherian C.scheme := ProperCurves.locallyNoetherian C

/-- [source] CLS2011; Stacks02AR [locator] the divisor of a rational function in Theorem 6.3.3; actual orderFunction.
[relation] every finite coefficient is the actual order of the ORIGINAL nonzero rational function at that original point.
[status] definition [scope] no independent order or multiplicity assignment is an input. -/
def RepresentsPrincipal (f : C.scheme.functionFieldˣ) (D : Divisor C.scheme) : Prop :=
  ∀ p : Point C.scheme, D p = orderFunction f p.val

/-- [source] CLS2011; Stacks02AR [locator] the Cartier divisor compared with degree in 6.3.4(c).
[relation] finite coefficients agree with the actual local-unit-quotient Cartier order coefficients.
[status] definition [scope] keeps the original Cartier divisor and original codimension-one points. -/
def RepresentsCartier (D : CartierDivisor C.scheme) (A : Divisor C.scheme) : Prop :=
  ∀ p : Point C.scheme, A p = CartierWeilStatements.cartierCoefficient C.scheme D p.val

/-- [source] CLS2011 [locator] actual principal divisor in Theorem 6.3.3.
[relation] its exact original orders determine at most one finite divisor.
[status] proved [scope] uniqueness concerns all original coefficients. -/
theorem principal_unique (f : C.scheme.functionFieldˣ) {D E : Divisor C.scheme}
    (hD : RepresentsPrincipal C f D) (hE : RepresentsPrincipal C f E) : D = E := by
  ext p
  exact (hD p).trans (hE p).symm

/-- [source] CLS2011 [locator] finite divisors on complete curves in Definition 6.3.2 and 6.3.4(c).
[relation] every actual Cartier divisor on the original proper curve has a finite coefficient presentation.
[status] statement; unproved [scope] finite support is a conclusion, not an extra hypothesis on the divisor. -/
def cartierFiniteSupportStatement : Prop := ∀ D : CartierDivisor C.scheme,
  ∃ A : Divisor C.scheme, RepresentsCartier C D A

/-- [source] CLS2011 [locator] all Weil divisors are Cartier on the smooth curve, immediately after Theorem 6.3.3.
[relation] every finite original point divisor has an actual Cartier representative with exactly those local order coefficients.
[status] statement; unproved [scope] smoothness is explicit; no arbitrary sheaf presentation is supplied. -/
def weilCartierStatement : Prop := ProperCurves.IsSmooth C →
  ∀ A : Divisor C.scheme, ∃ D : CartierDivisor C.scheme, RepresentsCartier C D A

/-- [source] CLS2011 [locator] Theorem 6.3.3.
[relation] the actual principal divisor has finite support and its actual coefficient sum is zero.
[status] statement; unproved [scope] only the original smooth proper integral curve and nonzero rational function are inputs; finite support is in the conclusion. -/
def principalDegreeZeroStatement : Prop := ProperCurves.IsSmooth C →
  ∀ f : C.scheme.functionFieldˣ, ∃ D : Divisor C.scheme,
    RepresentsPrincipal C f D ∧ degree C.scheme D = 0

end Toric.FullBook.CurveDivisorDegrees
