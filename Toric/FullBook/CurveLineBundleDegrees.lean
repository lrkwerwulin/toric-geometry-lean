module

public import Toric.FullBook.CurveDivisorDegrees
public import Toric.CartierSheafStatements
public import Toric.CartierTensorStatements

/-! # Intrinsic line-bundle degree and the three assertions of CLS 6.3.4 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory AlgebraicGeometry
open Toric.CartierDivisorStatements

namespace Toric.FullBook.CurveLineBundleDegrees

variable (C : ProperCurves.Data)
local instance : IsIntegral C.scheme := C.integral
local instance : IsLocallyNoetherian C.scheme := ProperCurves.locallyNoetherian C

/-- [source] Stacks varieties; CLS2011 [locator] definition-degree-invertible-sheaf; Proposition 6.3.4.
[relation] the intrinsic degree formula uses the ACTUAL sheaf cohomology and actual structure module: chi(L)-chi(O_C).
[status] construction [scope] interpreted for invertible sheaves on the proper curve; coherent finiteness and high-degree vanishing are separate explicit targets in ProperCurves. -/
def degree (L : C.scheme.Modules) : ℤ :=
  ProperCurves.euler01 C L - ProperCurves.euler01 C (SheafOfModules.unit C.scheme.ringCatSheaf)

/-- [source] Stacks varieties [locator] definition-degree-invertible-sheaf, constant rank n version.
[relation] the actual Euler number of F minus n times the actual structure-sheaf Euler number.
[status] construction [scope] used for locally free sheaves of the specified constant rank, not a supplied numerical degree assignment. -/
def rankDegree (r : ℕ) (F : C.scheme.Modules) : ℤ :=
  ProperCurves.euler01 C F - (r : ℤ) * ProperCurves.euler01 C (SheafOfModules.unit C.scheme.ringCatSheaf)

/-- [source] Stacks varieties [locator] the rank-one case of definition-degree-invertible-sheaf.
[relation] the constant-rank degree specializes exactly to the original line-degree formula.
[status] proved [scope] equality of the actual cohomological expressions. -/
theorem rankDegree_one (F : C.scheme.Modules) : rankDegree C 1 F = degree C F := by
  simp [rankDegree, degree]

/-- [source] CLS2011; Stacks varieties [locator] the structure line bundle in 6.3.4; definition-degree-invertible-sheaf.
[relation] the actual structure module has degree zero.
[status] proved [scope] no geometric degree certificate is used. -/
@[simp] theorem degree_unit : degree C (SheafOfModules.unit C.scheme.ringCatSheaf) = 0 := by
  simp [degree]

/-- [source] CLS2011 [locator] Proposition 6.3.4(a).
[relation] tensoring the ORIGINAL line sheaves produces a line sheaf and adds their intrinsic cohomological degrees.
[status] statement; unproved [scope] the tensor sheaf is the actual tensor construction, not a formal addition of line-bundle symbols. -/
def tensorStatement : Prop := ∀ L M : C.scheme.Modules,
  SheafFoundations.Invertible C.scheme L → SheafFoundations.Invertible C.scheme M →
    SheafFoundations.Invertible C.scheme (CartierTensorStatements.tensorSheaf C.scheme L M) ∧
    degree C (CartierTensorStatements.tensorSheaf C.scheme L M) = degree C L + degree C M

/-- [source] CLS2011 [locator] Proposition 6.3.4(b).
[relation] an actual isomorphism of the ORIGINAL line sheaves preserves the intrinsic degree.
[status] statement; unproved [scope] the degree values are the actual derived-cohomology formulas. -/
def isomorphismStatement : Prop := ∀ L M : C.scheme.Modules,
  SheafFoundations.Invertible C.scheme L → SheafFoundations.Invertible C.scheme M →
    Nonempty (L ≅ M) → degree C L = degree C M

/-- [source] CLS2011 [locator] Proposition 6.3.4(c), with finite coefficients of the original Cartier divisor.
[relation] O_C(D) is an actual line sheaf whose intrinsic degree equals the sum of the ORIGINAL Cartier order coefficients; the same value holds for every isomorphic line sheaf.
[status] statement; unproved [scope] finite support and invertibility are conclusions; no unrelated divisor presentation or numerical map is supplied as an input. -/
def divisorComparisonStatement : Prop := ∀ D : CartierDivisor C.scheme,
  ∃ A : CurveDivisorDegrees.Divisor C.scheme,
    CurveDivisorDegrees.RepresentsCartier C D A ∧
    SheafFoundations.Invertible C.scheme (CartierSheafStatements.cartierSheaf C.scheme D) ∧
    degree C (CartierSheafStatements.cartierSheaf C.scheme D) = CurveDivisorDegrees.degree C.scheme A ∧
    ∀ L : C.scheme.Modules, SheafFoundations.Invertible C.scheme L →
      Nonempty (L ≅ CartierSheafStatements.cartierSheaf C.scheme D) →
        degree C L = CurveDivisorDegrees.degree C.scheme A

/-- [source] CLS2011 [locator] Proposition 6.3.4(a)-(c).
[relation] the intrinsic degree of the original line sheaves satisfies all three printed properties on the original smooth complete curve.
[status] statement; unproved [scope] the degree is already constructed from actual cohomology, rather than existentially assumed to have the desired properties. -/
def fullStatement : Prop := ProperCurves.IsSmooth C →
  tensorStatement C ∧ isomorphismStatement C ∧ divisorComparisonStatement C

/-- [source] CLS2011 [locator] surjectivity immediately following Theorem 6.3.3.
[relation] every integer occurs as the intrinsic degree of an actual invertible sheaf on the smooth proper curve.
[status] statement; unproved [scope] this is the line-sheaf surjectivity clause; the actual descended Picard-group homomorphism remains a separate task. -/
def surjectivityStatement : Prop := ProperCurves.IsSmooth C → ∀ d : ℤ,
  ∃ L : C.scheme.Modules, SheafFoundations.Invertible C.scheme L ∧ degree C L = d

end Toric.FullBook.CurveLineBundleDegrees
