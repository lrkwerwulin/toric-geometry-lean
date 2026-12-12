module

public import Toric.FullBook.CompleteCurves
public import Toric.FullBook.CurvePicardDegree
public import Toric.FullBook.LineBundlePicard

/-! # The literal normalization-pullback definition of D dot C -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry
open Toric.CartierDivisorStatements Toric.CartierSheafStatements

namespace Toric.FullBook.CurveIntersections

variable (X : CompleteCurves.Ambient) (C : CompleteCurves.Curve X)
variable (N : CompleteCurves.Normalization X C)
local instance : IsIntegral X.scheme := X.integral

/-- [source] CLS2011 [locator] the normalization arrow in the paragraph preceding Definition 6.3.6.
[relation] the actual native normalization projection followed by the ORIGINAL closed curve inclusion into X.
[status] construction [scope] the book's pullback notation includes this inclusion; no arbitrary map from a smooth curve is substituted. -/
def toAmbient : (CompleteCurves.normalizedCurve X C N).scheme ⟶ X.scheme :=
  CurveNormalizations.projection (IntegralCurves.ofProper (CompleteCurves.properCurve X C))
    N.admissible ≫ CompleteCurves.inclusion X C

/-- [source] CLS2011 [locator] the complex structure on the normalized curve in Definition 6.3.6.
[relation] the composite normalization/inclusion respects the ORIGINAL complex structure maps.
[status] proved [scope] exact morphism equality; the normalized curve's base is fixed by the construction. -/
theorem toAmbient_over : toAmbient X C N ≫ X.base =
    (CompleteCurves.normalizedCurve X C N).base := by
  exact Category.assoc _ _ _

/-- [source] CLS2011; Stacks modules [locator] the line-bundle pullback preceding Definition 6.3.6; lemma-pullback-invertible.
[relation] the ACTUAL module-sheaf pullback along the fixed normalization and original inclusion.
[status] construction [scope] F may be any actual module sheaf; invertibility of the divisor inputs is stated separately. -/
def pullbackSheaf (F : X.scheme.Modules) : (CompleteCurves.normalizedCurve X C N).scheme.Modules :=
  (Scheme.Modules.pullback (toAmbient X C N)).obj F

/-- [source] CLS2011; Stacks varieties [locator] Definition 6.3.6; definition-degree-invertible-sheaf.
[relation] intrinsic cohomological degree of the ORIGINAL pulled line sheaf on the actual normalized proper curve.
[status] construction [scope] intended for invertible F; no numerical degree map or divisor representative is an input. -/
def lineDegree (F : X.scheme.Modules) : ℤ :=
  CurveLineBundleDegrees.degree (CompleteCurves.normalizedCurve X C N) (pullbackSheaf X C N F)

/-- [source] CLS2011 [locator] Definition 6.3.6.
[relation] D dot C is literally degree of the actual pullback of the ORIGINAL O_X(D) to the native normalization of C.
[status] construction [scope] integer value uses actual derived C-module H0-H1; the fixed native normalization properties are explicit. -/
def number (D : CartierDivisor X.scheme) : ℤ :=
  lineDegree X C N (cartierSheaf X.scheme D)

/-- [source] CLS2011; Stacks modules [locator] invertibility immediately preceding Definition 6.3.6; lemma-pullback-invertible.
[relation] every original Cartier sheaf pulls back to an actual rank-one locally free sheaf on the SAME normalized curve.
[status] statement; unproved [scope] the pulled sheaf is already constructed; it is not supplied as a separate line bundle. -/
def pullbackInvertibleStatement : Prop := ∀ D : CartierDivisor X.scheme,
  SheafFoundations.Invertible (CompleteCurves.normalizedCurve X C N).scheme
    (pullbackSheaf X C N (cartierSheaf X.scheme D))

/-- [source] CLS2011 [locator] Proposition 6.3.7(a).
[relation] the defined intersection number adds under addition of the ORIGINAL Cartier divisors.
[status] statement; unproved [scope] the pairing is the fixed cohomological normalization-pullback expression, not a supplied bilinear function. -/
def additivityStatement : Prop := ∀ D E : CartierDivisor X.scheme,
  number X C N (D + E) = number X C N D + number X C N E

/-- [source] CLS2011 [locator] Proposition 6.3.7(b).
[relation] equality in the ACTUAL original Cartier class quotient preserves the defined intersection number.
[status] statement; unproved [scope] linear equivalence is the original principal-Cartier quotient relation. -/
def linearEquivalenceStatement : Prop := ∀ D E : CartierDivisor X.scheme,
  cartierClassMap X.scheme D = cartierClassMap X.scheme E → number X C N D = number X C N E

/-- [source] CLS2011; Stacks morphisms [locator] well-definedness of Definition 6.3.6; native normalization construction.
[relation] different technical proof data for the SAME native generic-point normalization give the same number for every original divisor.
[status] statement; unproved [scope] only the explicitly fixed native construction is compared; no arbitrary numerical pairing is admitted. -/
def modelIndependenceStatement : Prop :=
  ∀ N' : CompleteCurves.Normalization X C, ∀ D : CartierDivisor X.scheme,
    number X C N D = number X C N' D

/-- [source] CLS2011 [locator] Definition 6.3.6 and Proposition 6.3.7(a),(b).
[relation] the ORIGINAL curve has native normalization data and the literal intersection construction is invertible, additive, invariant under original linear equivalence and independent of its technical proof data.
[status] statement; unproved [scope] nonemptiness is a conclusion, preventing vacuous universal claims about absent normalizations. Both printed clauses are retained for all original divisors. -/
def fullStatement : Prop := Nonempty (CompleteCurves.Normalization X C) ∧
  ∀ N : CompleteCurves.Normalization X C,
    pullbackInvertibleStatement X C N ∧ additivityStatement X C N ∧
      linearEquivalenceStatement X C N ∧ modelIndependenceStatement X C N

end Toric.FullBook.CurveIntersections
