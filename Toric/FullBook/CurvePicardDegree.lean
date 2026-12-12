module

public import Toric.FullBook.CurveLineBundleDegrees
public import Toric.PicardGroupStructureStatements

/-! # The intrinsic degree on actual Cartier and invertible-sheaf class groups -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory AlgebraicGeometry
open Toric.CartierDivisorStatements Toric.CartierSheafStatements
open Toric.CartierTensorStatements Toric.CartierPicardStatements
open Toric.PicardGroupStructureStatements

namespace Toric.FullBook.CurvePicardDegree

variable (C : ProperCurves.Data)
local instance : IsIntegral C.scheme := C.integral

/-- [source] CLS2011 [locator] the map deg:Pic(C) to Z immediately after Theorem 6.3.3.
[relation] the additive map on the ACTUAL Cartier quotient has its value fixed on EVERY original divisor by the intrinsic cohomological degree of O(D).
[status] definition [scope] an arbitrary homomorphism without this exact representative formula does not meet the condition. -/
def CartierFormula (d : CartierClassGroup C.scheme →+ ℤ) : Prop :=
  ∀ D : CartierDivisor C.scheme,
    d (cartierClassMap C.scheme D) = CurveLineBundleDegrees.degree C (cartierSheaf C.scheme D)

/-- [source] CLS2011 [locator] the canonical degree map after Theorem 6.3.3.
[relation] its values on the original Cartier divisors determine the actual quotient homomorphism uniquely.
[status] proved [scope] uniqueness uses the actual surjective quotient map, not a supplied spanning certificate. -/
theorem cartier_unique (d e : CartierClassGroup C.scheme →+ ℤ)
    (hd : CartierFormula C d) (he : CartierFormula C e) : d = e := by
  apply AddMonoidHom.ext
  intro c
  have hs : Function.Surjective (cartierClassMap C.scheme) := QuotientAddGroup.mk'_surjective _
  obtain ⟨D, rfl⟩ := hs c
  exact (hd D).trans (he D).symm

/-- [source] CLS2011; Stacks01CX [locator] Picard-group degree following 6.3.3; invertible-sheaf isomorphism classes.
[relation] the ACTUAL sheaf-isomorphism quotient, with its prescribed tensor group structure, carries the additive degree with the intrinsic value on EVERY original invertible sheaf.
[status] structure definition [scope] existence concludes the tensor closure, quotient compatibility and group laws; no arbitrary group operation or numerical map is supplied as an input. -/
structure Realization where
  tensorClosed : ∀ L M : C.scheme.Modules, tensorInvertibleStatement C.scheme L M
  tensorWellDefined : tensorClassWellDefinedStatement C.scheme tensorClosed
  tensorLaws : picardTensorLawsStatement C.scheme tensorClosed tensorWellDefined
  hom :
    letI := picardAddCommGroup C.scheme tensorClosed tensorWellDefined tensorLaws
    PicardClass C.scheme →+ ℤ
  on_sheaf : ∀ L : InvertibleSheaf C.scheme,
    hom (picardClass C.scheme L) = CurveLineBundleDegrees.degree C L.val

/-- [source] CLS2011 [locator] actual degree function on Pic(C) after Theorem 6.3.3.
[relation] evaluate the specified additive homomorphism on the ORIGINAL sheaf class.
[status] construction conditional on the stated realization [scope] the underlying carrier is the actual isomorphism quotient, not Cartier classes renamed as sheaves. -/
def value (R : Realization C) (p : PicardClass C.scheme) : ℤ := R.hom p

/-- [source] CLS2011 [locator] the degree map on isomorphism classes after Theorem 6.3.3.
[relation] every original invertible sheaf has its actual cohomological degree under the constructed class map.
[status] proved [scope] conditional only on the explicit degree realization, whose existence is a separate target. -/
theorem value_on_sheaf (R : Realization C) (L : InvertibleSheaf C.scheme) :
    value C R (picardClass C.scheme L) = CurveLineBundleDegrees.degree C L.val := R.on_sheaf L

/-- [source] CLS2011 [locator] tensor addition in the Picard-group degree after 6.3.3.
[relation] degree adds under the ORIGINAL descended sheaf tensor operation.
[status] proved [scope] the supplied proofs establish the prescribed operation's laws, not an arbitrary replacement group. -/
theorem value_tensor (R : Realization C) (p q : PicardClass C.scheme) :
    value C R (picardTensor C.scheme R.tensorClosed R.tensorWellDefined p q) =
      value C R p + value C R q := by
  let := picardAddCommGroup C.scheme R.tensorClosed R.tensorWellDefined R.tensorLaws
  exact R.hom.map_add p q

/-- [source] CLS2011 [locator] the structure-sheaf class in the Picard degree map.
[relation] the ACTUAL tensor-unit class has degree zero.
[status] proved [scope] the same prescribed Picard group structure is used. -/
theorem value_unit (R : Realization C) : value C R (unitPicardClass C.scheme) = 0 := by
  let := picardAddCommGroup C.scheme R.tensorClosed R.tensorWellDefined R.tensorLaws
  exact R.hom.map_zero

/-- [source] CLS2011 [locator] well-defined degree on Pic(C) after 6.3.3.
[relation] the intrinsic value on every original invertible sheaf determines the class function uniquely.
[status] proved [scope] no equality of independently supplied group structures is assumed. -/
theorem value_unique (R S : Realization C) (p : PicardClass C.scheme) : value C R p = value C S p := by
  refine Quotient.inductionOn p ?_
  intro L
  exact (R.on_sheaf L).trans (S.on_sheaf L).symm

/-- [source] CLS2011 [locator] the Cartier/Picard interpretation of degree after 6.3.3 and in 6.3.4(c).
[relation] both actual class models give the SAME value on the original divisor D and original sheaf O(D).
[status] definition [scope] preserves the fixed class map [D] to [O(D)], not an arbitrary abstract group equivalence. -/
def Compatible (R : Realization C) (d : CartierClassGroup C.scheme →+ ℤ) : Prop :=
  ∀ D : CartierDivisor C.scheme,
    value C R (cartierToPicard C.scheme D) = d (cartierClassMap C.scheme D)

/-- [source] CLS2011 [locator] the surjective degree homomorphism immediately after Theorem 6.3.3.
[relation] the original smooth proper curve has actual degree homomorphisms on BOTH class models, with intrinsic representative formulas, surjectivity and fixed Cartier/sheaf compatibility.
[status] statement; unproved [scope] all tensor-law witnesses and both actual maps are conclusions; line-sheaf surjectivity alone is not substituted for a group homomorphism. -/
def fullStatement : Prop := ProperCurves.IsSmooth C →
  ∃ R : Realization C, Function.Surjective (value C R) ∧
    ∃ d : CartierClassGroup C.scheme →+ ℤ,
      CartierFormula C d ∧ Function.Surjective d ∧ Compatible C R d

end Toric.FullBook.CurvePicardDegree
