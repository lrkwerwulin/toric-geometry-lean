module

public import Toric.FullBook.PolytopeProjectiveScheme
public import Toric.FullBook.SchemeQuotientDescent
public import Toric.FullBook.ClosedImageFromDense
public import Toric.FanSchemeStatements

/-! # The specified quotient descent and image in CLS Proposition 5.4.7 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements
open Toric.CLS.Chapter02.Polytopes

namespace Toric.FullBook.PolytopeCoxDescent

variable {n : ℕ} {P : Set (RealSpace n)} (A : PolytopeDivisors.Data P)
variable (h : HasColimit (chartDiagram ℂ A.fan))

/-- [source] CLS2011 [locator] the quotient pi in the diagram of Proposition 5.4.7.
[relation] the actual Cox open, specified character action, normal-fan scheme, quotient and torus diagram.
[status] structure definition [scope] all quotient properties and the epimorphic torus map belong to an existence conclusion below. -/
structure Presentation where
  action : GoodQuotients.Action (CoxRing.QuotientGroup A.rays) (CoxOpenScheme.source A.rays)
  restricted : CoxOpenScheme.IsRestrictedAction A.rays action
  map : CoxOpenScheme.source A.rays ⟶ gluedFanScheme ℂ A.fan h
  good : GoodQuotients.IsGoodQuotient action map
  categorical : GoodQuotients.IsCategoricalQuotient action map
  surjective : Function.Surjective map
  over : map ≫ gluedStructureMap ℂ A.fan h = CoxOpenScheme.toBase A.rays
  torusRange : CoxOpenScheme.torusRangeStatement A.rays
  torusDiagram : CoxOpenScheme.torusToSource A.rays torusRange ≫ map =
    CoxOpenScheme.torusProjection A.rays ≫ ToricBoundaryStatements.fanTorusInclusion ℂ A.fan h
  torusEpi : Epi (CoxOpenScheme.torusProjection A.rays)

/-- [source] CLS2011 [locator] the Cox good categorical quotient used in Proposition 5.4.7.
[relation] the required presentation exists for the actual complete normal-fan scheme.
[status] statement; unproved [scope] no quotient map or action is supplied as an unverified global assumption. -/
def presentationStatement : Prop := Nonempty (Presentation A h)

variable {s : ℕ} (L : Fin s ≃ LatticePoints P)
variable (Q : Presentation A h) (hC : PolytopeProjectiveScheme.coverStatement A L)

/-- [source] CLS2011 [locator] G-invariance in the proof of Proposition 5.4.7.
[relation] the constructed projective scheme morphism is invariant under the specified restricted character action.
[status] statement; unproved [scope] equality is of scheme morphisms, not merely their values at complex points. -/
def invarianceStatement : Prop :=
  GoodQuotients.IsInvariantMorphism Q.action (PolytopeProjectiveScheme.psi A L hC)

/-- [source] CLS2011 [locator] the dotted morphism phi in Proposition 5.4.7.
[relation] categorical descent of the actual P-monomial scheme morphism through the actual quotient.
[status] conditional construction [scope] its precise invariance proof is explicit; the closed full statement concludes that proof. -/
def morphism (hi : invarianceStatement A h L Q hC) :
    gluedFanScheme ℂ A.fan h ⟶ ProjectiveCoordinateMap.target s :=
  SchemeQuotientDescent.descend Q.action Q.map Q.categorical
    (PolytopeProjectiveScheme.psi A L hC) hi

/-- [source] CLS2011 [locator] the upper-right triangle in Proposition 5.4.7.
[relation] composing the actual descended map with pi recovers Psi.
[status] proved [scope] follows from categorical descent, not pointwise orbit selection. -/
theorem factor (hi : invarianceStatement A h L Q hC) :
    Q.map ≫ morphism A h L Q hC hi = PolytopeProjectiveScheme.psi A L hC :=
  SchemeQuotientDescent.factor Q.action Q.map Q.categorical _ hi

/-- [source] CLS2011 [locator] uniqueness of the dotted map in Proposition 5.4.7.
[relation] the constructed map is the only scheme morphism with this factorization.
[status] proved [scope] the target, quotient and coordinate map are fixed. -/
theorem unique (hi : invarianceStatement A h L Q hC)
    (f : gluedFanScheme ℂ A.fan h ⟶ ProjectiveCoordinateMap.target s)
    (hf : Q.map ≫ f = PolytopeProjectiveScheme.psi A L hC) :
    f = morphism A h L Q hC hi :=
  SchemeQuotientDescent.unique Q.action Q.map Q.categorical _ hi f hf

/-- [source] CLS2011 [locator] equality of the images of phi and Psi in Proposition 5.4.7.
[relation] the actual two scheme morphisms have the same image.
[status] proved [scope] uses the surjectivity assertion included in the specified quotient presentation. -/
theorem range_eq (hi : invarianceStatement A h L Q hC) :
    Set.range (morphism A h L Q hC hi) = Set.range (PolytopeProjectiveScheme.psi A L hC) :=
  SchemeQuotientDescent.range_eq Q.action Q.map Q.categorical _ hi Q.surjective

/-- [source] CLS2011 [locator] the descended morphism in Proposition 5.4.7 is over C.
[relation] compatibility of Psi with the base descends through the actual categorical quotient.
[status] proved conditional on the stated Psi base diagram [scope] uses the fixed fan structure map. -/
theorem over_base (hi : invarianceStatement A h L Q hC)
    (hb : PolytopeProjectiveScheme.psiOverStatement A L hC) :
    morphism A h L Q hC hi ≫ PolytopeProjectiveScheme.targetToBase s =
      gluedStructureMap ℂ A.fan h := by
  apply SchemeQuotientDescent.over_base Q.action Q.map Q.categorical _ hi
  exact hb.trans Q.over.symm

/-- [source] CLS2011 [locator] the lower triangle in Proposition 5.4.7.
[relation] the descended morphism restricts to the actual character morphism on the actual fan torus.
[status] proved conditional on the separately stated outside-square identity [scope] cancellation uses the precise epimorphic torus projection in the quotient presentation. -/
theorem torus_triangle (hi : invarianceStatement A h L Q hC) (hs : 0 < s)
    (ht : PolytopeProjectiveScheme.torusSquareStatement A L hs hC Q.torusRange) :
    ToricBoundaryStatements.fanTorusInclusion ℂ A.fan h ≫ morphism A h L Q hC hi =
      PolytopeProjectiveScheme.phi L hs := by
  letI := Q.torusEpi
  apply (cancel_epi (CoxOpenScheme.torusProjection A.rays)).mp
  rw [← Category.assoc, ← Q.torusDiagram, Category.assoc, factor]
  exact ht

/-- [source] CLS2011 [locator] image proof in Proposition 5.4.7.
[relation] actual properness, torus density and the fixed closure comparison imply the exact image conclusion.
[status] proved conditional on those explicitly named geometric assertions [scope] no unrelated closed set replaces the independent homogeneous-ideal zero locus. -/
theorem image_eq (hi : invarianceStatement A h L Q hC) (hs : 0 < s)
    (ht : PolytopeProjectiveScheme.torusSquareStatement A L hs hC Q.torusRange)
    (hd : DenseRange (ToricBoundaryStatements.fanTorusInclusion ℂ A.fan h))
    (hp : IsProper (morphism A h L Q hC hi))
    (hc : PolytopeProjectiveScheme.torusClosureStatement L hs) :
    Set.range (morphism A h L Q hC hi) = PolytopeProjectiveScheme.toricClosedSet L := by
  letI := hp
  calc
    _ = closure (Set.range (ToricBoundaryStatements.fanTorusInclusion ℂ A.fan h ≫
        morphism A h L Q hC hi)) :=
      ClosedImageFromDense.scheme_range_eq_closure _ _ hd
    _ = closure (Set.range (PolytopeProjectiveScheme.phi L hs)) := by
      rw [torus_triangle A h L Q hC hi hs ht]
    _ = _ := hc

/-- [source] CLS2011 [locator] all claims of Proposition 5.4.7, as a closed scheme-form target.
[relation] existence of the coordinate cover, quotient, invariant scheme map, commuting torus diagram, proper descended morphism and exact toric image.
[status] statement; unproved [scope] the quotient, invariance and cover are conclusions; the actual classically defined homogeneous ideal fixes the image. -/
def fullStatement (hs : 0 < s) : Prop :=
  ∃ hc : PolytopeProjectiveScheme.coverStatement A L,
    ∃ q : Presentation A h, ∃ hi : invarianceStatement A h L q hc,
      PolytopeProjectiveScheme.torusSquareStatement A L hs hc q.torusRange ∧
      PolytopeProjectiveScheme.psiOverStatement A L hc ∧
      IsProper (morphism A h L q hc hi) ∧
      Set.range (morphism A h L q hc hi) = PolytopeProjectiveScheme.toricClosedSet L

/-- [source] CLS2011 [locator] the very ample paragraph following Proposition 5.4.7.
[relation] in the very ample case the specified descended map is a closed immersion into the actual projective space.
[status] statement; unproved [scope] this is the existing morphism, not existence of a separate embedding. -/
def veryAmpleStatement (hi : invarianceStatement A h L Q hC) : Prop :=
  VeryAmple P → IsClosedImmersion (morphism A h L Q hC hi)

/-- [source] CLS2011 [locator] Proposition 5.4.7 with the toric gluing existence obligation included.
[relation] a fan colimit and all the closed descent conclusions exist for the specified polytope.
[status] statement; unproved [scope] the colimit is a conclusion, not an extra unverified global instance. -/
def existenceStatement (hs : 0 < s) : Prop :=
  ∃ hc : HasColimit (chartDiagram ℂ A.fan), fullStatement A hc L hs

end Toric.FullBook.PolytopeCoxDescent
