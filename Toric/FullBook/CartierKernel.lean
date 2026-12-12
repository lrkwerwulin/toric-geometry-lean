module

public import Toric.FullBook.ToricDivisors
public import Mathlib.Algebra.DirectSum.Module

/-!
# CLS Proposition 4.2.9: Cartier data as the kernel of overlap differences

The local character quotients, their restriction maps, finite direct sums and
overlap-difference map are constructed. The geometric Cartier comparison is an
explicit proposition about this fixed kernel, not an unspecified isomorphic group.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Toric Toric.FanoMirrorStatements Toric.PolytopeSupportStatements
open Toric.FanSchemeStatements Toric.ToricBoundaryStatements
open Toric.FullBook.WeilDivisors
open scoped DirectSum

namespace Toric.FullBook.CartierKernel

variable {n : ℕ}

/-- [source] CLS2011 [locator] M(sigma) in Theorem 4.2.8 and Proposition 4.2.9.
[relation] restriction of integral linear forms to the actual real cone.
[status] construction [scope] the codomain is the additive group of real-valued functions on that cone. -/
def restrictionValues (C : Cone n) : Lattice n →+ (C → ℝ) where
  toFun m x := realPairing (realize m) x.val
  map_zero' := by funext x; simp [realize,realPairing]
  map_add' m l := by
    funext x
    simp [realize,realPairing,Pi.add_apply,add_mul,Finset.sum_add_distrib]

/-- [source] CLS2011 [locator] M(sigma)=sigma-perp intersect M, Proposition 4.2.9.
[relation] the actual integral annihilator subgroup.
[status] construction [scope] vanishing is required on every point of the cone. -/
def annihilator (C : Cone n) : AddSubgroup (Lattice n) := (restrictionValues C).ker

/-- [source] CLS2011 [locator] quotient characters M/M(sigma), Proposition 4.2.9.
[relation] the actual additive quotient by the integral annihilator.
[status] construction [scope] lower-dimensional cones retain their nontrivial annihilator. -/
abbrev LocalCharacters (C : Cone n) := Lattice n ⧸ annihilator C

/-- [source] CLS2011 [locator] restriction to a face in Proposition 4.2.9.
[relation] annihilators reverse cone inclusion.
[status] proved construction [scope] no polyhedral or full-dimensional assumption is needed. -/
theorem annihilator_mono {C F : Cone n} (hFC : F ≤ C) : annihilator C ≤ annihilator F := by
  intro m hm
  change restrictionValues C m = 0 at hm
  change restrictionValues F m = 0
  funext x
  exact congrFun hm ⟨x.val,hFC x.property⟩

/-- [source] CLS2011 [locator] overlap quotient maps in Proposition 4.2.9.
[relation] the canonical homomorphism M/M(C) to M/M(F) when F is contained in C.
[status] construction [scope] the map is induced by the identity on M. -/
def restrictCharacters {C F : Cone n} (hFC : F ≤ C) : LocalCharacters C →+ LocalCharacters F :=
  QuotientAddGroup.lift _ (QuotientAddGroup.mk' (annihilator F)) (by
    intro m hm
    exact (QuotientAddGroup.eq_zero_iff _).mpr (annihilator_mono hFC hm))

/-- [source] CLS2011 [locator] maximal cones sigma_i in Proposition 4.2.9.
[relation] a finite nonredundant enumeration of the actual maximal cones.
[status] structure definition [scope] it specifies only the indexing used in the displayed direct sums. -/
structure MaximalCharts (fan : FiniteRationalFan n) where
  count : ℕ
  cone : Fin count → Cone n
  maximal : ∀ i, IsMaximalCone fan (cone i)
  injective : Function.Injective cone
  exhaustive : ∀ C, IsMaximalCone fan C → ∃ i, cone i = C

variable {fan : FiniteRationalFan n} (A : MaximalCharts fan)

/-- [source] CLS2011 [locator] i<j in the second direct sum, Proposition 4.2.9.
[relation] the actual finite ordered pair index.
[status] definition [scope] diagonal and duplicate reversed pairs are excluded. -/
abbrev Pairs := {p : Fin A.count × Fin A.count // p.1 < p.2}

/-- [source] CLS2011 [locator] first direct sum in Proposition 4.2.9.
[relation] the actual direct sum of local character quotients over maximal cones.
[status] construction [scope] the finite direct sum has not been replaced by an unexplained product. -/
abbrev LocalSum := ⨁ i : Fin A.count, LocalCharacters (A.cone i)

/-- [source] CLS2011 [locator] second direct sum in Proposition 4.2.9.
[relation] the actual direct sum of character quotients on pairwise cone intersections.
[status] construction [scope] the intersections are the actual cone infima. -/
abbrev OverlapSum := ⨁ p : Pairs A, LocalCharacters (A.cone p.val.1 ⊓ A.cone p.val.2)

/-- [source] CLS2011 [locator] coordinates on the finite direct sum, Proposition 4.2.9.
[relation] canonical finite direct-sum coordinate equivalence.
[status] construction [scope] Mathlib supplies the actual inverse and additive laws. -/
def localCoordinates : LocalSum A ≃ₗ[ℤ] ∀ i : Fin A.count, LocalCharacters (A.cone i) :=
  DirectSum.linearEquivFunOnFintype ℤ _ _

/-- [source] CLS2011 [locator] overlap coordinates in Proposition 4.2.9.
[relation] canonical finite direct-sum coordinate equivalence on the overlap indices.
[status] construction [scope] the quotient groups carry their natural Z-module structures. -/
def overlapCoordinates : OverlapSum A ≃ₗ[ℤ]
    ∀ p : Pairs A, LocalCharacters (A.cone p.val.1 ⊓ A.cone p.val.2) :=
  DirectSum.linearEquivFunOnFintype ℤ _ _

/-- [source] CLS2011 [locator] overlap difference arrow in Proposition 4.2.9.
[relation] restrict the two local classes to the same intersection and subtract.
[status] construction [scope] the order of subtraction is i minus j for i<j. -/
def coordinateDifference :
    (∀ i : Fin A.count, LocalCharacters (A.cone i)) →+
      ∀ p : Pairs A, LocalCharacters (A.cone p.val.1 ⊓ A.cone p.val.2) where
  toFun s p := restrictCharacters inf_le_left (s p.val.1) -
    restrictCharacters inf_le_right (s p.val.2)
  map_zero' := by funext p; simp
  map_add' s t := by funext p; simp only [Pi.add_apply,map_add]; abel

/-- [source] CLS2011 [locator] the displayed direct-sum arrow in Proposition 4.2.9.
[relation] the actual additive homomorphism between the two finite direct sums.
[status] construction [scope] only the canonical coordinate equivalences are used. -/
def differenceMap : LocalSum A →+ OverlapSum A :=
  (overlapCoordinates A).symm.toAddMonoidHom.comp
    ((coordinateDifference A).comp (localCoordinates A).toAddMonoidHom)

/-- [source] CLS2011 [locator] the kernel in Proposition 4.2.9.
[relation] the actual additive kernel of the constructed overlap-difference map.
[status] construction [scope] compatible local classes are defined by the map, not supplied as arbitrary data. -/
abbrev CompatibleData := (differenceMap A).ker

universe u
variable (k : Type u) [Field k] (h : HasColimit (chartDiagram k fan))
variable (R : RayEnumeration fan) (hρ : rayCodimensionStatement k fan h R)
variable [IsIntegral (gluedFanScheme k fan h)] [IsLocallyNoetherian (gluedFanScheme k fan h)]

/-- [source] CLS2011 [locator] invariant Cartier divisors in Proposition 4.2.9.
[relation] the actual coefficient tuples whose geometric Weil divisors are locally principal.
[status] construction [scope] a comap of the literal Cartier subgroup, independent of local character data. -/
def GeometricCartierCoefficients : AddSubgroup (DivisorCoefficients R) :=
  (cartierSubgroup (gluedFanScheme k fan h)).comap
    (ToricDivisors.invariantDivisorMap k fan h R hρ)

/-- [source] CLS2011 [locator] Proposition 4.2.9.
[relation] the geometric invariant Cartier group is canonically the kernel of the explicit direct-sum arrow.
[status] statement; unproved [scope] at each maximal cone the isomorphism must be the class of an actual local integral equation. -/
def geometricKernelComparisonStatement : Prop :=
  ∃ e : GeometricCartierCoefficients k h R hρ ≃+ CompatibleData A,
    ∀ (a : GeometricCartierCoefficients k h R hρ) (i : Fin A.count),
      ∃ m ∈ localEquationSet R a.val (A.cone i),
        localCoordinates A (e a).val i = (QuotientAddGroup.mk' (annihilator (A.cone i))) m

end Toric.FullBook.CartierKernel
