module

public import Toric.FullBook.CoxRing
public import Toric.FullBook.FanGeometry
public import Toric.FullBook.ProjectiveGeometry

/-! # Primitive relations and the two assertions of CLS Proposition 7.3.6 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements
open scoped BigOperators Classical

namespace Toric.FullBook.PrimitiveRelations

variable {n : ℕ} (fan : FiniteRationalFan n) (R : RayEnumeration fan)

/-- [source] CLS2011 [locator] gamma(1) in (7.3.5).
[relation] the actual enumerated rays whose primitive vectors lie in gamma.
[status] construction [scope] gamma is a member of the original fan. -/
def coneRays (γ : ConeIndex fan) : Finset (Fin R.count) :=
  Finset.univ.filter (fun ρ => realize (R.vector ρ) ∈ γ.val)

/-- [source] CLS2011 [locator] the left-hand side of (7.3.5).
[relation] sum the primitive integral generators of the specified collection.
[status] construction [scope] no real coefficients or multiplicities are inserted. -/
def raySum (P : Finset (Fin R.count)) : Lattice n := ∑ ρ ∈ P, R.vector ρ

/-- [source] CLS2011 [locator] the minimal cone containing the sum in (7.3.5).
[relation] containment and inclusion-minimality among all original fan cones.
[status] definition [scope] a genuine minimum, not a freely supplied cone. -/
def IsMinimalCone (P : Finset (Fin R.count)) (γ : ConeIndex fan) : Prop :=
  realize (raySum fan R P) ∈ γ.val ∧
    ∀ τ : ConeIndex fan, realize (raySum fan R P) ∈ τ.val → γ.val ≤ τ.val

/-- [source] CLS2011 [locator] equation (7.3.5), recalling section 6.4.
[relation] a primitive collection, its minimal target cone, positive rational coefficients and exact lattice-vector equation.
[status] structure definition [scope] coefficients are indexed by gamma(1), correcting the dangling sigma(1) in the later raw TeX clause. -/
structure Relation (P : Finset (Fin R.count)) where
  primitive : CoxRing.IsPrimitiveCollection R P
  cone : ConeIndex fan
  minimal : IsMinimalCone fan R P cone
  coefficient : {ρ // ρ ∈ coneRays fan R cone} → ℚ
  positive : ∀ ρ, 0 < coefficient ρ
  equation : realize (raySum fan R P) =
    ∑ ρ, (coefficient ρ : ℝ) • realize (R.vector ρ.val)

/-- [source] CLS2011 [locator] existence of the primitive relation recalled before Proposition 7.3.6.
[relation] every primitive collection of a smooth complete fan has such a relation.
[status] statement; unproved [scope] completeness ensures that the sum lies in the support; smoothness ensures simplicial coefficients. -/
def existenceStatement : Prop := IsSmooth fan → IsComplete fan →
  ∀ P, CoxRing.IsPrimitiveCollection R P → Nonempty (Relation fan R P)

variable (h : HasColimit (chartDiagram ℂ fan))

/-- [source] CLS2011 [locator] Proposition 7.3.6(a).
[relation] the collection and target-cone rays are disjoint and every positive coefficient is an integer.
[status] statement; unproved [scope] projectivity is the actual scheme morphism condition; gamma(1) is the coefficient domain. -/
def disjointIntegralStatement : Prop := IsSmooth fan →
  ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ fan h) →
    ∀ (P) (q : Relation fan R P),
      Disjoint P (coneRays fan R q.cone) ∧
        ∀ ρ, ∃ c : ℤ, 0 < c ∧ (c : ℚ) = q.coefficient ρ

/-- [source] CLS2011 [locator] Proposition 7.3.6(b).
[relation] a primitive collection has sum of its primitive generators equal to zero.
[status] statement; unproved [scope] retains smoothness and actual projectivity; the empty collection cannot satisfy primitivity. -/
def zeroSumStatement : Prop := IsSmooth fan →
  ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ fan h) →
    ∃ P, CoxRing.IsPrimitiveCollection R P ∧ raySum fan R P = 0

end Toric.FullBook.PrimitiveRelations
