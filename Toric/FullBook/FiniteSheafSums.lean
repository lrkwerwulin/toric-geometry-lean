module

public import Toric.FullBook.SheafFoundations
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # Actual finite direct sums of module sheaves used in CLS 7.3 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.FiniteSheafSums

variable (X : Scheme) {r : ℕ} (F : Fin r → X.Modules)

local instance : HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts

/-- [source] CLS2011 [locator] the locally free sheaf in (7.3.1).
[relation] the actual categorical finite biproduct in the abelian category of module sheaves.
[status] construction [scope] retains each original sheaf, rather than only its rank. -/
def directSum : X.Modules := biproduct F

/-- [source] CLS2011 [locator] the summands in (7.3.1).
[relation] the canonical sheaf inclusion of the specified summand.
[status] construction [scope] a morphism of actual module sheaves. -/
def inclusion (i : Fin r) : F i ⟶ directSum X F := biproduct.ι F i

/-- [source] CLS2011 [locator] the components of (7.3.1).
[relation] the canonical sheaf projection onto the specified summand.
[status] construction [scope] its domain is the same constructed direct sum. -/
def projection (i : Fin r) : directSum X F ⟶ F i := biproduct.π F i

/-- [source] CLS2011 [locator] component coordinates of a direct sum in (7.3.1).
[relation] inclusion followed by the same component projection is the identity.
[status] proved [scope] actual sheaf-morphism equality. -/
theorem inclusion_projection (i : Fin r) : inclusion X F i ≫ projection X F i = 𝟙 (F i) := by
  simp [inclusion, projection]

/-- [source] CLS2011 [locator] component coordinates of a direct sum in (7.3.1).
[relation] the off-diagonal composite of inclusion and projection is zero.
[status] proved [scope] actual sheaf-morphism equality. -/
theorem inclusion_projection_of_ne (i j : Fin r) (h : i ≠ j) :
    inclusion X F i ≫ projection X F j = 0 := by
  simp [inclusion, projection, h]

/-- [source] CLS2011 [locator] local sections of the direct sum in (7.3.1).
[relation] the specified component functions obtained from the actual sheaf projections.
[status] construction [scope] every open subset has its own section modules. -/
def sectionComponents (U : X.Opens) (s : Γ(directSum X F, U)) : ∀ i, Γ(F i, U) :=
  fun i => (projection X F i).app U s

/-- [source] CLS2011 [locator] the direct-sum sheaf in (7.3.1).
[relation] sections of the finite direct sum are the product of the original section modules, via the canonical projections.
[status] statement; unproved [scope] fixes the linear equivalence on every section, not just the dimensions. -/
def sectionsStatement : Prop := ∀ U : X.Opens,
  ∃ e : Γ(directSum X F, U) ≃ₗ[Γ(X, U)] (∀ i, Γ(F i, U)),
    ∀ s, e s = sectionComponents X F U s

/-- [source] CLS2011 [locator] the rank-r assertion following (7.3.1).
[relation] a direct sum of r invertible sheaves is locally free of rank r.
[status] statement; unproved [scope] the sheaf is the actual finite biproduct. -/
def locallyFreeStatement : Prop :=
  (∀ i, SheafFoundations.Invertible X (F i)) → SheafFoundations.LocallyFreeRank X (directSum X F) r

end Toric.FullBook.FiniteSheafSums
