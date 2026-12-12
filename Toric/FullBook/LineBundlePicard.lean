module

public import Toric.FullBook.LineBundleSections
public import Toric.CartierPicardStatements

/-!
# CLS 6.0: invertible sheaves, tensor products and Cartier classes

The tensor sheaf and Picard class type are the actual constructions downloaded
with the project. This module relates them to the prescribed-rank and fiber
definitions in the FullBook layer. Existence of a geometric total space of a
vector bundle is still a distinct obligation.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct

namespace Toric.FullBook.LineBundlePicard

open Toric.CartierDivisorStatements Toric.CartierSheafStatements
open Toric.CartierTensorStatements Toric.CartierAmplenessStatements

variable (X : Scheme)

/-- [source] CLS2011; StacksProject [locator] Definition 6.0.13, invertible sheaves; modules.tex, definition-locally-free.
[relation] the rank-one free-sheaf and slice-site unit-trivialization definitions agree.
[status] statement; unproved [scope] the comparison uses the same actual module sheaf. -/
def invertibleComparisonStatement (F : X.Modules) : Prop :=
  SheafFoundations.Invertible X F ↔ IsInvertibleSheaf X F

/-- [source] CLS2011; StacksProject [locator] tensor products preceding Definition 6.0.12; modules.tex, section-tensor-product.
[relation] sections of the actual tensor sheaf on an affine open are the tensor product of the two section modules.
[status] statement; unproved [scope] both sheaves are quasicoherent; the required linear equivalence sends each pure tensor to the constructed section. -/
def tensorAffineSectionsStatement (F G : X.Modules) : Prop :=
  F.IsQuasicoherent → G.IsQuasicoherent → ∀ U : X.Opens, IsAffineOpen U →
    ∃ e : (Γ(F, U) ⊗[Γ(X, U)] Γ(G, U)) ≃ₗ[Γ(X, U)] Γ(tensorSheaf X F G, U),
      ∀ (s : Γ(F, U)) (t : Γ(G, U)), e (s ⊗ₜ[Γ(X, U)] t) = tensorSection X F G U s t

/-- [source] CLS2011 [locator] pullback discussion after Corollary 6.0.25.
[relation] the actual module-sheaf pullback of an invertible sheaf is invertible.
[status] statement; unproved [scope] the vector-bundle fiber-product construction is not assumed here. -/
def pullbackInvertibleStatement {Z : Scheme} (f : Z ⟶ X) (F : X.Modules) : Prop :=
  SheafFoundations.Invertible X F →
    SheafFoundations.Invertible Z ((Scheme.Modules.pullback f).obj F)

/-- [source] CLS2011 [locator] Exercise 6.0.10.
[relation] the actual pullback of a globally generated sheaf is globally generated.
[status] statement; unproved [scope] formulated through stalk generation; applies in particular to line bundles. -/
def pullbackGlobalGenerationStatement {Z : Scheme} (f : Z ⟶ X) (F : X.Modules) : Prop :=
  SheafFoundations.GeneratedByGlobals X F →
    SheafFoundations.GeneratedByGlobals Z ((Scheme.Modules.pullback f).obj F)

variable [IsIntegral X]

/-- [source] CLS2011 [locator] Theorem 6.0.18, local-rank consequence.
[relation] the actual Cartier divisor sheaf is locally free of rank one in the prescribed-rank definition.
[status] statement; unproved [scope] the downloaded slice-site rank-one proof is already available; this target records the rank-definition comparison. -/
def cartierRankOneStatement (D : CartierDivisor X) : Prop :=
  SheafFoundations.Invertible X (cartierSheaf X D)

/-- [source] CLS2011 [locator] equation (6.0.4) and Corollary 6.0.25.
[relation] the existing local-unit nonvanishing open agrees with the actual residue-field fiber value.
[status] statement; unproved [scope] both sides use the same global Cartier section. -/
def cartierFiberNonvanishingStatement (D : CartierDivisor X) : Prop :=
  ∀ (s : cartierSections X D ⊤) (x : X),
    x ∈ nonvanishingOpen X D s ↔
      LineBundleSections.fiberValue X (cartierSheaf X D) ⊤ x (by simp) s ≠ 0

variable (b : X ⟶ Spec (CommRingCat.of ℂ))

/-- [source] CLS2011 [locator] Corollary 6.0.25(a)--(c), nonvanishing formulation.
[relation] global generation, no basepoints of the complete linear system and the local-unit nonvanishing test agree.
[status] statement; unproved [scope] the zero-divisor support identification remains a separate divisor comparison; no geometric total space is postulated. -/
def cartierBasepointCriterionStatement (D : CartierDivisor X) : Prop :=
  (SheafFoundations.GeneratedByGlobals X (cartierSheaf X D) ↔
    LineBundleSections.NoBasepoints X b (cartierSheaf X D) ⊤) ∧
  (LineBundleSections.NoBasepoints X b (cartierSheaf X D) ⊤ ↔
    ∀ x : X, ∃ s : cartierSections X D ⊤, x ∈ nonvanishingOpen X D s)

end Toric.FullBook.LineBundlePicard
