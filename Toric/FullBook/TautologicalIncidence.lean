module

public import Toric.FullBook.ProjectiveLineBundles

/-! # The literal incidence equations x_i y_j=x_j y_i over projective space -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.TautologicalIncidence

variable (n : ℕ)

/-- [source] CLS2011 [locator] P^n times C^(n+1), Examples 6.0.19 and 7.3.2.
[relation] the actual relative affine space of rank n+1 over the actual polynomial projective scheme.
[status] construction [scope] this is the canonical scheme product with affine space over the common base. -/
abbrev Ambient := AffineSpace (Fin (n + 1)) (ProjectiveLineBundleData.Base n)

/-- [source] CLS2011 [locator] the first projection of P^n times C^(n+1).
[relation] the canonical relative affine-space projection.
[status] construction [scope] used for all restrictions of the incidence equations. -/
def projection : Ambient n ⟶ ProjectiveLineBundleData.Base n :=
  Ambient n ↘ ProjectiveLineBundleData.Base n

/-- [source] CLS2011 [locator] the chart x_j nonzero in the incidence variety.
[relation] the actual inverse image of the jth standard projective open.
[status] construction [scope] these opens cover the whole ambient scheme. -/
def chart (j : Fin (n + 1)) : (Ambient n).Opens :=
  projection n ⁻¹ᵁ ProjectiveLineBundleData.chart n j

/-- [source] CLS2011 [locator] x_j y_i=x_i y_j, on x_j nonzero.
[relation] the actual regular function y_i-(x_i/x_j)y_j on the corresponding ambient open.
[status] construction [scope] no homogeneous projective coordinate is treated as a global function. -/
def equation (j i : Fin (n + 1)) : Γ((chart n j).toScheme, ⊤) :=
  (chart n j).ι.appTop (AffineSpace.coord (ProjectiveLineBundleData.Base n) i) -
    (show Γ((chart n j).toScheme, ⊤) from
      AlgebraicVectorBundles.overlapCoefficient (ProjectiveLineBundleData.Base n)
      (projection n) (ProjectiveLineBundleData.chart n j)
      (ProjectiveLineBundleData.ratioOn n (ProjectiveLineBundleData.chart n j) i j le_rfl)) *
        (chart n j).ι.appTop (AffineSpace.coord (ProjectiveLineBundleData.Base n) j)

/-- [source] CLS2011 [locator] the incidence equations in Example 7.3.2 and Exercise 7.3.2(c).
[relation] every original chart equation pulls back to zero on the inverse-image open of a testing scheme.
[status] definition [scope] tests all scheme points and nilpotents through actual ring maps, not only complex point coordinates. -/
def Satisfies {S : Scheme} (f : S ⟶ Ambient n) : Prop :=
  ∀ j i, (morphismRestrict f (chart n j)).appTop (equation n j i) = 0

/-- [source] CLS2011 [locator] V is the subvariety x_i y_j=x_j y_i, Example 7.3.2.
[relation] a closed immersion represents exactly the specified incidence equations by unique factorization for every testing scheme.
[status] definition [scope] this fixes the full closed-subscheme structure, rather than just a set-theoretic image. -/
def Represents {V : Scheme} (e : V ⟶ Ambient n) : Prop :=
  IsClosedImmersion e ∧ ∀ (S : Scheme) (f : S ⟶ Ambient n),
    Satisfies n f ↔ ∃! g : S ⟶ V, g ≫ e = f

/-- [source] CLS2011 [locator] the tautological line in Example 6.0.19.
[relation] the actual ambient map associated with a base morphism and its specified coordinate functions.
[status] construction [scope] its coordinates are constrained by the original regular sections. -/
def map {V : Scheme} (p : V ⟶ ProjectiveLineBundleData.Base n)
    (y : Fin (n + 1) → Γ(V, ⊤)) : V ⟶ Ambient n := AffineSpace.homOfVector p y

/-- [source] CLS2011 [locator] the incidence embedding over P^n.
[relation] the constructed map preserves its original projective projection.
[status] proved [scope] equality of actual scheme morphisms. -/
theorem map_projection {V : Scheme} (p : V ⟶ ProjectiveLineBundleData.Base n)
    (y : Fin (n + 1) → Γ(V, ⊤)) : map n p y ≫ projection n = p := by
  simp [map, projection]

/-- [source] CLS2011 [locator] the affine coordinates of the incidence embedding.
[relation] pullback of every ambient y_i is the original section y_i.
[status] proved [scope] no point-only comparison. -/
theorem map_coordinate {V : Scheme} (p : V ⟶ ProjectiveLineBundleData.Base n)
    (y : Fin (n + 1) → Γ(V, ⊤)) (i : Fin (n + 1)) :
    (map n p y).appTop (AffineSpace.coord (ProjectiveLineBundleData.Base n) i) = y i := by
  simp [map]

end Toric.FullBook.TautologicalIncidence
