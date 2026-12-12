module

public import Toric.FullBook.ProjectiveBundleCones
public import Toric.FullBook.FanMorphisms

/-! # The specified fan Sigma_E and its toric bundle projection -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.ProjectiveBundleFan

open FanoMirrorStatements FanSchemeStatements PolytopeSupportStatements ConeMorphismStatements

variable {n r : ℕ} (baseFan : FiniteRationalFan n) (R : RayEnumeration baseFan)
variable (a : Fin (r + 1) → DivisorCoefficients R)

/-- [source] CLS2011 [locator] Sigma_E in Proposition 7.3.3.
[relation] an actual finite rational fan whose cones are exactly all faces of the prescribed sigma_i.
[status] structure definition [scope] no unrelated fan or unverified coordinate quotient is substituted. -/
structure Data where
  fan : FiniteRationalFan (n + r)
  cones_iff : ∀ C : Cone (n + r), C ∈ fan.cones ↔
    ∃ (σ : ConeIndex baseFan) (i : Fin (r + 1)),
      C.IsFaceOf (ProjectiveBundleCones.cone baseFan R a σ i)

/-- [source] CLS2011 [locator] fan existence in Proposition 7.3.3.
[relation] Cartier input gives the exact rational strongly convex projective-bundle fan.
[status] statement; unproved [scope] all original divisors must admit the specified integral local data. -/
def existenceStatement (_d : ∀ i, LocalCartierData baseFan R (a i)) : Prop :=
  Nonempty (Data baseFan R a)

variable (A : Data baseFan R a)

/-- [source] CLS2011 [locator] the original sigma_i charts of Sigma_E.
[relation] each prescribed generator cone with its actual fan membership.
[status] construction [scope] membership follows from the defining face condition. -/
def liftedIndex (σ : ConeIndex baseFan) (i : Fin (r + 1)) : ConeIndex A.fan :=
  ⟨ProjectiveBundleCones.cone baseFan R a σ i, (A.cones_iff _).mpr ⟨σ, i, PointedCone.IsFaceOf.rfl⟩⟩

/-- [source] CLS2011 [locator] projection of Sigma_E to Sigma in the proof of 7.3.3.
[relation] select the original base cone witnessing the specified face containment.
[status] construction [scope] all choices remain tied to the explicit sigma_i cones. -/
def sourceCone (τ : ConeIndex A.fan) : ConeIndex baseFan :=
  Classical.choose ((A.cones_iff τ.val).mp τ.property)

/-- [source] CLS2011 [locator] the fiber chart index in the projective-bundle fan.
[relation] select the original omitted fiber ray accompanying the base-cone witness.
[status] construction [scope] this is a finite coordinate index, not an arbitrary cone label. -/
def sourceChart (τ : ConeIndex A.fan) : Fin (r + 1) :=
  Classical.choose (Classical.choose_spec ((A.cones_iff τ.val).mp τ.property))

/-- [source] CLS2011 [locator] face containment in the fan Sigma_E.
[relation] the chosen cone and chart really contain the original cone as a face.
[status] proved [scope] exact witness of the fixed face description. -/
theorem sourceFace (τ : ConeIndex A.fan) : τ.val.IsFaceOf
    (ProjectiveBundleCones.cone baseFan R a (sourceCone baseFan R a A τ) (sourceChart baseFan R a A τ)) :=
  Classical.choose_spec (Classical.choose_spec ((A.cones_iff τ.val).mp τ.property))

/-- [source] CLS2011 [locator] compatibility of the projective-bundle lattice projection.
[relation] the actual base projection preserves every chosen total-space cone.
[status] proved construction [scope] uses preservation on the full generator cone and the proved face inclusion. -/
def projectionChoice : FanMorphisms.Choice A.fan baseFan (BlockLattice.projection (r := r)) where
  cone := sourceCone baseFan R a A
  preserves τ x hx := ProjectiveBundleCones.projection_preserves baseFan R a _ _ x
    ((sourceFace baseFan R a A τ).le hx)

variable (hB : HasColimit (chartDiagram ℂ baseFan))
variable (hp : FanMorphisms.ChartsCompatible A.fan baseFan BlockLattice.projection
  (projectionChoice baseFan R a A) hB)
variable (hT : HasColimit (chartDiagram ℂ A.fan))

/-- [source] CLS2011 [locator] X_E to X_Sigma in Proposition 7.3.3.
[relation] the actual global toric morphism induced by the integral base projection.
[status] construction [scope] chart compatibility is an explicit geometric input, separately concluded below. -/
def projection : gluedFanScheme ℂ A.fan hT ⟶ gluedFanScheme ℂ baseFan hB :=
  FanMorphisms.morphism A.fan baseFan BlockLattice.projection
    (projectionChoice baseFan R a A) hB hp hT

/-- [source] CLS2011 [locator] the projective bundle projection on each original sigma_i chart.
[relation] the global projection has the prescribed lattice-induced affine restriction.
[status] statement; unproved [scope] the base chart is the original sigma, independently of auxiliary choices. -/
def chartFormulaStatement : Prop := ∀ (σ : ConeIndex baseFan) (i : Fin (r + 1)),
  chartInclusion ℂ A.fan hT (liftedIndex baseFan R a A σ i) ≫ projection baseFan R a A hB hp hT =
    coneSchemeMorphism ℂ BlockLattice.projection
      (A.fan.rational _ (liftedIndex baseFan R a A σ i).property)
      (baseFan.rational σ.val σ.property)
      (ProjectiveBundleCones.projection_preserves baseFan R a σ i) ≫ chartInclusion ℂ baseFan hB σ

/-- [source] CLS2011 [locator] the full fan construction in Proposition 7.3.3.
[relation] the specified fan, colimits and projection compatibility exist with all original chart formulas.
[status] statement; unproved [scope] original Cartier data are inputs; the geometric witnesses are conclusions. -/
def fullExistenceStatement (_d : ∀ i, LocalCartierData baseFan R (a i)) : Prop :=
  ∃ (A : Data baseFan R a) (hB : HasColimit (chartDiagram ℂ baseFan))
    (hp : FanMorphisms.ChartsCompatible A.fan baseFan BlockLattice.projection
      (projectionChoice baseFan R a A) hB) (hT : HasColimit (chartDiagram ℂ A.fan)),
    chartFormulaStatement baseFan R a A hB hp hT

end Toric.FullBook.ProjectiveBundleFan
