module

public import Toric.FullBook.CartierLineCones
public import Toric.FullBook.FanMorphisms

/-! # The fan Sigma times D and its prescribed toric projection -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.CartierLineFan

open FanoMirrorStatements PolytopeSupportStatements FanSchemeStatements ConeMorphismStatements

variable {n : ℕ} (baseFan : FiniteRationalFan n) (R : RayEnumeration baseFan)
variable (a : DivisorCoefficients R) (d : LocalCartierData baseFan R a)

/-- [source] CLS2011 [locator] Sigma times D preceding Proposition 7.3.1.
[relation] an actual finite rational fan whose cones are precisely all faces of the constructed epigraph cones.
[status] structure definition [scope] the displayed cone set is fixed; existence is a separate theorem target. -/
structure Data where
  fan : FiniteRationalFan (n + 1)
  cones_iff : ∀ C : Cone (n + 1), C ∈ fan.cones ↔
    ∃ σ : ConeIndex baseFan, C.IsFaceOf (CartierLineCones.cone σ.val (d.linearPart σ))

/-- [source] CLS2011 [locator] the fan assertion before Proposition 7.3.1.
[relation] the exact collection of epigraph-cone faces gives a finite rational strongly convex fan.
[status] statement; unproved [scope] retains the actual original Cartier data, including lower-dimensional cones. -/
def existenceStatement : Prop := Nonempty (Data baseFan R a d)

variable (A : Data baseFan R a d)

/-- [source] CLS2011 [locator] tilde sigma as a cone of Sigma times D.
[relation] the original epigraph cone, with its actual fan membership.
[status] construction [scope] membership follows because every cone is a face of itself. -/
def liftedIndex (σ : ConeIndex baseFan) : ConeIndex A.fan :=
  ⟨CartierLineCones.cone σ.val (d.linearPart σ),
    (A.cones_iff _).mpr ⟨σ, PointedCone.IsFaceOf.rfl⟩⟩

/-- [source] CLS2011 [locator] projection-compatible source cone in section 7.3.
[relation] choose a base cone whose epigraph contains the specified total-space cone as a face.
[status] construction [scope] only the fixed face description of the fan is used. -/
def sourceCone (τ : ConeIndex A.fan) : ConeIndex baseFan :=
  Classical.choose ((A.cones_iff τ.val).mp τ.property)

/-- [source] CLS2011 [locator] faces of tilde sigma in the construction of Sigma times D.
[relation] the chosen original epigraph really contains the total-space cone as a face.
[status] proved [scope] no compatibility or monotonicity of cone choices is silently assumed. -/
theorem sourceFace (τ : ConeIndex A.fan) :
    τ.val.IsFaceOf (CartierLineCones.cone (sourceCone baseFan R a d A τ).val
      (d.linearPart (sourceCone baseFan R a d A τ))) :=
  Classical.choose_spec ((A.cones_iff τ.val).mp τ.property)

/-- [source] CLS2011 [locator] N times Z to N is compatible with Sigma times D and Sigma.
[relation] the actual integral coordinate projection preserves every chosen source cone.
[status] proved construction [scope] this supplies the concrete chart choice for the global fan morphism. -/
def projectionChoice : FanMorphisms.Choice A.fan baseFan ExtendedLattice.projection where
  cone := sourceCone baseFan R a d A
  preserves τ x hx := CartierLineCones.projection_preserves _ _ x
    ((sourceFace baseFan R a d A τ).le hx)

variable (hB : HasColimit (chartDiagram ℂ baseFan))
variable (hp : FanMorphisms.ChartsCompatible A.fan baseFan ExtendedLattice.projection
  (projectionChoice baseFan R a d A) hB)
variable (hT : HasColimit (chartDiagram ℂ A.fan))

/-- [source] CLS2011 [locator] pi:X_(Sigma times D) to X_Sigma before Proposition 7.3.1.
[relation] the actual scheme morphism descended from the fixed integral coordinate projection.
[status] construction [scope] colimits and the independently stated chart compatibility remain explicit. -/
def projection : gluedFanScheme ℂ A.fan hT ⟶ gluedFanScheme ℂ baseFan hB :=
  FanMorphisms.morphism A.fan baseFan ExtendedLattice.projection
    (projectionChoice baseFan R a d A) hB hp hT

/-- [source] CLS2011 [locator] the local bundle projection over U_sigma.
[relation] on every original epigraph chart the global map is the prescribed affine coordinate projection.
[status] statement; unproved [scope] this fixes the target chart even if the auxiliary fan morphism chose another containing cone. -/
def chartFormulaStatement : Prop := ∀ σ : ConeIndex baseFan,
  chartInclusion ℂ A.fan hT (liftedIndex baseFan R a d A σ) ≫
      projection baseFan R a d A hB hp hT =
    coneSchemeMorphism ℂ ExtendedLattice.projection
      (A.fan.rational _ (liftedIndex baseFan R a d A σ).property)
      (baseFan.rational σ.val σ.property)
      (CartierLineCones.projection_preserves σ.val (d.linearPart σ)) ≫
        chartInclusion ℂ baseFan hB σ

/-- [source] CLS2011 [locator] the support of Sigma times D in section 7.3.
[relation] the actual fan support is the full region above the original Cartier support function.
[status] statement; unproved [scope] the support function is evaluated on its genuine domain subtype. -/
def supportStatement : Prop := fanSupport A.fan =
  {x | ∃ hx : ExtendedLattice.base x ∈ fanSupport baseFan,
    chosenSupportFunction d ⟨ExtendedLattice.base x, hx⟩ ≤ ExtendedLattice.height x}

/-- [source] CLS2011 [locator] the kernel fan in the proof of Proposition 7.3.1.
[relation] the cones mapping to zero are exactly the zero cone and the positive vertical ray.
[status] statement; unproved [scope] the positive vertical ray is the explicit zero-base epigraph cone. -/
def kernelFanStatement : Prop := ∀ C : Cone (n + 1),
  (C ∈ A.fan.cones ∧ ∀ x ∈ C, ExtendedLattice.base x = 0) ↔
    C = ⊥ ∨ C = CartierLineCones.cone (⊥ : Cone n) 0

/-- [source] CLS2011 [locator] the fan and toric morphism preceding Proposition 7.3.1.
[relation] the specified fan, fan colimits and compatible projection exist, with the original chart formulas.
[status] statement; unproved [scope] the required geometric inputs are conclusions of this formulation. -/
def fullExistenceStatement : Prop :=
  ∃ (A : Data baseFan R a d) (hB : HasColimit (chartDiagram ℂ baseFan))
    (hp : FanMorphisms.ChartsCompatible A.fan baseFan ExtendedLattice.projection
      (projectionChoice baseFan R a d A) hB)
    (hT : HasColimit (chartDiagram ℂ A.fan)),
    chartFormulaStatement baseFan R a d A hB hp hT ∧
      supportStatement baseFan R a d A ∧ kernelFanStatement baseFan R a d A

end Toric.FullBook.CartierLineFan
