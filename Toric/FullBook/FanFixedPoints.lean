module

public import Toric.FullBook.FanTorusAction
public import Toric.FullBook.ToricPositivity

/-! # Literal complex torus-fixed points of a fan scheme -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.FanFixedPoints

open FanoMirrorStatements FanSchemeStatements PolytopeSupportStatements

variable {n : ℕ} (fan : FiniteRationalFan n) (hX : HasColimit (chartDiagram ℂ fan))

/-- [source] CLS2011 [locator] torus fixed points in Proposition 7.2.9.
[relation] actual complex-valued points over the specified complex structure.
[status] construction [scope] a morphism Spec(C) to X over Spec(C), not an arbitrary scheme prime. -/
abbrev ComplexPoint := {p : Spec (CommRingCat.of ℂ) ⟶ gluedFanScheme ℂ fan hX //
  p ≫ gluedStructureMap ℂ fan hX = 𝟙 _}

/-- [source] CLS2011 [locator] definition of semiprojective before Proposition 7.2.9.
[relation] the specified complex point is unchanged by every actual global torus translation.
[status] definition [scope] uses the constructed character action, not the equivalent full-cone condition. -/
def IsFixed (p : ComplexPoint fan hX) : Prop := ∀ t : Torus ℂ n,
  p.val ≫ FanTorusAction.translation fan hX t = p.val

/-- [source] CLS2011 [locator] definition of semiprojective before Proposition 7.2.9.
[relation] existence of a literal complex torus-fixed point.
[status] definition [scope] no fan-dimension criterion is included in this definition. -/
def HasFixedPoint : Prop := ∃ p : ComplexPoint fan hX, IsFixed fan hX p

/-- [source] CLS2011 [locator] Orbit-Cone Correspondence used in the proof of Proposition 7.2.9.
[relation] a torus-fixed point exists iff the fan has a full-dimensional cone.
[status] statement; unproved [scope] the left side is the independent scheme-point/action definition. -/
def fullConeStatement : Prop := HasFixedPoint fan hX ↔
  ∃ σ : ConeIndex fan, ConeFaceStatements.coneDimension σ.val = n

/-- [source] CLS2011 [locator] full-dimensional support in the proof of Proposition 7.2.9.
[relation] a fixed point exists iff the actual finite union of cones has nonempty real interior.
[status] statement; unproved [scope] a mere full linear span would be insufficient without convexity. -/
def supportInteriorStatement : Prop :=
  HasFixedPoint fan hX ↔ (interior (fanSupport fan)).Nonempty

/-- [source] CLS2011 [locator] convex full support in Proposition 7.2.9.
[relation] on a convex support the fixed-point criterion equals full-dimensional convex support.
[status] statement; unproved [scope] convexity is explicit, so scattered lower-dimensional cones are not misclassified. -/
def convexSupportStatement : Prop := Convex ℝ (fanSupport fan) →
  (HasFixedPoint fan hX ↔ ToricPositivity.ConvexFullSupport fan)

end Toric.FullBook.FanFixedPoints
