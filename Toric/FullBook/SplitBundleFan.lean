module

public import Toric.FullBook.SplitBundleCones
public import Toric.FullBook.FanMorphisms

/-! # The fan and projection of a split toric vector bundle -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.SplitBundleFan

open FanoMirrorStatements FanSchemeStatements PolytopeSupportStatements ConeMorphismStatements

variable {n r : ℕ} (baseFan : FiniteRationalFan n) (R : RayEnumeration baseFan)
variable (a : Fin r → DivisorCoefficients R) (d : ∀ i, LocalCartierData baseFan R (a i))

/-- [source] CLS2011 [locator] the fan after (7.3.1), Exercise 7.3.3.
[relation] an actual finite rational fan with exactly the faces of the simultaneous epigraph cones.
[status] structure definition [scope] its geometric existence is stated separately. -/
structure Data where
  fan : FiniteRationalFan (n + r)
  cones_iff : ∀ C : Cone (n + r), C ∈ fan.cones ↔
    ∃ σ : ConeIndex baseFan, C.IsFaceOf (SplitBundleCones.cone σ.val (fun i => (d i).linearPart σ))

/-- [source] CLS2011 [locator] fan existence in Exercise 7.3.3.
[relation] the full specified collection of simultaneous epigraph faces forms a finite rational fan.
[status] statement; unproved [scope] for every finite-rank family of original integral Cartier data. -/
def existenceStatement : Prop := Nonempty (Data baseFan R a d)

variable (A : Data baseFan R a d)

/-- [source] CLS2011 [locator] the cones tilde sigma after (7.3.1).
[relation] each original epigraph cone with its actual total-fan membership.
[status] construction [scope] uses only the face description of the fan. -/
def liftedIndex (σ : ConeIndex baseFan) : ConeIndex A.fan :=
  ⟨SplitBundleCones.cone σ.val (fun i => (d i).linearPart σ),
    (A.cones_iff _).mpr ⟨σ, PointedCone.IsFaceOf.rfl⟩⟩

/-- [source] CLS2011 [locator] the toric projection after (7.3.1).
[relation] choose an original base cone whose epigraph has the given total-space cone as a face.
[status] construction [scope] no monotonicity of the choice is asserted. -/
def sourceCone (τ : ConeIndex A.fan) : ConeIndex baseFan :=
  Classical.choose ((A.cones_iff τ.val).mp τ.property)

/-- [source] CLS2011 [locator] the face collection defining the split bundle fan.
[relation] the chosen source cone satisfies the exact face condition.
[status] proved [scope] no arbitrary containing set substitutes for a cone face. -/
theorem sourceFace (τ : ConeIndex A.fan) :
    τ.val.IsFaceOf (SplitBundleCones.cone (sourceCone baseFan R a d A τ).val
      (fun i => (d i).linearPart (sourceCone baseFan R a d A τ))) :=
  Classical.choose_spec ((A.cones_iff τ.val).mp τ.property)

/-- [source] CLS2011 [locator] compatibility of N times Z^r to N with the two fans.
[relation] the fixed integral block projection preserves each chosen total-space cone.
[status] proved construction [scope] this is the specified lattice map underlying the bundle projection. -/
def projectionChoice : FanMorphisms.Choice A.fan baseFan (BlockLattice.projection (r := r)) where
  cone := sourceCone baseFan R a d A
  preserves τ x hx := SplitBundleCones.projection_preserves _ _ x
    ((sourceFace baseFan R a d A τ).le hx)

variable (hB : HasColimit (chartDiagram ℂ baseFan))
variable (hp : FanMorphisms.ChartsCompatible A.fan baseFan BlockLattice.projection
  (projectionChoice baseFan R a d A) hB)
variable (hT : HasColimit (chartDiagram ℂ A.fan))

/-- [source] CLS2011 [locator] the split vector-bundle morphism after (7.3.1).
[relation] the actual fan-scheme morphism induced by the integral block projection.
[status] construction [scope] the separate chart compatibility proof remains explicit. -/
def projection : gluedFanScheme ℂ A.fan hT ⟶ gluedFanScheme ℂ baseFan hB :=
  FanMorphisms.morphism A.fan baseFan BlockLattice.projection
    (projectionChoice baseFan R a d A) hB hp hT

/-- [source] CLS2011 [locator] affine bundle projections in Exercise 7.3.3.
[relation] the global morphism restricts to the original coordinate projection on every epigraph chart.
[status] statement; unproved [scope] the original base chart is fixed in the target. -/
def chartFormulaStatement : Prop := ∀ σ : ConeIndex baseFan,
  chartInclusion ℂ A.fan hT (liftedIndex baseFan R a d A σ) ≫
      projection baseFan R a d A hB hp hT =
    coneSchemeMorphism ℂ BlockLattice.projection
      (A.fan.rational _ (liftedIndex baseFan R a d A σ).property)
      (baseFan.rational σ.val σ.property)
      (SplitBundleCones.projection_preserves σ.val (fun i => (d i).linearPart σ)) ≫
        chartInclusion ℂ baseFan hB σ

/-- [source] CLS2011 [locator] the support of the split bundle fan after (7.3.1).
[relation] the actual fan support is the simultaneous epigraph of the same r original support functions.
[status] statement; unproved [scope] no component is discarded or replaced by an independent local function. -/
def supportStatement : Prop := fanSupport A.fan =
  {x | ∃ hx : BlockLattice.base x ∈ fanSupport baseFan,
    ∀ i, chosenSupportFunction (d i) ⟨BlockLattice.base x, hx⟩ ≤ BlockLattice.fiber x i}

/-- [source] CLS2011 [locator] the fiber fan for the split vector bundle, Exercise 7.3.3.
[relation] cones in the kernel of the projection are precisely all faces of the positive fiber orthant.
[status] statement; unproved [scope] keeps all orthant faces, not just zero and the maximal cone. -/
def kernelFanStatement : Prop := ∀ C : Cone (n + r),
  (C ∈ A.fan.cones ∧ ∀ x ∈ C, BlockLattice.base x = 0) ↔
    C.IsFaceOf (SplitBundleCones.cone (⊥ : Cone n) (fun _ : Fin r => 0))

/-- [source] CLS2011 [locator] fan and morphism construction in Exercise 7.3.3.
[relation] the prescribed fan and its actual scheme projection exist with the original chart, support and kernel formulas.
[status] statement; unproved [scope] geometric inputs are conclusions of the statement. -/
def fullExistenceStatement : Prop :=
  ∃ (A : Data baseFan R a d) (hB : HasColimit (chartDiagram ℂ baseFan))
    (hp : FanMorphisms.ChartsCompatible A.fan baseFan BlockLattice.projection
      (projectionChoice baseFan R a d A) hB)
    (hT : HasColimit (chartDiagram ℂ A.fan)),
    chartFormulaStatement baseFan R a d A hB hp hT ∧
      supportStatement baseFan R a d A ∧ kernelFanStatement baseFan R a d A

end Toric.FullBook.SplitBundleFan
