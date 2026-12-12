module

public import Toric.FullBook.FanMorphisms
public import Toric.ToricCartierStatements

/-! # The inverse-image fan over a target affine chart -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.FanInverseImages

open FanoMirrorStatements ConeMorphismStatements FanSchemeStatements PolytopeSupportStatements

variable {n m : ℕ} (source : FiniteRationalFan n) (target : FiniteRationalFan m)
variable (f : Lattice n →+ Lattice m)

/-- [source] CLS2011 [locator] Sigma_(sigma') in the proof of Theorem 7.2.11.
[relation] the actual subfan of source cones whose images lie in the specified target cone.
[status] construction [scope] face closure and all fan axioms are proved from the original fan. -/
def subfan (τ : ConeIndex target) : FiniteRationalFan n := by
  classical
  refine {
    cones := source.cones.filter (fun σ => PreservesCone f σ τ.val)
    zero_mem := ?_
    rational := ?_
    stronglyConvex := ?_
    face_closed := ?_
    intersection_face := ?_ }
  · apply Finset.mem_filter.mpr
    refine ⟨source.zero_mem, ?_⟩
    intro x hx
    have hx0 : x = 0 := by simpa using hx
    subst x
    simpa using τ.val.zero_mem
  · intro σ hσ
    exact source.rational σ (Finset.mem_filter.mp hσ).1
  · intro σ hσ
    exact source.stronglyConvex σ (Finset.mem_filter.mp hσ).1
  · intro σ hσ F hF
    obtain ⟨hσ, hp⟩ := Finset.mem_filter.mp hσ
    exact Finset.mem_filter.mpr ⟨source.face_closed σ hσ F hF,
      fun x hx => hp x (hF.le hx)⟩
  · intro σ hσ δ hδ
    exact source.intersection_face σ (Finset.mem_filter.mp hσ).1 δ (Finset.mem_filter.mp hδ).1

/-- [source] CLS2011 [locator] membership in Sigma_(sigma'), Theorem 7.2.11.
[relation] subfan membership is exactly original membership plus the full real cone-image condition.
[status] proved [scope] no condition only on selected generators is substituted. -/
theorem mem_subfan (τ : ConeIndex target) (σ : Cone n) :
    σ ∈ (subfan source target f τ).cones ↔ σ ∈ source.cones ∧ PreservesCone f σ τ.val := by
  classical
  exact Finset.mem_filter

/-- [source] CLS2011 [locator] the inclusion of the inverse-image fan in Sigma.
[relation] retain the original cone and its actual source-fan membership.
[status] construction [scope] the lattice is unchanged. -/
def sourceIndex (τ : ConeIndex target) (σ : ConeIndex (subfan source target f τ)) : ConeIndex source :=
  ⟨σ.val, ((mem_subfan source target f τ σ.val).mp σ.property).1⟩

/-- [source] CLS2011 [locator] phi_(sigma') in the proof of Theorem 7.2.11.
[relation] the inverse-image subfan maps cone-wise into the one specified affine target cone.
[status] proved [scope] follows from the defining filter. -/
theorem affineCompatible (τ : ConeIndex target) :
    FanAffineMorphisms.Compatible (subfan source target f τ) τ.val f :=
  fun σ => ((mem_subfan source target f τ σ.val).mp σ.property).2

/-- [source] CLS2011 [locator] supports of the inverse-image fan in Theorem 7.2.11.
[relation] the subfan support is the intersection of the source support with the inverse image of the target cone.
[status] statement; unproved [scope] compatibility of the full lattice map with the two fans is required. -/
def supportStatement (τ : ConeIndex target) : Prop := FanMorphisms.Compatible source target f →
  fanSupport (subfan source target f τ) =
    fanSupport source ∩ (realExtension f) ⁻¹' (τ.val : Set (RealSpace m))

variable (hX : HasColimit (chartDiagram ℂ source))

/-- [source] CLS2011 [locator] the open inclusion of the inverse-image toric variety.
[relation] source chart inclusions form an actual cocone for the subfan.
[status] construction [scope] its colimit gives the specified scheme inclusion below. -/
def inclusionCocone (τ : ConeIndex target) : Cocone (chartDiagram ℂ (subfan source target f τ)) := by
  letI := hX
  exact {
    pt := gluedFanScheme ℂ source hX
    ι.app σ := chartInclusion ℂ source hX (sourceIndex source target f τ σ)
    ι.naturality := by
      intro σ δ i
      change (chartDiagram ℂ source).map
          (homOfLE (show sourceIndex source target f τ σ ≤ sourceIndex source target f τ δ from leOfHom i)) ≫
        colimit.ι (chartDiagram ℂ source) (sourceIndex source target f τ δ) =
          colimit.ι (chartDiagram ℂ source) (sourceIndex source target f τ σ) ≫ 𝟙 _
      simp }

/-- [source] CLS2011 [locator] inclusion of X_(Sigma_(sigma')) into X_Sigma.
[relation] the actual colimit map induced by original cone-chart inclusions.
[status] construction [scope] openness and inverse-image comparison remain separate geometric targets. -/
def inclusion (τ : ConeIndex target) (hU : HasColimit (chartDiagram ℂ (subfan source target f τ))) :
    gluedFanScheme ℂ (subfan source target f τ) hU ⟶ gluedFanScheme ℂ source hX :=
  letI := hU
  colimit.desc (chartDiagram ℂ (subfan source target f τ)) (inclusionCocone source target f hX τ)

/-- [source] CLS2011 [locator] local toric morphism phi_(sigma'), Theorem 7.2.11.
[relation] the actual lattice-induced morphism from the subfan to the target cone chart.
[status] construction [scope] reuses the previously constructed affine-target morphism. -/
def localMorphism (τ : ConeIndex target)
    (hU : HasColimit (chartDiagram ℂ (subfan source target f τ))) :
    gluedFanScheme ℂ (subfan source target f τ) hU ⟶ coneScheme ℂ (target.rational τ.val τ.property) :=
  FanAffineMorphisms.morphism (subfan source target f τ) τ.val (target.rational τ.val τ.property)
    f (affineCompatible source target f τ) hU

variable (P : FanMorphisms.Choice source target f) (hY : HasColimit (chartDiagram ℂ target))
variable (hP : FanMorphisms.ChartsCompatible source target f P hY)
variable (hoY : chartOpenImmersionStatement ℂ target hY)

/-- [source] CLS2011 [locator] target affine open U_(sigma') in Theorem 7.2.11.
[relation] the actual image open of the fixed target chart inclusion.
[status] construction [scope] uses the separately stated chart openness proof. -/
def targetOpen (τ : ConeIndex target) : (gluedFanScheme ℂ target hY).Opens :=
  ToricCartierStatements.chartOpen ℂ target hY hoY τ

/-- [source] CLS2011 [locator] the inverse-image diagram in the proof of Theorem 7.2.11.
[relation] the subfan scheme is identified with the actual inverse-image open, preserving both specified arrows.
[status] structure definition [scope] the isomorphism is constrained by original chart inclusions and the lattice-induced local morphism. -/
structure Comparison (τ : ConeIndex target)
    (hU : HasColimit (chartDiagram ℂ (subfan source target f τ))) where
  iso : gluedFanScheme ℂ (subfan source target f τ) hU ≅
    ((FanMorphisms.morphism source target f P hY hP hX) ⁻¹ᵁ targetOpen target hY hoY τ).toScheme
  source_triangle : iso.hom ≫
      ((FanMorphisms.morphism source target f P hY hP hX) ⁻¹ᵁ targetOpen target hY hoY τ).ι =
    inclusion source target f hX τ hU
  target_triangle : iso.hom ≫
      (FanMorphisms.morphism source target f P hY hP hX) ∣_ targetOpen target hY hoY τ ≫
        (targetOpen target hY hoY τ).ι =
    localMorphism source target f τ hU ≫ chartInclusion ℂ target hY τ

/-- [source] CLS2011 [locator] inverse-image toric variety in Theorem 7.2.11.
[relation] all target affine-chart inverse images have the specified subfan scheme model.
[status] statement; unproved [scope] includes subfan-colimit existence and the commuting diagram. -/
def comparisonStatement : Prop := ∀ τ : ConeIndex target,
  ∃ hU : HasColimit (chartDiagram ℂ (subfan source target f τ)),
    Nonempty (Comparison source target f hX P hY hP hoY τ hU)

end Toric.FullBook.FanInverseImages
