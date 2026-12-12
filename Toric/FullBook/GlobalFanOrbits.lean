module

public import Toric.FullBook.ComplexFanPoints

/-! # The FIXED original global torus action and cone-to-orbit map -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements

namespace Toric.FullBook.GlobalFanOrbits

open ComplexFanPoints

variable {n : ℕ} (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram ℂ fan))
  (H : FanTorusAction.overBaseStatement fan h)

/-- [source] CLS2011 [locator] original complex-base torus action in3.2.6.
[relation] native geometric joint action implies base compatibility of the SAME fixed chartwise translations.
[status] proved conditional on actual geometry [scope] no classification, topology comparison or desired orbit identification assumed. -/
theorem overBase_of_geometry (G : ToricAmbientVarieties.Geometry fan h) :
    FanTorusAction.overBaseStatement fan h := by
  intro t
  let A := Classical.choice G.jointAction
  rw [← A.translation_eq t]
  exact TorusSchemeActions.translation_over (gluedStructureMap ℂ fan h) A.joint t

/-- [source] CLS2011 [locator] ORIGINAL T_N action on X_Sigma in3.2.6.
[relation] composition with SAME canonical character-scaling colimit translation, on actual overC points.
[status] construction conditional on actual base compatibility [scope] H is only the fixed map's base law; every main statement concludes H. -/
def translate (t : Torus ℂ n) (p : Points fan h) : Points fan h :=
  ⟨p.val ≫ FanTorusAction.translation fan h t, by
    rw [Category.assoc, H]
    exact p.property⟩

/-- [source] CLS2011 [locator] identity law of the original action in3.2.6.
[relation] SAME native translation by one fixes every actual complex point.
[status] proved [scope] no orbit classification assumed. -/
theorem translate_one (p : Points fan h) : translate fan h H 1 p = p := by
  apply Subtype.ext
  simp [translate, FanTorusAction.translation_one]

/-- [source] CLS2011 [locator] group law of the original action in3.2.6.
[relation] actual complex-point translations obey multiplication of the SAME original torus.
[status] proved [scope] original torus is commutative, fixing the order of composition. -/
theorem translate_mul (t u : Torus ℂ n) (p : Points fan h) :
    translate fan h H (t*u) p = translate fan h H t (translate fan h H u p) := by
  apply Subtype.ext
  simp only [translate, Category.assoc, FanTorusAction.translation_mul]
  rw [mul_comm]

/-- [source] CLS2011 [locator] torus ACTION, not an arbitrary equivalence relation, in3.2.6.
[relation] actual group action from the specified native translations and proved laws.
[status] construction [scope] no replacement action map or desired orbits supplied. -/
@[instance_reducible] def pointAction : MulAction (Torus ℂ n) (Points fan h) where
  smul := translate fan h H
  one_smul := translate_one fan h H
  mul_smul := translate_mul fan h H

/-- [source] CLS2011 [locator] ALL T_N-orbits in3.2.6(a).
[relation] literal range of the original torus action on a specified actual complex point.
[status] construction [scope] no nonvanishing criterion or freely assigned cone label defines the orbit. -/
def orbit (p : Points fan h) : Set (Points fan h) := Set.range (fun t => translate fan h H t p)

/-- [source] CLS2011 [locator] original gamma_sigma and O(sigma),3.2.2/5/6.
[relation] SAME original zero/one semigroup point in its original affine chart.
[status] construction [scope] this is a complex point, not the generic monomial-kernel prime. -/
def distinguished (σ : ConeIndex fan) : Points fan h :=
  chartPoint fan h σ (OrbitConeStatements.orbitDistinguishedPoint ℂ
    (C := σ.val) (F := σ.val) le_rfl)

/-- [source] CLS2011 [locator] O(sigma) in3.2.6(a)-(d).
[relation] ACTUAL global original-torus orbit of the specified original distinguished point.
[status] construction [scope] all global orbits and chart sets remain independently specified. -/
def coneOrbitSet (σ : ConeIndex fan) : Set (Points fan h) := orbit fan h H (distinguished fan h σ)

/-- [source] CLS2011 [locator] right-hand source set of the correspondence in3.2.6(a).
[relation] ALL actual orbits of ALL original complex points.
[status] definition [scope] not only the orbits already indexed by cones. -/
abbrev Orbits := {O : Set (Points fan h) // ∃ p : Points fan h, O = orbit fan h H p}

/-- [source] CLS2011 [locator] SPECIFIED sigma -> O(sigma) in3.2.6(a).
[relation] actual original cone-to-actual-orbit map, before any bijectivity proof.
[status] construction [scope] an arbitrary equinumerosity is not substituted. -/
def coneToOrbit (σ : ConeIndex fan) : Orbits fan h H :=
  ⟨coneOrbitSet fan h H σ, ⟨distinguished fan h σ, rfl⟩⟩

/-- [source] CLS2011 [locator] actual inverse correspondence in3.2.6(a).
[relation] equivalence made from THIS cone-to-orbit map and its bijectivity.
[status] construction conditional on actual bijection [scope] the bijection proof is an OUTPUT of every main target. -/
def correspondence (hb : Function.Bijective (coneToOrbit fan h H)) :
    ConeIndex fan ≃ Orbits fan h H := Equiv.ofBijective (coneToOrbit fan h H) hb

/-- [source] CLS2011 [locator] prescribed forward correspondence in3.2.6(a).
[relation] constructed equivalence sends EVERY original cone to its SAME actual original orbit.
[status] proved [scope] conditional on actual bijection only. -/
@[simp] theorem correspondence_apply (hb : Function.Bijective (coneToOrbit fan h H)) (σ : ConeIndex fan) :
    correspondence fan h H hb σ = coneToOrbit fan h H σ := rfl

/-- [source] CLS2011 [locator] O(sigma) isomorphic to Hom(M(sigma),C-star),3.2.6(a).
[relation] original zero-extension character point followed by SAME original affine chart.
[status] construction [scope] fixed BEFORE injection/range or equivariance is known. -/
def characterParameter (σ : ConeIndex fan) (χ : QuotientTensorTorus.Characters σ.val) : Points fan h :=
  chartPoint fan h σ (ConeOrbitTensorIdentification.parameter σ.val χ)

/-- [source] CLS2011 [locator] actual character parametrization in3.2.6(a).
[relation] equivalence uses THIS original character parameter and the SAME underlying actual orbit points.
[status] construction conditional on specified injection/range [scope] both proofs are main OUTPUTS, never source hypotheses of the book theorem. -/
def characterOrbitEquiv (σ : ConeIndex fan) (hi : Function.Injective (characterParameter fan h σ))
    (hr : Set.range (characterParameter fan h σ) = coneOrbitSet fan h H σ) :
    QuotientTensorTorus.Characters σ.val ≃ coneOrbitSet fan h H σ :=
  (Equiv.ofInjective (characterParameter fan h σ) hi).trans {
    toFun p := ⟨p.val, hr ▸ p.property⟩
    invFun p := ⟨p.val, hr.symm ▸ p.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }

/-- [source] CLS2011 [locator] original point map of3.2.6(a).
[relation] EVERY character under the constructed actual orbit equivalence is its prescribed original chart point.
[status] proved [scope] conditional equivalence has no free relabeling. -/
@[simp] theorem characterOrbitEquiv_apply (σ : ConeIndex fan)
    (hi : Function.Injective (characterParameter fan h σ))
    (hr : Set.range (characterParameter fan h σ) = coneOrbitSet fan h H σ)
    (χ : QuotientTensorTorus.Characters σ.val) :
    (characterOrbitEquiv fan h H σ hi hr χ).val = characterParameter fan h σ χ := rfl

/-- [source] CLS2011 [locator] FULL3.2.6(a), fixed forward bijection and original character parameters.
[relation] ALL actual global torus orbits correspond to original cones; all actual points have a UNIQUE cone orbit.
[status] statement; unproved [scope] bijectivity, all point/range identifications and the conditional inverse equivalence witness are OUTPUTS. -/
def classificationStatement : Prop :=
  (∃ hb : Function.Bijective (coneToOrbit fan h H),
    ∀ σ : ConeIndex fan, correspondence fan h H hb σ = coneToOrbit fan h H σ) ∧
  (∀ p : Points fan h, ∃! σ : ConeIndex fan, p ∈ coneOrbitSet fan h H σ) ∧
  ∀ σ : ConeIndex fan, Function.Injective (characterParameter fan h σ) ∧
    Set.range (characterParameter fan h σ) = coneOrbitSet fan h H σ

/-- [source] CLS2011 [locator] FULL3.2.6(c), the ORIGINAL affine open is the union of its face orbits.
[relation] actual original chart range and literal union over original native faces, plus chart-invariance of EVERY actual orbit.
[status] statement; unproved [scope] all original cones included; no completeness, projectivity or polytope assumption. -/
def chartUnionStatement : Prop :=
  (∀ σ : ConeIndex fan, chartImage fan h σ =
    {p | ∃ τ : ConeIndex fan, Toric.CLS.Chapter01.Cones.IsFace τ.val σ.val ∧
      p ∈ coneOrbitSet fan h H τ}) ∧
  ∀ (O : Orbits fan h H) (σ : ConeIndex fan),
    (O.val ∩ chartImage fan h σ).Nonempty → O.val ⊆ chartImage fan h σ

/-- [source] CLS2011 [locator] fixed original action and FULL3.2.6(a),(c).
[relation] actual colimit, geometry/base-action compatibility/topologies and all required original classification and affine unions.
[status] statement; unproved [scope] existence and desired comparisons are conclusions; H is NOT assumed by the main statement. -/
def originalInputStatement : Prop := ∃ (h : HasColimit (chartDiagram ℂ fan))
    (H : FanTorusAction.overBaseStatement fan h),
  ToricAmbientVarieties.Geometry fan h ∧ ComplexFanPoints.chartComparisonStatement fan h ∧
    ComplexFanPoints.finiteCoordinateComparisonStatement fan ∧
    classificationStatement fan h H ∧ chartUnionStatement fan h H

end Toric.FullBook.GlobalFanOrbits
