module

public import Toric.FullBook.FanAffineMorphisms
public import Toric.FullBook.FanTorusAction
public import Toric.ToricBoundaryStatements

/-! # Actual morphisms between two fan schemes

The lattice map fixes every affine chart homomorphism. A compatible choice
of target cones is explicit; gluing compatibility and independence of this
choice are separate geometric targets.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.FanMorphisms

open FanoMirrorStatements ConeMorphismStatements FanSchemeStatements PolytopeSupportStatements

variable {n m : ℕ} (source : FiniteRationalFan n) (target : FiniteRationalFan m)
variable (f : Lattice n →+ Lattice m)

/-- [source] CLS2011 [locator] Theorem 3.3.4; paragraph before Theorem 7.2.11.
[relation] the prescribed lattice map carries each source cone into some target cone.
[status] definition [scope] no scheme morphism is supplied as an input. -/
def Compatible : Prop := ∀ σ : ConeIndex source,
  ∃ τ : ConeIndex target, PreservesCone f σ.val τ.val

/-- [source] CLS2011 [locator] affine chart choices for a toric morphism.
[relation] an explicit target cone containing the image of each source cone.
[status] structure definition [scope] monotonicity of these choices is not assumed; geometric choice independence is stated below. -/
structure Choice where
  cone : ConeIndex source → ConeIndex target
  preserves : ∀ σ : ConeIndex source, PreservesCone f σ.val (cone σ).val

/-- [source] CLS2011 [locator] compatibility with fans before Theorem 7.2.11.
[relation] choose a target cone from the actual compatibility hypothesis.
[status] construction [scope] all subsequent chart maps use the same original lattice map. -/
def ofCompatible (hf : Compatible source target f) : Choice source target f where
  cone σ := Classical.choose (hf σ)
  preserves σ := Classical.choose_spec (hf σ)

variable (P : Choice source target f)
variable (hY : HasColimit (chartDiagram ℂ target))

/-- [source] CLS2011 [locator] Theorem 3.3.4, affine pieces of a toric morphism.
[relation] the specified lattice-transpose affine map followed by the actual target chart inclusion.
[status] construction [scope] no unrelated local map is permitted. -/
def chartMap (σ : ConeIndex source) : (chartDiagram ℂ source).obj σ ⟶
    gluedFanScheme ℂ target hY :=
  coneSchemeMorphism ℂ f (source.rational σ.val σ.property)
    (target.rational (P.cone σ).val (P.cone σ).property) (P.preserves σ) ≫
      chartInclusion ℂ target hY (P.cone σ)

/-- [source] CLS2011 [locator] gluing in Theorem 3.3.4.
[relation] the prescribed chart maps agree along every actual source face arrow.
[status] definition [scope] an explicit geometric condition, whose validity for all compatible choices is stated separately. -/
def ChartsCompatible : Prop := ∀ {σ τ : ConeIndex source} (i : σ ⟶ τ),
  (chartDiagram ℂ source).map i ≫ chartMap source target f P hY τ = chartMap source target f P hY σ

/-- [source] CLS2011 [locator] Theorem 3.3.4 and the gluing construction.
[relation] every compatible target-cone choice gives compatible local maps.
[status] statement; unproved [scope] overlaps and target-cone intersections must establish this property. -/
def chartCompatibilityStatement : Prop := ChartsCompatible source target f P hY

variable (hP : ChartsCompatible source target f P hY)

/-- [source] CLS2011 [locator] Theorem 3.3.4.
[relation] the actual cocone of prescribed affine chart maps.
[status] construction [scope] depends on the precise compatibility proposition, not a replacement morphism. -/
def cocone : Cocone (chartDiagram ℂ source) where
  pt := gluedFanScheme ℂ target hY
  ι.app σ := chartMap source target f P hY σ
  ι.naturality {σ τ} i := by simpa using hP i

variable (hX : HasColimit (chartDiagram ℂ source))

/-- [source] CLS2011 [locator] Theorems 3.3.4 and 7.2.11.
[relation] the actual colimit descent of the specified toric chart maps.
[status] construction [scope] fan-colimit existence and chart compatibility are explicit until their independent existence targets are proved. -/
def morphism : gluedFanScheme ℂ source hX ⟶ gluedFanScheme ℂ target hY :=
  letI := hX
  colimit.desc (chartDiagram ℂ source) (cocone source target f P hY hP)

/-- [source] CLS2011 [locator] affine-chart formula for the toric morphism.
[relation] the descended map has exactly the required restriction on every source chart.
[status] proved [scope] actual scheme-morphism equality. -/
theorem morphism_chart (σ : ConeIndex source) :
    chartInclusion ℂ source hX σ ≫ morphism source target f P hY hP hX =
      chartMap source target f P hY σ := by
  letI := hX
  exact colimit.ι_desc (cocone source target f P hY hP) σ

/-- [source] CLS2011 [locator] uniqueness in Theorem 3.3.4.
[relation] any morphism with all the prescribed chart restrictions equals the constructed morphism.
[status] proved [scope] does not assert existence of the compatibility proof. -/
theorem unique (g : gluedFanScheme ℂ source hX ⟶ gluedFanScheme ℂ target hY)
    (hg : ∀ σ : ConeIndex source, chartInclusion ℂ source hX σ ≫ g = chartMap source target f P hY σ) :
    g = morphism source target f P hY hP hX := by
  letI := hX
  apply colimit.hom_ext
  intro σ
  exact (hg σ).trans (morphism_chart source target f P hY hP hX σ).symm

/-- [source] CLS2011 [locator] independence of chart choices in Theorem 3.3.4.
[relation] every two compatible target-cone choices give the same actual morphism.
[status] statement; unproved [scope] this is geometric overlap independence, stronger than uniqueness for one chosen cocone. -/
def choiceIndependenceStatement : Prop := ∀ (Q : Choice source target f)
  (hQ : ChartsCompatible source target f Q hY),
    morphism source target f P hY hP hX = morphism source target f Q hY hQ hX

/-- [source] CLS2011 [locator] toric morphisms over the complex field.
[relation] the actual map commutes with the fixed complex structure maps.
[status] statement; unproved [scope] both structure maps are independent chart descents. -/
def overBaseStatement : Prop :=
  morphism source target f P hY hP hX ≫ gluedStructureMap ℂ target hY =
    gluedStructureMap ℂ source hX

/-- [source] CLS2011 [locator] Theorem 3.3.4(a), restriction to the dense torus.
[relation] the actual fan morphism restricts to the Laurent spectrum map of the transpose of the same lattice homomorphism.
[status] statement; unproved [scope] uses the already constructed source and target torus inclusions. -/
def torusRestrictionStatement : Prop :=
  ToricBoundaryStatements.fanTorusInclusion ℂ source hX ≫ morphism source target f P hY hP hX =
    torusSchemeMorphism ℂ f ≫ ToricBoundaryStatements.fanTorusInclusion ℂ target hY

/-- [source] CLS2011 [locator] torus equivariance (3.3.1).
[relation] translation before the actual fan morphism equals translation by the induced target torus point after it.
[status] statement; unproved [scope] equality of scheme maps for every complex torus point; a joint group-scheme action is not claimed constructed here. -/
def equivarianceStatement : Prop := ∀ t : Torus ℂ n,
  FanTorusAction.translation source hX t ≫ morphism source target f P hY hP hX =
    morphism source target f P hY hP hX ≫
      FanTorusAction.translation target hY (LatticeTorusStatements.torusMap (LatticeTorusStatements.latticeTranspose f) t)

/-- [source] CLS2011 [locator] Theorem 3.4.11(b),(d) and (7.2.4).
[relation] properness of the actual general toric morphism equals the full support-preimage criterion.
[status] statement; unproved [scope] the target is an arbitrary finite rational fan; the analytic and one-parameter clauses of 3.4.11 remain separate. -/
def properCriterionStatement : Prop :=
  IsProper (morphism source target f P hY hP hX) ↔
    fanSupport source = (realExtension f) ⁻¹' fanSupport target

/-- [source] CLS2011 [locator] Theorems 3.3.4 and 3.4.11, closed existence formulation.
[relation] compatible lattice data give actual fan colimits, chart compatibility and a morphism with the specified base and properness properties.
[status] statement; unproved [scope] concludes the geometric witnesses instead of assuming a scheme map as input. -/
def fullExistenceStatement (hf : Compatible source target f) : Prop :=
  ∃ (hX : HasColimit (chartDiagram ℂ source)) (hY : HasColimit (chartDiagram ℂ target))
    (hp : ChartsCompatible source target f (ofCompatible source target f hf) hY),
      overBaseStatement source target f (ofCompatible source target f hf) hY hp hX ∧
      torusRestrictionStatement source target f (ofCompatible source target f hf) hY hp hX ∧
      equivarianceStatement source target f (ofCompatible source target f hf) hY hp hX ∧
      properCriterionStatement source target f (ofCompatible source target f hf) hY hp hX

end Toric.FullBook.FanMorphisms
