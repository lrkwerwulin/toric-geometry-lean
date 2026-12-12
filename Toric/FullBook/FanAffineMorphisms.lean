module

public import Toric.FullBook.FanGeometry

/-! # The actual morphism from a fan to an affine toric scheme -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.FanAffineMorphisms

open FanoMirrorStatements ConeMorphismStatements FanSchemeStatements
open PolytopeSupportStatements

variable {n m : ℕ} (fan : FiniteRationalFan n) (C : Cone m)
variable (hC : RationalPolyhedral C) (f : Lattice n →+ Lattice m)

/-- [source] CLS2011 [locator] Theorems 3.3.4 and 7.2.4.
[relation] the specified lattice map sends every source cone into the specified affine target cone.
[status] definition [scope] this is a cone condition, not an assumed scheme morphism. -/
def Compatible : Prop := ∀ σ : ConeIndex fan, PreservesCone f σ.val C

variable (hf : Compatible fan C f)

/-- [source] CLS2011 [locator] the toric morphism in Theorem 7.2.4.
[relation] the actual coordinate-algebra map on each cone chart, induced by lattice transpose.
[status] construction [scope] the same lattice map is used on every source chart. -/
def chartAlgebra (σ : ConeIndex fan) :
    AddMonoidAlgebra ℂ (dualSemigroup C) →ₐ[ℂ] AddMonoidAlgebra ℂ (dualSemigroup σ.val) :=
  coneAlgebraMap ℂ f (hf σ)

/-- [source] CLS2011 [locator] gluing of toric morphisms, Theorem 3.3.4.
[relation] the actual algebra maps commute with the source face restrictions.
[status] proved [scope] all maps send a character to the same lattice transpose. -/
theorem chartAlgebra_compat {σ τ : ConeIndex fan} (h : σ.val ≤ τ.val) :
    (faceAlgebraMap ℂ h).comp (chartAlgebra fan C f hf τ) = chartAlgebra fan C f hf σ := by
  change (algebraMapOf (faceInclusion h)).comp (algebraMapOf (coneDualMap f (hf τ))) = _
  rw [← algebraMapOf_comp]
  congr 1

/-- [source] CLS2011 [locator] gluing to the affine toric target.
[relation] the prescribed chart maps form a genuine cocone with target U_C.
[status] construction [scope] naturality follows from the proved character-map compatibility. -/
def cocone : Cocone (chartDiagram ℂ fan) where
  pt := coneScheme ℂ hC
  ι.app σ := Spec.map (CommRingCat.ofHom (chartAlgebra fan C f hf σ).toRingHom)
  ι.naturality {σ τ} h := by
    change Spec.map (CommRingCat.ofHom (faceAlgebraMap ℂ (leOfHom h)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (chartAlgebra fan C f hf τ).toRingHom) =
      Spec.map (CommRingCat.ofHom (chartAlgebra fan C f hf σ).toRingHom) ≫ 𝟙 _
    rw [Category.comp_id, ← Spec.map_comp]
    congr 1
    exact congrArg (fun g => CommRingCat.ofHom g.toRingHom)
      (chartAlgebra_compat fan C f hf (leOfHom h))

variable (hX : HasColimit (chartDiagram ℂ fan))

/-- [source] CLS2011 [locator] the morphism phi:X_Sigma to U_sigma in Theorem 7.2.4.
[relation] the colimit descent of the actual compatible chart maps.
[status] construction [scope] fan-colimit existence remains explicit, as elsewhere in the project. -/
def morphism : gluedFanScheme ℂ fan hX ⟶ coneScheme ℂ hC :=
  letI := hX
  colimit.desc (chartDiagram ℂ fan) (cocone fan C hC f hf)

/-- [source] CLS2011 [locator] chart description of the toric morphism.
[relation] restriction of the constructed map is the specified cone map.
[status] proved [scope] exact colimit factorization on every chart. -/
theorem morphism_chart (σ : ConeIndex fan) :
    chartInclusion ℂ fan hX σ ≫ morphism fan C hC f hf hX =
      Spec.map (CommRingCat.ofHom (chartAlgebra fan C f hf σ).toRingHom) := by
  letI := hX
  exact colimit.ι_desc (cocone fan C hC f hf) σ

/-- [source] CLS2011 [locator] complex-base compatibility of toric morphisms.
[relation] the constructed morphism commutes with the fixed complex structure maps.
[status] statement; unproved [scope] the structure maps are independently constructed from their chart cocones. -/
def overBaseStatement : Prop :=
  morphism fan C hC f hf hX ≫ hC.dualAffineSemigroup.structureMap ℂ =
    gluedStructureMap ℂ fan hX

/-- [source] CLS2011 [locator] Theorem 3.4.11 and first assertion of Theorem 7.2.4.
[relation] properness is equivalent to the exact support preimage of the affine target cone.
[status] statement; unproved [scope] the target cone is strongly convex and the map is the actual lattice-induced morphism. -/
def properCriterionStatement : Prop := StronglyConvex C →
  (IsProper (morphism fan C hC f hf hX) ↔
    fanSupport fan = (realExtension f) ⁻¹' (C : Set (RealSpace m)))

end Toric.FullBook.FanAffineMorphisms
