module

public import Toric.FullBook.PolyhedronProjCharts
public import Toric.FullBook.PolyhedronFanProjection

/-! # The natural normal-fan/Proj comparison in CLS Theorem 7.1.13 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.PolyhedronProjComparison

open PolyhedronProjCharts PolyhedronFanProjection
open Toric.FanSchemeStatements

variable {n : ℕ} (H : Polyhedra.HalfspacePresentation n) (A : Data H)

/-- [source] CLS2011 [locator] the vertex affine chart in the proof of Theorem 7.1.13.
[relation] the actual vertex normal cone as an index of the given normal fan.
[status] construction [scope] membership follows from the specified normal fan and its reflexive face relation. -/
def vertexIndex (v : Vertex H) : ConeIndex A.fan :=
  ⟨Polyhedra.normalConeAt H.carrier (realize v.val), by
    change Polyhedra.normalConeAt H.carrier (realize v.val) ∈ (A.fan.cones : Set (Cone n))
    rw [A.cones]
    exact ⟨realize v.val, v.property.2, .refl _⟩⟩

variable (hR : RecessionCompatible H A) (hC : HasColimit (chartDiagram ℂ A.fan))

/-- [source] CLS2011 [locator] natural isomorphism in Theorem 7.1.13 and the following base diagram.
[relation] an actual scheme isomorphism with all vertex chart formulas and the fixed recession-base triangle.
[status] structure definition [scope] chart ring maps must also satisfy their Laurent-character formulas, excluding an unrelated abstract isomorphism. -/
structure Comparison where
  charts : ∀ v : Vertex H, ChartComparison H v
  iso : PolyhedronFanProjection.space H A hC ≅ PolyhedronConeAlgebra.space H
  local_formula : ∀ v : Vertex H,
    chartInclusion ℂ A.fan hC (vertexIndex H A v) ≫ iso.hom =
      Spec.map (CommRingCat.ofHom (charts v).equiv.toRingHom) ≫
        (chartIso H v).inv ≫ (vertexOpen H v).ι
  over_affine : iso.hom ≫ PolyhedronConeAlgebra.projection H =
    PolyhedronFanProjection.projection H A hR hC

/-- [source] CLS2011 [locator] Theorem 7.1.13, with its natural chart interpretation.
[relation] existence of the fully specified chart-compatible comparison.
[status] statement; unproved [scope] both schemes and the map to the affine base are constructed independently. -/
def comparisonStatement : Prop := Nonempty (Comparison H A hR hC)

/-- [source] CLS2011 [locator] Theorem 7.1.13, full existence form.
[relation] concludes a normal-fan presentation, its geometric inputs and the natural Proj comparison.
[status] statement; unproved [scope] only the full-dimensional lattice-polyhedron assumptions are premises. -/
def fullStatement : Prop := Polyhedra.LatticePolyhedron H.carrier →
  Toric.CLS.Chapter02.Polytopes.FullDimensional H.carrier →
  ∃ (A : Data H) (hR : RecessionCompatible H A) (hC : HasColimit (chartDiagram ℂ A.fan)),
    Nonempty (Comparison H A hR hC)

end Toric.FullBook.PolyhedronProjComparison
