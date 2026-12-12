module

public import Toric.FullBook.PolyhedronConeAlgebra
public import Toric.FullBook.RelativeProjectiveStatements
public import Toric.FanSchemeStatements

/-! # The normal-fan morphism of a lattice polyhedron -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.PolyhedronFanProjection

open PolyhedronConeLattice PolyhedronConeAlgebra
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ConeMorphismStatements

variable {n : ℕ} (H : Polyhedra.HalfspacePresentation n)

/-- [source] CLS2011 [locator] Theorem 7.1.6 and the normal fan used in Theorem 7.1.10.
[relation] a finite rational fan whose actual cones equal all faces of the vertex normal cones.
[status] structure definition [scope] the polyhedron is full dimensional and lattice; fan existence is a separate target. -/
structure Data where
  lattice : Polyhedra.LatticePolyhedron H.carrier
  full : Toric.CLS.Chapter02.Polytopes.FullDimensional H.carrier
  fan : FiniteRationalFan n
  cones : (fan.cones : Set (Cone n)) = Polyhedra.normalFan H.carrier

/-- [source] CLS2011 [locator] Theorem 7.1.6.
[relation] every full-dimensional lattice polyhedron has the specified finite rational normal fan.
[status] statement; unproved [scope] does not assume a new normal-fan existence axiom. -/
def dataExistsStatement : Prop := Polyhedra.LatticePolyhedron H.carrier →
  Toric.CLS.Chapter02.Polytopes.FullDimensional H.carrier → Nonempty (Data H)

variable (A : Data H)

/-- [source] CLS2011 [locator] the affine-base map preceding Theorem 7.1.10.
[relation] every recession exponent belongs to the dual semigroup of every normal-fan cone.
[status] definition [scope] a named geometric compatibility proposition, not an extra conclusion built into Data. -/
def RecessionCompatible : Prop := ∀ (C : ConeIndex A.fan) (m : recessionMonoid H),
  m.val ∈ dualSemigroup C.val

/-- [source] CLS2011 [locator] Theorem 7.1.6(a) and the affine-base morphism.
[relation] the fixed recession exponents satisfy the dual-cone inequalities on every chart.
[status] statement; unproved [scope] this is the missing geometric input used explicitly by the constructed projection. -/
def recessionCompatibilityStatement : Prop := RecessionCompatible H A

variable (hR : RecessionCompatible H A)

/-- [source] CLS2011 [locator] restriction of characters from U_P to an affine vertex chart.
[relation] inclusion of the same integral exponent in a chart dual semigroup.
[status] construction [scope] compatibility is an explicit proof parameter until its geometric theorem is proved. -/
def recessionInclusion (C : ConeIndex A.fan) : recessionMonoid H →+ dualSemigroup C.val where
  toFun m := ⟨m.val, hR C m⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- [source] CLS2011 [locator] the chart maps of X_P to U_P.
[relation] the actual algebra map induced by inclusion of recession characters.
[status] construction [scope] applies to every cone chart, including the zero cone. -/
def chartAlgebra (C : ConeIndex A.fan) : RecessionRing H →ₐ[ℂ]
    AddMonoidAlgebra ℂ (dualSemigroup C.val) := algebraMapOf (recessionInclusion H A hR C)

/-- [source] CLS2011 [locator] gluing the chart morphisms before Theorem 7.1.10.
[relation] the recession-character maps commute with actual face inclusions.
[status] proved [scope] follows because the two exponent maps send every lattice point to the same exponent. -/
theorem chartAlgebra_compat {C D : ConeIndex A.fan} (h : C.val ≤ D.val) :
    (faceAlgebraMap ℂ h).comp (chartAlgebra H A hR D) = chartAlgebra H A hR C := by
  change (algebraMapOf (faceInclusion h)).comp (algebraMapOf (recessionInclusion H A hR D)) = _
  rw [← algebraMapOf_comp]
  congr 1

/-- [source] CLS2011 [locator] the affine-base morphism X_P to U_P.
[relation] the actual compatible affine chart maps form a cocone over the fan diagram.
[status] construction [scope] its point is the fixed spectrum of the recession algebra. -/
def cocone : Cocone (chartDiagram ℂ A.fan) where
  pt := affineBase H
  ι.app C := Spec.map (CommRingCat.ofHom (chartAlgebra H A hR C).toRingHom)
  ι.naturality {C D} h := by
    change Spec.map (CommRingCat.ofHom (faceAlgebraMap ℂ (leOfHom h)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (chartAlgebra H A hR D).toRingHom) =
      Spec.map (CommRingCat.ofHom (chartAlgebra H A hR C).toRingHom) ≫ 𝟙 _
    rw [Category.comp_id, ← Spec.map_comp]
    congr 1
    exact congrArg (fun g => CommRingCat.ofHom g.toRingHom) (chartAlgebra_compat H A hR (leOfHom h))

variable (hC : HasColimit (chartDiagram ℂ A.fan))

/-- [source] CLS2011 [locator] X_P in Theorems 7.1.10 and 7.1.13.
[relation] the actual colimit scheme of the fixed normal-fan charts.
[status] construction [scope] the existing fan-colimit existence target remains explicit. -/
abbrev space := gluedFanScheme ℂ A.fan hC

/-- [source] CLS2011 [locator] phi:X_P to U_P preceding Theorem 7.1.10.
[relation] descend the proved compatible recession-character chart maps through the actual colimit.
[status] construction [scope] no arbitrary map to the affine base is supplied. -/
def projection : space H A hC ⟶ affineBase H :=
  letI := hC
  colimit.desc (chartDiagram ℂ A.fan) (cocone H A hR)

/-- [source] CLS2011 [locator] character description of the affine-base map.
[relation] the constructed projection restricts on each chart to the prescribed algebra inclusion.
[status] proved [scope] the exact colimit factorization law. -/
theorem projection_chart (C : ConeIndex A.fan) :
    chartInclusion ℂ A.fan hC C ≫ projection H A hR hC =
      Spec.map (CommRingCat.ofHom (chartAlgebra H A hR C).toRingHom) := by
  letI := hC
  exact colimit.ι_desc (cocone H A hR) C

/-- [source] CLS2011 [locator] Theorem 7.1.10(a).
[relation] the actual normal-fan scheme is quasiprojective over its fixed complex structure.
[status] statement; unproved [scope] no quasiprojectivity is part of Data or the colimit input. -/
def quasiprojectiveStatement : Prop :=
  RelativeProjective.IsQuasiprojective (gluedStructureMap ℂ A.fan hC)

/-- [source] CLS2011 [locator] Theorem 7.1.10(b).
[relation] the constructed recession-character morphism is projective in the common-line-bundle sense.
[status] statement; unproved [scope] fixes the complex base of the recession spectrum. -/
def projectivityStatement : Prop :=
  RelativeProjective.IsProjective (projection H A hR hC)
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ (RecessionRing H))))

/-- [source] CLS2011 [locator] Theorem 7.1.10, full existence form.
[relation] concludes the fan, compatibility, colimit, quasiprojectivity and projectivity together.
[status] statement; unproved [scope] the theorem assumptions are only the full-dimensional lattice-polyhedron conditions. -/
def fullStatement : Prop := Polyhedra.LatticePolyhedron H.carrier →
  Toric.CLS.Chapter02.Polytopes.FullDimensional H.carrier →
  ∃ (A : Data H) (hR : RecessionCompatible H A) (hC : HasColimit (chartDiagram ℂ A.fan)),
    quasiprojectiveStatement H A hC ∧ projectivityStatement H A hR hC

end Toric.FullBook.PolyhedronFanProjection
