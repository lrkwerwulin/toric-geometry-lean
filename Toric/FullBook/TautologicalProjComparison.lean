module

public import Toric.FullBook.TautologicalGeometry

/-! # The original polyhedron Proj, its affine map and the tautological bundle -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanSchemeStatements Toric.ConeMorphismStatements

namespace Toric.FullBook.TautologicalProjComparison

variable (n : ℕ) (A : TautologicalFan.Data n)

/-- [source] CLS2011 [locator] the normal fan of the displayed P in Example 7.3.2.
[relation] the same original fan is a normal-fan presentation of the actual halfspace carrier, using the explicit comparison with the Minkowski sum.
[status] construction [scope] the polyhedron and normal-fan equalities are explicit separately stated premises. -/
def normalData (hp : TautologicalPolyhedron.presentationStatement n)
    (hl : TautologicalPolyhedron.latticeStatement n)
    (hN : TautologicalPolyhedron.normalFanStatement n A) :
    PolyhedronFanProjection.Data (TautologicalPolyhedron.presentation n) where
  lattice := by
    have hp' : (TautologicalPolyhedron.presentation n).carrier = TautologicalPolyhedron.polyhedron n := hp
    rw [hp']
    exact hl.1
  full := by
    have hp' : (TautologicalPolyhedron.presentation n).carrier = TautologicalPolyhedron.polyhedron n := hp
    rw [hp']
    exact hl.2.1
  fan := A.fan
  cones := by
    have hp' : (TautologicalPolyhedron.presentation n).carrier = TautologicalPolyhedron.polyhedron n := hp
    rw [hp']
    exact hN

/-- [source] CLS2011 [locator] the coordinates of U_P in Example 7.3.2.
[relation] the explicitly displayed recession generators belong to the actual integral recession monoid of the chosen halfspaces.
[status] definition [scope] this is a concrete inequality condition, whose witness is concluded by the full example statement. -/
def RecessionCoordinates : Prop := ∀ j,
  TautologicalPolyhedron.direction n j ∈
    PolyhedronConeLattice.recessionMonoid (TautologicalPolyhedron.presentation n)

variable (hc : RecessionCoordinates n)

/-- [source] CLS2011 [locator] U_P=C^(n+1), Example 7.3.2.
[relation] the actual polynomial map to C[rec(P) intersect M] sends each variable to its original recession character.
[status] construction [scope] the coefficient field is preserved. -/
def affinePolynomialMap : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ]
    PolyhedronConeAlgebra.RecessionRing (TautologicalPolyhedron.presentation n) :=
  MvPolynomial.aeval (fun j => chi ⟨TautologicalPolyhedron.direction n j, hc j⟩)

/-- [source] CLS2011 [locator] U_P identified with C^(n+1), Example 7.3.2.
[relation] the actual spectrum morphism for the specified polynomial coordinates.
[status] construction [scope] the source is the independently constructed recession spectrum. -/
def affineCoordinates : PolyhedronConeAlgebra.affineBase (TautologicalPolyhedron.presentation n) ⟶
    AffineSpace (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) :=
  Spec.map (CommRingCat.ofHom (affinePolynomialMap n hc).toRingHom) ≫
    (AffineSpace.SpecIso (Fin (n + 1)) (CommRingCat.of ℂ)).inv

variable (hp : TautologicalPolyhedron.presentationStatement n)
  (hl : TautologicalPolyhedron.latticeStatement n)
  (hN : TautologicalPolyhedron.normalFanStatement n A)
  (hR : PolyhedronFanProjection.RecessionCompatible (TautologicalPolyhedron.presentation n)
    (normalData n A hp hl hN))
  (h : HasColimit (chartDiagram ℂ A.fan))
  (C : PolyhedronProjComparison.Comparison (TautologicalPolyhedron.presentation n)
    (normalData n A hp hl hN) hR h)
  (hr : TautologicalGeometry.RatiosRegular n)
  (B : TautologicalGeometry.Realization n A h hr)

/-- [source] CLS2011 [locator] X_P is the tautological line bundle, Example 7.3.2.
[relation] the actual Proj-to-bundle isomorphism through the prescribed normal-fan chart comparison.
[status] construction [scope] the normal-fan/Proj comparison includes all original vertex-character formulas. -/
def projToBundle : PolyhedronConeAlgebra.space (TautologicalPolyhedron.presentation n) ≅
    B.tautological.bundle.total := C.iso.symm ≪≫ B.totalIso

/-- [source] CLS2011 [locator] X_P to P^n times C^(n+1), Example 7.3.2.
[relation] the actual morphism through the specified fan comparison and original incidence coordinates.
[status] construction [scope] neither factor is an unrelated chosen scheme map. -/
def incidenceMap : PolyhedronConeAlgebra.space (TautologicalPolyhedron.presentation n) ⟶
    TautologicalIncidence.Ambient n :=
  C.iso.inv ≫ TautologicalGeometry.incidenceMap n A h hr B

/-- [source] CLS2011 [locator] the two descriptions of X_P to U_P, Example 7.3.2.
[relation] the original polyhedron projection has exactly the original global recession coordinates on the fan model.
[status] statement; unproved [scope] fixes the actual affine-base isomorphism, not just the target's abstract isomorphism class. -/
def projectionComparisonStatement : Prop :=
  C.iso.hom ≫ PolyhedronConeAlgebra.projection (TautologicalPolyhedron.presentation n) ≫
    affineCoordinates n hc = TautologicalCharacters.toAffine n A h

/-- [source] CLS2011 [locator] the complete geometric description in Example 7.3.2 and Exercise 7.3.2.
[relation] the original polyhedron, exact fan, original Proj and affine morphism, actual tautological bundle, and all incidence equations are compatible.
[status] statement; unproved [scope] all existence witnesses are conclusions; n=0 is allowed, and no duplicate-ray cardinality is imposed. -/
def fullExampleStatement : Prop :=
  ∃ (A : TautologicalFan.Data n)
    (hp : TautologicalPolyhedron.presentationStatement n)
    (hl : TautologicalPolyhedron.latticeStatement n)
    (hN : TautologicalPolyhedron.normalFanStatement n A),
    TautologicalFan.supportStatement n A ∧ TautologicalPolyhedron.recessionStatement n ∧
    ∃ (hc : RecessionCoordinates n)
      (hR : PolyhedronFanProjection.RecessionCompatible (TautologicalPolyhedron.presentation n)
        (normalData n A hp hl hN))
      (h : HasColimit (chartDiagram ℂ A.fan))
      (C : PolyhedronProjComparison.Comparison (TautologicalPolyhedron.presentation n)
        (normalData n A hp hl hN) hR h)
      (hr : TautologicalGeometry.RatiosRegular n)
      (B : TautologicalGeometry.Realization n A h hr),
      IsIso (affineCoordinates n hc) ∧
      projectionComparisonStatement n A hc hp hl hN hR h C ∧
      TautologicalIncidence.Represents n (incidenceMap n A hp hl hN hR h C hr B) ∧
      TautologicalGeometry.zeroSectionStatement n A h hr B ∧
      RelativeProjective.IsProjective
        (PolyhedronConeAlgebra.projection (TautologicalPolyhedron.presentation n) ≫ affineCoordinates n hc)
        (AffineSpace (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ))

end Toric.FullBook.TautologicalProjComparison
