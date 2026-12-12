module

public import Toric.FullBook.CayleyPolytopes
public import Toric.FullBook.ToricProjectiveBundles
public import Toric.FullBook.VeryAmple

/-! # The original Cartier family and the Cayley-polytope projective bundle -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.PolytopeSupportStatements
open Toric.ToricBoundaryStatements Toric.ToricCartierStatements

namespace Toric.FullBook.CayleyProjectiveBundles

variable {n r : ℕ} (fan : FiniteRationalFan n) (R : RayEnumeration fan)
  (a : Fin (r + 1) → DivisorCoefficients R) (d : ∀ i, LocalCartierData fan R (a i))
  (hB : HasColimit (chartDiagram ℂ fan))
variable [IsIntegral (gluedFanScheme ℂ fan hB)] [IsOpenImmersion (fanTorusInclusion ℂ fan hB)]
variable (ho : chartOpenImmersionStatement ℂ fan hB) (hc : chartCoverStatement ℂ fan hB)
  (hu : ∀ i, localEquationsUnitOnOverlapStatement ℂ fan hB R (a i) (d i) ho)

/-- [source] CLS2011 [locator] all D_i are ample in Exercise 7.3.9.
[relation] ampleness of the actual original toric Cartier divisors on the original base scheme.
[status] definition [scope] coefficient polytopes do not define ampleness by assumption. -/
def AmpleFamily : Prop := ∀ i,
  VeryAmple.IsAmpleDivisor (gluedFanScheme ℂ fan hB) (gluedStructureMap ℂ fan hB)
    (toricCartierDivisor ℂ fan hB R (a i) (d i) ho hc (hu i))

/-- [source] CLS2011 [locator] the polytopes P_(D_i) share Sigma, Exercise 7.3.9.
[relation] projectivity and the actual ample Cartier family imply the stated common normal fan.
[status] statement; unproved [scope] the coefficient polytopes are fixed by their original divisor inequalities. -/
def commonNormalFanStatement : Prop :=
  ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ fan hB) →
  AmpleFamily fan R a d hB ho hc hu → CayleyPolytopes.CommonNormalFan fan R a

variable (A : ProjectiveBundleFan.Data fan R a)
  (hp : FanMorphisms.ChartsCompatible A.fan fan BlockLattice.projection
    (ProjectiveBundleFan.projectionChoice fan R a A) hB)
  (hT : HasColimit (chartDiagram ℂ A.fan))
  (hnu : ∀ i, localEquationsUnitOnOverlapStatement ℂ fan hB R
    (DualCartierFamilies.coefficients fan R a i) (DualCartierFamilies.localData fan R a d i) ho)
  (hr : ProjectiveBundleCones.ratioMembershipStatement fan R a d)
  (P : ToricProjectiveBundles.Realization fan R a d A hB hp hT ho hc hu hnu hr)
  (D : CayleyPolytopes.PresentationData fan R a A)
  (hR : PolyhedronFanProjection.RecessionCompatible (CayleyPolytopes.presentation fan R a)
    (CayleyPolytopes.normalData fan R a A D))
  (C : PolyhedronProjComparison.Comparison (CayleyPolytopes.presentation fan R a)
    (CayleyPolytopes.normalData fan R a A D) hR hT)

/-- [source] CLS2011 [locator] the projective bundle is the toric variety of the Cayley hull.
[relation] the actual polyhedron Proj is identified with the original projective bundle through the prescribed two comparisons.
[status] construction [scope] both the Cartier family and every original chart coordinate are retained. -/
def projToBundle : PolyhedronConeAlgebra.space (CayleyPolytopes.presentation fan R a) ≅
    P.projectiveBundle.total := C.iso.symm ≪≫ P.totalIso

/-- [source] CLS2011 [locator] the original projection of the projective bundle, Exercise 7.3.9.
[relation] the polytope Proj projection to the original toric base induced by the exact normal-fan comparison.
[status] construction [scope] the same integral block projection is used. -/
def projection : PolyhedronConeAlgebra.space (CayleyPolytopes.presentation fan R a) ⟶
    gluedFanScheme ℂ fan hB := C.iso.inv ≫ ProjectiveBundleFan.projection fan R a A hB hp hT

/-- [source] CLS2011 [locator] the bundle structure in Exercise 7.3.9.
[relation] the constructed Proj-to-bundle isomorphism preserves the original projection to X_Sigma.
[status] proved [scope] follows from the previously specified toric bundle comparison, not from a newly chosen projection. -/
theorem projToBundle_over : (projToBundle fan R a d hB ho hc hu A hp hT hnu hr P D hR C).hom ≫
    P.projectiveBundle.projection = projection fan R a hB A hp hT D hR C := by
  change (C.iso.inv ≫ P.totalIso.hom) ≫ P.projectiveBundle.projection = _
  rw [Category.assoc, P.over]
  rfl

/-- [source] CLS2011 [locator] the complex structure on the Cayley-polytope toric variety.
[relation] the original Proj map followed by the coefficient-field map of its recession algebra.
[status] construction [scope] independent of the projective-bundle comparison. -/
def structureMap : PolyhedronConeAlgebra.space (CayleyPolytopes.presentation fan R a) ⟶
    Spec (CommRingCat.of ℂ) :=
  PolyhedronConeAlgebra.projection (CayleyPolytopes.presentation fan R a) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ
      (PolyhedronConeAlgebra.RecessionRing (CayleyPolytopes.presentation fan R a))))

/-- [source] CLS2011 [locator] Exercise 7.3.9.
[relation] the actual ample family gives the literal Cayley polytope and the original projective-bundle isomorphism over C.
[status] statement; unproved [scope] the original bundle realization comes from 7.3.3; the Cayley presentation and all its comparison data are conclusions here. -/
def comparisonStatement : Prop :=
  ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ fan hB) →
  AmpleFamily fan R a d hB ho hc hu →
  CayleyPolytopes.CommonNormalFan fan R a ∧
    ∃ (D : CayleyPolytopes.PresentationData fan R a A)
      (hR : PolyhedronFanProjection.RecessionCompatible (CayleyPolytopes.presentation fan R a)
        (CayleyPolytopes.normalData fan R a A D))
      (C : PolyhedronProjComparison.Comparison (CayleyPolytopes.presentation fan R a)
        (CayleyPolytopes.normalData fan R a A D) hR hT),
      (projToBundle fan R a d hB ho hc hu A hp hT hnu hr P D hR C).hom ≫
        P.projectiveBundle.projection ≫ gluedStructureMap ℂ fan hB = structureMap fan R a

end Toric.FullBook.CayleyProjectiveBundles
