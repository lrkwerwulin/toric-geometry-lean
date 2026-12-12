module

public import Toric.FullBook.TautologicalPolyhedron
public import Toric.FullBook.FanGlobalFunctions
public import Toric.FullBook.ProjectiveLineBundles

/-! # The n+1 prescribed affine coordinates of the tautological fan scheme -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ConeMorphismStatements

namespace Toric.FullBook.TautologicalCharacters

variable (n : ℕ)

/-- [source] CLS2011 [locator] Example 7.3.2, the affine coordinates y_j.
[relation] each recession generator is nonnegative on the explicit support cone.
[status] proved [scope] y_0 has exponent (0,1), and y_(j+1) has exponent (e_j,1). -/
theorem direction_mem_dual (j : Fin (n + 1)) :
    TautologicalPolyhedron.direction n j ∈ dualSemigroup (TautologicalFan.supportCone n) := by
  intro x hx
  refine Fin.cases ?_ (fun k => ?_) j
  · change 0 ≤ realPairing x (realize (TautologicalPolyhedron.direction n 0))
    rw [TautologicalPolyhedron.direction_zero, ExtendedLattice.realize_pack,
      ExtendedLattice.realPairing_split]
    simpa using hx.1
  · change 0 ≤ realPairing x (realize (TautologicalPolyhedron.direction n k.succ))
    rw [TautologicalPolyhedron.direction_succ, ExtendedLattice.realize_pack,
      ExtendedLattice.realPairing_split]
    simpa [realPairing, realize, Pi.single_apply, mul_ite] using hx.2 k

variable (A : TautologicalFan.Data n)

/-- [source] CLS2011 [locator] the morphism to affine (n+1)-space in Example 7.3.2.
[relation] the specified y_j exponent is globally regular on every original fan chart.
[status] proved construction [scope] membership uses containment of the entire fan support, not only the ray vectors. -/
def exponent (j : Fin (n + 1)) : FanGlobalFunctions.globalMonoid A.fan :=
  ⟨TautologicalPolyhedron.direction n j, by
    simp only [FanGlobalFunctions.globalMonoid, AddSubmonoid.mem_iInf]
    intro σ
    exact dualCone_antitone (TautologicalFan.cone_le_support n A σ) (direction_mem_dual n j)⟩

/-- [source] CLS2011 [locator] affine coordinates of U_P in Example 7.3.2.
[relation] the exact polynomial-algebra map sending each variable to its original recession character.
[status] construction [scope] preserves complex coefficients; bijectivity is a separate assertion. -/
def polynomialMap : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] FanGlobalFunctions.Ring A.fan :=
  MvPolynomial.aeval (fun j => chi (exponent n A j))

variable (h : HasColimit (chartDiagram ℂ A.fan))

/-- [source] CLS2011 [locator] the coordinate y_j on V in Example 7.3.2.
[relation] the canonical global-character map applied to the prescribed character.
[status] construction [scope] this is an actual global regular function on the actual fan scheme. -/
def coordinate (j : Fin (n + 1)) : Γ(gluedFanScheme ℂ A.fan h, ⊤) :=
  FanGlobalFunctions.coordinateMap A.fan h (chi (exponent n A j))

/-- [source] CLS2011 [locator] the n+1 affine coordinates in Example 7.3.2.
[relation] the same polynomial coordinate map followed by the actual map to global sections.
[status] construction [scope] independent of the desired coordinate-ring isomorphism. -/
def regularPolynomialMap : MvPolynomial (Fin (n + 1)) ℂ →+* Γ(gluedFanScheme ℂ A.fan h, ⊤) :=
  (FanGlobalFunctions.coordinateMap A.fan h).comp (polynomialMap n A).toRingHom

/-- [source] CLS2011 [locator] U_P=C^(n+1), Example 7.3.2.
[relation] the actual Spec comparison induced by the prescribed polynomial coordinates.
[status] construction [scope] the source is the genuine affinization Spec Gamma(V,O_V). -/
def affinizationComparison : Spec Γ(gluedFanScheme ℂ A.fan h, ⊤) ⟶
    Spec (CommRingCat.of (MvPolynomial (Fin (n + 1)) ℂ)) :=
  Spec.map (CommRingCat.ofHom (regularPolynomialMap n A h))

/-- [source] CLS2011 [locator] V to C^(n+1) in Example 7.3.2.
[relation] the actual affine-space morphism determined by the global recession characters.
[status] construction [scope] it is over the original complex structure map. -/
def toAffine : gluedFanScheme ℂ A.fan h ⟶ AffineSpace (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) :=
  AffineSpace.homOfVector (gluedStructureMap ℂ A.fan h) (coordinate n A h)

/-- [source] CLS2011 [locator] the coordinates of the affine map in Example 7.3.2.
[relation] every coordinate pullback is the specified character y_j.
[status] proved [scope] equality of global regular functions, not just their values at closed points. -/
theorem toAffine_coordinate (j : Fin (n + 1)) :
    (toAffine n A h).appTop (AffineSpace.coord (Spec (CommRingCat.of ℂ)) j) = coordinate n A h j := by
  simp [toAffine]

/-- [source] CLS2011 [locator] U_P and the projective map to U_P in Example 7.3.2.
[relation] the prescribed coordinate map identifies the actual affinization with affine space, and the canonical triangle commutes.
[status] statement; unproved [scope] no arbitrary affine-space isomorphism replaces this coordinate map. -/
def affinizationStatement : Prop :=
  IsIso (affinizationComparison n A h) ∧
  toAffine n A h ≫ (AffineSpace.SpecIso (Fin (n + 1)) (CommRingCat.of ℂ)).hom =
    (gluedFanScheme ℂ A.fan h).toSpecΓ ≫ affinizationComparison n A h

end Toric.FullBook.TautologicalCharacters
