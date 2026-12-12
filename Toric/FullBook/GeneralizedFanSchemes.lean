module

public import Toric.FullBook.GeneralizedFans
public import Toric.FullBook.ConeQuotientCharacters
public import Toric.FullBook.FanMorphisms
public import Toric.FullBook.ToricAmbientVarieties

/-! # Actual schemes of generalized fans and their original quotient torus

The coordinate lattice is identified with the ACTUAL quotient of the original
lattice, and the real identification fixes every quotient lattice vector.
Every chart belongs to the exact transported quotient fan. The scheme is the
native chart colimit. Independence is required of the prescribed coordinate-
change morphism and fixes the SAME original quotient-character torus.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements

namespace Toric.FullBook.GeneralizedFanSchemes

open GeneralizedFans

variable {n d e : ℕ} (S : Set (Cone n))

/-- [source] CLS2011 [locator] the original lattice quotient and ordinary quotient fan after Definition 6.2.2.
[relation] integral and real coordinate equivalences on the ACTUAL quotients, fixing every integral class, and the EXACT transported quotient cone collection.
[status] structure definition [scope] no desired scheme, isomorphism or geometric property is a field; existence is an output below. -/
structure Coordinates (d : ℕ) where
  integral : QuotientLattice S ≃+ Lattice d
  real : QuotientSpace S ≃ₗ[ℝ] RealSpace d
  realizes : ∀ q : QuotientLattice S, real (quotientRealization S q) = realize (integral q)
  fan : FiniteRationalFan d
  cones : (fan.cones : Set (Cone d)) =
    (fun C : PointedCone ℝ (QuotientSpace S) => C.map real.toLinearMap) '' quotientFan S

/-- [source] CLS2011 [locator] quotient torus of the generalized fan, following Definition 6.2.2.
[relation] the ACTUAL integral dual Hom(N/(sigma0 intersect N),Z).
[status] construction [scope] no arbitrary free character lattice is supplied. -/
abbrev Characters := QuotientLattice S →+ ℤ

/-- [source] CLS2011 [locator] the torus of the ordinary quotient fan after Definition 6.2.2.
[relation] spectrum of the actual complex group algebra on the ORIGINAL quotient characters.
[status] construction [scope] this torus is independent of every coordinate presentation. -/
abbrev quotientTorus : Scheme := Spec (CommRingCat.of (AddMonoidAlgebra ℂ (Characters S)))

/-- [source] CLS2011; Stacks schemes [locator] complex structure of the quotient-character torus.
[relation] the actual complex constants map into its group algebra followed by Spec.
[status] construction [scope] fixes the base morphism rather than allowing a field automorphism. -/
def quotientTorusToBase : quotientTorus S ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ (Characters S))))

variable (E : Coordinates S d)

/-- [source] CLS2011 [locator] character coordinates for the torus of the quotient fan after Definition 6.2.2.
[relation] each coordinate character is pulled back by the specified ORIGINAL quotient-lattice equivalence.
[status] construction [scope] its value on every quotient class is the original integer dot pairing. -/
def coordinateCharacters : Lattice d →+ Characters S where
  toFun m := (ConeQuotientCharacters.pairingHom m).comp E.integral.toAddMonoidHom
  map_zero' := by ext q; simp [ConeQuotientCharacters.pairingHom, pairing]
  map_add' a b := by ext q; simp [ConeQuotientCharacters.pairingHom, pairing,
    mul_add, Finset.sum_add_distrib]

/-- [source] CLS2011 [locator] original quotient-character evaluation in the coordinate torus.
[relation] fixes every original quotient integral pairing, not just the dimension of the torus.
[status] proved [scope] exact value formula for the constructed character homomorphism. -/
@[simp] theorem coordinateCharacters_apply (m : Lattice d) (q : QuotientLattice S) :
    coordinateCharacters S E m q = pairing (E.integral q) m := rfl

/-- [source] CLS2011 [locator] quotient torus in coordinates after Definition 6.2.2.
[relation] ACTUAL contravariant Spec map induced by the fixed original coordinate-character homomorphism.
[status] construction [scope] this is not an unrelated torus isomorphism selected as data. -/
def coordinateTorusMap : quotientTorus S ⟶ ToricBoundaryStatements.torusScheme ℂ d :=
  Spec.map (CommRingCat.ofHom (algebraMapOf (k := ℂ) (coordinateCharacters S E)).toRingHom)

variable (h : HasColimit (chartDiagram ℂ E.fan))

/-- [source] CLS2011; Stacks schemes [locator] definition X_Sigma=X_quotientSigma after Definition 6.2.2; lemma-glue-schemes.
[relation] the ACTUAL colimit of all native affine semigroup charts of the exact transported quotient fan.
[status] construction [scope] colimit existence is concluded in existenceStatement, not replaced by a free scheme parameter. -/
abbrev space : Scheme := gluedFanScheme ℂ E.fan h

/-- [source] CLS2011 [locator] complex structure on X_Sigma after Definition 6.2.2.
[relation] the native common complex structure map of the actual chart colimit.
[status] construction reuse [scope] retains every chart's complex constants. -/
abbrev toBase : space S E h ⟶ Spec (CommRingCat.of ℂ) := gluedStructureMap ℂ E.fan h

/-- [source] CLS2011 [locator] torus of the generalized-fan toric variety after Definition 6.2.2.
[relation] the SAME original quotient-character torus mapped into the actual fan colimit through its native zero-cone chart.
[status] construction [scope] all original character values are fixed by coordinateCharacters. -/
def torusInclusion : quotientTorus S ⟶ space S E h :=
  coordinateTorusMap S E ≫ ToricBoundaryStatements.fanTorusInclusion ℂ E.fan h

/-- [source] CLS2011; Stacks schemes [locator] coordinate-independent toric variety of a generalized fan after Definition 6.2.2.
[relation] original generalized fan gives actual quotient coordinates, native scheme colimit, normal complex toric geometry and the original dense open quotient torus.
[status] statement; unproved [scope] ALL coordinate/colimit/geometric witnesses are outputs; the source collection is explicitly nonempty. -/
def existenceStatement : Prop := IsGeneralizedFan S → S.Nonempty →
  ∃ (d : ℕ) (E : Coordinates S d),
    d = Module.finrank ℤ (QuotientLattice S) ∧
    ∃ h : HasColimit (chartDiagram ℂ E.fan),
      ToricAmbientVarieties.Geometry E.fan h ∧ IsIso (coordinateTorusMap S E) ∧
      IsOpenImmersion (torusInclusion S E h) ∧ DenseRange (torusInclusion S E h) ∧
      torusInclusion S E h ≫ toBase S E h = quotientTorusToBase S

variable (F : Coordinates S e)

/-- [source] CLS2011 [locator] independence of quotient coordinates in X_Sigma=X_quotientSigma after Definition 6.2.2.
[relation] the ACTUAL lattice transition through the SAME original quotient class.
[status] construction [scope] source and target coordinate ranks need not be syntactically identical. -/
def coordinateChange : Lattice d →+ Lattice e :=
  F.integral.toAddMonoidHom.comp E.integral.symm.toAddMonoidHom

/-- [source] CLS2011 [locator] the fixed quotient lattice underlying both coordinate presentations.
[relation] coordinate transition carries every original quotient class to its other prescribed coordinate vector.
[status] proved [scope] does not assume any scheme comparison. -/
@[simp] theorem coordinateChange_integral (q : QuotientLattice S) :
    coordinateChange S E F (E.integral q) = F.integral q := by
  simp [coordinateChange]

variable (k : HasColimit (chartDiagram ℂ F.fan))

/-- [source] CLS2011 [locator] coordinate independence of the generalized-fan toric variety; Theorem3.3.4 chart construction.
[relation] the native morphism from the EXACT quotient-coordinate lattice transition is an isomorphism over C fixing the ORIGINAL quotient-character torus.
[status] statement; unproved [scope] cone compatibility and ALL chart-gluing witnesses are conclusions; an arbitrary abstract scheme isomorphism is not substituted. -/
def comparisonStatement : Prop :=
  ∃ hc : FanMorphisms.Compatible E.fan F.fan (coordinateChange S E F),
    ∃ hp : FanMorphisms.ChartsCompatible E.fan F.fan (coordinateChange S E F)
      (FanMorphisms.ofCompatible E.fan F.fan (coordinateChange S E F) hc) k,
      let f := FanMorphisms.morphism E.fan F.fan (coordinateChange S E F)
        (FanMorphisms.ofCompatible E.fan F.fan (coordinateChange S E F) hc) k hp h
      IsIso f ∧ f ≫ toBase S F k = toBase S E h ∧
        torusInclusion S E h ≫ f = torusInclusion S F k

end Toric.FullBook.GeneralizedFanSchemes
