module

public import Toric.FullBook.GeneralizedFanSchemes
public import Toric.FullBook.MinkowskiNormalFans
public import Toric.FullBook.ProjectiveCoordinateMap

/-! # The actual projective-line and original-torus comparisons of normal fans

The segment target compares a native quotient-fan chart colimit with polynomial
Proj P1 over C and fixes its original quotient torus using [1:chi]. The
same-toric-variety predicate in Corollary 6.2.14 fixes the IDENTITY of the same
original ambient torus and all its native translations, not only a scheme
isomorphism or a change of lattice coordinates.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements

namespace Toric.FullBook.NormalFanToricSchemes

open CLS.Chapter02.Polytopes
open DegenerateNormalFans GeneralizedFanSchemes MinkowskiNormalFans

variable {n : ℕ}

/-- [source] CLS2011 [locator] the ordinary P1 torus in Example6.2.4.
[relation] the canonical Gamma-Spec map from the ACTUAL rank-one Laurent algebra.
[status] construction [scope] fixes complex constants and every Laurent character. -/
def standardTorusSections : AddMonoidAlgebra ℂ (Lattice 1) →+*
    Γ(ToricBoundaryStatements.torusScheme ℂ 1, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ (Lattice 1)))).inv.hom

/-- [source] CLS2011 [locator] the original P1 torus comparison in Example6.2.4.
[relation] actual homogeneous coordinates [1:chi^1] on the rank-one Laurent spectrum.
[status] construction [scope] the character exponent is the fixed integer vector ONE, not an unspecified projective map. -/
def standardCoordinates : MvPolynomial (Fin 2) ℂ →+*
    Γ(ToricBoundaryStatements.torusScheme ℂ 1, ⊤) :=
  MvPolynomial.eval₂Hom
    (standardTorusSections.comp (algebraMap ℂ (AddMonoidAlgebra ℂ (Lattice 1))))
    (fun i => if i = 0 then 1 else
      standardTorusSections (AddMonoidAlgebra.single (![1] : Lattice 1) (1 : ℂ)))

/-- [source] CLS2011 [locator] torus chart of P1 in Example6.2.4.
[relation] the fixed homogeneous coordinates actually cover the original Laurent spectrum.
[status] proved [scope] the zeroth coordinate is literally ONE. -/
theorem standardCoordinates_cover : ProjectiveCoordinateMap.Covers standardCoordinates := by
  change (⨆ i, ProjectiveCoordinateMap.coordinateOpen standardCoordinates i) = ⊤
  have h₀ : ProjectiveCoordinateMap.coordinateOpen standardCoordinates 0 = ⊤ := by
    simp [ProjectiveCoordinateMap.coordinateOpen, standardCoordinates]
  apply top_unique
  rw [← h₀]
  exact le_iSup (ProjectiveCoordinateMap.coordinateOpen standardCoordinates) 0

/-- [source] CLS2011 [locator] standard torus in the polynomial projective line in Example6.2.4.
[relation] the ACTUAL projective morphism constructed from the fixed covering coordinates [1:chi].
[status] construction [scope] target is the native Proj of C[X0,X1] with its standard grading. -/
def standardTorusEmbedding : ToricBoundaryStatements.torusScheme ℂ 1 ⟶
    ProjectiveGeometry.projectiveSpace ℂ 1 :=
  ProjectiveCoordinateMap.morphism standardCoordinates standardCoordinates_cover

/-- [source] CLS2011 [locator] X_P=P1 in Example6.2.4.
[relation] EVERY exact rank-one presentation of the ORIGINAL segment quotient has its native chart colimit isomorphic to polynomial P1 over C, fixing the SAME original quotient torus through [1:chi].
[status] statement; unproved [scope] ONLY distinct original endpoints are inputs; coordinate existence, colimit, geometry and torus isomorphism are conclusions. This supplies the geometric clause left separate by the combinatorial segment target. -/
def segmentComparisonStatement (a b : Lattice n) : Prop := a ≠ b →
  let S := normalFan (segment a b)
  Nonempty (Coordinates S 1) ∧
  ∀ E : Coordinates S 1,
    ∃ h : HasColimit (chartDiagram ℂ E.fan),
      ToricAmbientVarieties.Geometry E.fan h ∧ IsIso (coordinateTorusMap S E) ∧
      ∃ i : space S E h ≅ ProjectiveGeometry.projectiveSpace ℂ 1,
        i.hom ≫ ProjectiveGeometry.projectiveProjection ℂ 1 = toBase S E h ∧
        GeneralizedFanSchemes.torusInclusion S E h ≫ i.hom =
          coordinateTorusMap S E ≫ standardTorusEmbedding

/-- [source] CLS2011 [locator] X_P for a full-dimensional polytope in Corollary6.2.14; original ordinary fan construction in section3.1.
[relation] a native finite fan with EXACT original cone collection and its actual affine-chart colimit in the SAME original lattice.
[status] structure definition [scope] no desired fan equality or toric isomorphism is a field; existence and geometry are outputs of the statements below. -/
structure OriginalRealization (S : Set (Cone n)) where
  fan : FiniteRationalFan n
  cones : (fan.cones : Set (Cone n)) = S
  colimit : HasColimit (chartDiagram ℂ fan)

/-- [source] CLS2011 [locator] original toric variety of the fan, used in Corollary6.2.14.
[relation] native actual chart-colimit scheme of the SAME original finite fan realization.
[status] construction [scope] there is no replacement scheme chosen by desired geometric behavior. -/
abbrev originalSpace (S : Set (Cone n)) (A : OriginalRealization S) : Scheme :=
  gluedFanScheme ℂ A.fan A.colimit

/-- [source] CLS2011 [locator] original ordinary fan schemes in Corollary6.2.14.
[relation] an exact original finite-fan chart colimit with the original normal complex toric geometry exists.
[status] statement; unproved [scope] nonempty original ordinary fan is the ONLY input, with every realization/colimit/geometric witness concluded. -/
def originalExistenceStatement (S : Set (Cone n)) : Prop :=
  CLS.Chapter02.NormalFans.IsFan S → S.Nonempty →
    ∃ A : OriginalRealization S, ToricAmbientVarieties.Geometry A.fan A.colimit

/-- [source] CLS2011 [locator] ordinary fans as the nondegenerate case of Definition6.2.2 and the definition X_Sigma=X_quotientSigma.
[relation] when the original fan is ordinary, quotient coordinates can be chosen to give the IDENTITY on every original integral and real vector and the EXACT original fan collection, with its native geometric colimit.
[status] statement; unproved [scope] coordinate identification is a conclusion fixing the original lattice, not an arbitrary basis or an extra desired-result input. This explicitly connects the quotient construction to the original ordinary scheme model. -/
def ordinaryPresentationStatement (S : Set (Cone n)) : Prop :=
  CLS.Chapter02.NormalFans.IsFan S → S.Nonempty →
    ∃ E : Coordinates S n,
      (∀ u : Lattice n, E.integral (GeneralizedFans.latticeProjection S u) = u) ∧
      (∀ x : RealSpace n, E.real (GeneralizedFans.realProjection S x) = x) ∧
      (E.fan.cones : Set (Cone n)) = S ∧
      ∃ h : HasColimit (chartDiagram ℂ E.fan), ToricAmbientVarieties.Geometry E.fan h

/-- [source] CLS2011 [locator] same toric variety in Corollary6.2.14 and its proof by equality of fans.
[relation] an actual C-isomorphism of original fan colimits fixes the IDENTITY on their SAME original Laurent torus and commutes with every native original torus translation.
[status] definition [scope] this is stronger than abstract scheme isomorphism or equivalence after a freely selected lattice automorphism; original normal complex geometry is included. -/
def SameOriginalToricStructure (S T : Set (Cone n)) : Prop :=
  ∃ (A : OriginalRealization S) (B : OriginalRealization T),
    ToricAmbientVarieties.Geometry A.fan A.colimit ∧
    ToricAmbientVarieties.Geometry B.fan B.colimit ∧
    ∃ i : originalSpace S A ≅ originalSpace T B,
      i.hom ≫ gluedStructureMap ℂ B.fan B.colimit = gluedStructureMap ℂ A.fan A.colimit ∧
      ToricBoundaryStatements.fanTorusInclusion ℂ A.fan A.colimit ≫ i.hom =
        ToricBoundaryStatements.fanTorusInclusion ℂ B.fan B.colimit ∧
      ∀ t : Torus ℂ n,
        FanTorusAction.translation A.fan A.colimit t ≫ i.hom =
          i.hom ≫ FanTorusAction.translation B.fan B.colimit t

/-- [source] CLS2011 [locator] classification by fans used in the proof of Corollary6.2.14; Theorem3.3.4.
[relation] the specified ORIGINAL torus identity extends to an isomorphism precisely when the actual original cone collections agree.
[status] statement; unproved [scope] both nonempty ordinary fan hypotheses are explicit; no scheme isomorphism ignoring the torus is substituted. -/
def fanIdentityStatement (S T : Set (Cone n)) : Prop :=
  CLS.Chapter02.NormalFans.IsFan S → S.Nonempty →
  CLS.Chapter02.NormalFans.IsFan T → T.Nonempty →
    (SameOriginalToricStructure S T ↔ S = T)

/-- [source] CLS2011 [locator] Corollary6.2.14, including its ORIGINAL toric-identity interpretation from the written proof.
[relation] the ACTUAL normal-fan schemes over C with the SAME original torus identity are isomorphic iff each original polytope is a positive-INTEGER Minkowski summand of the other.
[status] statement; unproved [scope] BOTH lattice-polytope and BOTH FULL-DIMENSIONAL hypotheses are retained. This adds the geometric clause to the earlier actual-fan equality target. -/
def normalFanIdentityStatement (P Q : Set (RealSpace n)) : Prop :=
  LatticePolytope P → FullDimensional P → LatticePolytope Q → FullDimensional Q →
    (SameOriginalToricStructure (normalFan P) (normalFan Q) ↔
      NMinkowskiSummand Q P ∧ NMinkowskiSummand P Q)

end Toric.FullBook.NormalFanToricSchemes
