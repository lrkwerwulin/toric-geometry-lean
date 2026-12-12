module

public import Toric.FullBook.LinearSystemMaps
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! # The common-line-bundle definition of CLS projectivity

The affine-local embeddings below all arise from restrictions of one fixed
invertible sheaf. Merely having unrelated projective embeddings locally on
the target would be a different condition.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace Toric.FullBook.RelativeProjective

/-- [source] CLS2011 [locator] conventions on varieties in Chapter 7.
[relation] the fixed scalar base for all the following relative products.
[status] construction [scope] actual Spec of the complex field. -/
abbrev complexPoint : Scheme := Spec (CommRingCat.of ℂ)

/-- [source] CLS2011; StacksProject [locator] Chapter 7 variety conventions; morphisms.tex, finite type.
[relation] quasi-compact and locally finite type structure morphism.
[status] definition [scope] the scheme formulations also permit nonreduced schemes; integrality is not required by these general conclusions. -/
def FiniteTypeOverComplex {X : Scheme} (b : X ⟶ complexPoint) : Prop :=
  QuasiCompact b ∧ LocallyOfFiniteType b

variable {X Y : Scheme} (f : X ⟶ Y) (bY : Y ⟶ complexPoint)

/-- [source] CLS2011 [locator] L_i in Definition 7.0.3.
[relation] actual pullback of the one global sheaf to f inverse U.
[status] construction [scope] different U do not permit unrelated choices of line bundle. -/
def restrictedSheaf (F : X.Modules) (U : Y.Opens) : (f ⁻¹ᵁ U).toScheme.Modules :=
  (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F

/-- [source] CLS2011 [locator] structure morphism of f inverse U in Definition 7.0.3.
[relation] restriction of f followed by the induced complex structure of U.
[status] construction [scope] uses the actual open subschemes. -/
def restrictedBase (U : Y.Opens) : (f ⁻¹ᵁ U).toScheme ⟶ complexPoint :=
  f ∣_ U ≫ (U.ι ≫ bY)

/-- [source] CLS2011 [locator] commutative restriction square in Definition 7.0.3.
[relation] the induced structure map is the restriction of the global complex structure.
[status] proved [scope] canonical scheme restriction, not an extra compatibility assumption. -/
theorem restrictedBase_eq (U : Y.Opens) :
    restrictedBase f bY U = (f ⁻¹ᵁ U).ι ≫ f ≫ bY := by
  simp [restrictedBase]

/-- [source] CLS2011 [locator] finite-dimensional W_i and the closed embedding in Definition 7.0.3.
[relation] basis of actual global sections, their fiber nonvanishing and their prescribed local projective maps.
[status] structure definition [scope] the last field requires the paired map to be a closed immersion over U; no arbitrary unrelated projective map is allowed. -/
structure LocalEmbedding (F : X.Modules) (U : Y.Opens) where
  dimension : ℕ
  subspace : Submodule ℂ (LineBundleSections.GlobalSections
    (f ⁻¹ᵁ U).toScheme (restrictedBase f bY U) (restrictedSheaf f F U))
  basis : Module.Basis (Fin (dimension + 1)) ℂ subspace
  coefficients : LinearSystemMaps.LocalData (f ⁻¹ᵁ U).toScheme (restrictedSheaf f F U)
    (LinearSystemMaps.basisSections _ (restrictedBase f bY U) _ subspace basis)
  basepointFree : LinearSystemMaps.HasNoBasepoint (f ⁻¹ᵁ U).toScheme
    (restrictedSheaf f F U)
    (LinearSystemMaps.basisSections _ (restrictedBase f bY U) _ subspace basis)
  map : (f ⁻¹ᵁ U).toScheme ⟶ ProjectiveLineBundleData.Base dimension
  map_over : map ≫ ProjectiveGeometry.projectiveProjection ℂ dimension = restrictedBase f bY U
  map_local : ∀ i : Fin (dimension + 1), (coefficients.opens i).ι ≫ map =
    LinearSystemMaps.localMap _ (restrictedBase f bY U) _ _ coefficients i
  closed : IsClosedImmersion (pullback.lift (f ∣_ U) map map_over.symm)

/-- [source] CLS2011 [locator] Definition 7.0.3, projective with respect to L.
[relation] one invertible sheaf and an affine open cover with its specified section embeddings.
[status] definition [scope] on an empty inverse image the zero section space gives an empty projective target; the explicit empty branch handles that case. All other embeddings include the coordinate equations. -/
def IsProjectiveWith (F : X.Modules) : Prop :=
  SheafFoundations.Invertible X F ∧ ∃ C : Set Y.Opens,
    sSup C = ⊤ ∧ ∀ U ∈ C, IsAffineOpen U ∧
      (IsEmpty (f ⁻¹ᵁ U).toScheme ∨ Nonempty (LocalEmbedding f bY F U))

/-- [source] CLS2011 [locator] Definition 7.0.3.
[relation] existence of the single global invertible sheaf required by that definition.
[status] definition [scope] not merely a target-local properness or projectivity condition. -/
def IsProjective : Prop := ∃ F : X.Modules, IsProjectiveWith f bY F

/-- [source] CLS2011 [locator] Definition 7.0.1 and projective variety convention.
[relation] an actual open immersion into a projective complex scheme, over Spec C.
[status] definition [scope] ProjectiveGeometry uses a finite projective-space closed immersion for the ambient scheme. -/
def IsQuasiprojective {X : Scheme} (bX : X ⟶ complexPoint) : Prop :=
  ∃ (Z : Scheme) (bZ : Z ⟶ complexPoint),
    ProjectiveGeometry.IsProjectiveOverAffine ℂ bZ ∧
    ∃ i : X ⟶ Z, IsOpenImmersion i ∧ i ≫ bZ = bX

/-- [source] CLS2011 [locator] Proposition 7.0.2(a), projective case.
[relation] the identity open immersion realizes every projective complex scheme as quasiprojective.
[status] proved [scope] affine finite-type case is stated separately. -/
theorem projective_quasiprojective {X : Scheme} (bX : X ⟶ complexPoint)
    (h : ProjectiveGeometry.IsProjectiveOverAffine ℂ bX) : IsQuasiprojective bX := by
  exact ⟨X, bX, h, 𝟙 X, inferInstance, by simp⟩

end Toric.FullBook.RelativeProjective
