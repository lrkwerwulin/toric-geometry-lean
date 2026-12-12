module

public import Toric.FullBook.ProjectiveLineBundleData
public import Toric.FullBook.LineBundleSections

/-!
# CLS 6.0.28: projective maps of basepoint-free linear systems

The local maps below are actual Proj morphisms made from the normalized
regular coefficients of sections. The global gluing, coefficient existence
and independence assertions are separately stated. No arbitrary morphism to
projective space is substituted for the morphism prescribed by the sections.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace Toric.FullBook.LinearSystemMaps

attribute [local instance] MvPolynomial.gradedAlgebra

variable (X : Scheme) (b : X ⟶ Spec (CommRingCat.of ℂ)) (F : X.Modules)
variable {m : ℕ} (s : Fin (m + 1) → Γ(F, ⊤))

/-- [source] CLS2011 [locator] basepoint-free spanning sections in the proof of Lemma 6.0.28.
[relation] at every actual point, at least one of the prescribed section values is nonzero in the residue-field fiber.
[status] definition [scope] the sections belong to the same actual sheaf; nonvanishing is not evaluated in the stalk itself. -/
def HasNoBasepoint : Prop :=
  ∀ x : X, ∃ i : Fin (m + 1), LineBundleSections.fiberValue X F ⊤ x (by simp) (s i) ≠ 0

/-- [source] CLS2011 [locator] coefficients h_ij and opens U_i in the proof of Lemma 6.0.28.
[relation] the opens are exactly where s_i is nonzero; regular coefficients satisfy s_j=h_ij*s_i and h_ii=1.
[status] structure definition [scope] existence of these local regular coefficients is a theorem target, not an input theorem silently assumed. -/
structure LocalData where
  opens : Fin (m + 1) → X.Opens
  mem_open : ∀ (i : Fin (m + 1)) (x : X), x ∈ opens i ↔
    LineBundleSections.fiberValue X F ⊤ x (by simp) (s i) ≠ 0
  coefficient : ∀ i : Fin (m + 1), Fin (m + 1) → Γ(X, opens i)
  normalized : ∀ i : Fin (m + 1), coefficient i i = 1
  represents : ∀ i j : Fin (m + 1),
    F.presheaf.map (homOfLE (show opens i ≤ ⊤ from le_top)).op (s j) =
      coefficient i j • F.presheaf.map (homOfLE (show opens i ≤ ⊤ from le_top)).op (s i)

/-- [source] CLS2011 [locator] affine coordinate description (6.0.5).
[relation] a finite basepoint-free family of sections of an invertible sheaf admits its normalized regular coefficient data.
[status] statement; unproved [scope] existence includes the precise nonvanishing opens and the section equations on those opens. -/
def localDataExistenceStatement : Prop :=
  SheafFoundations.Invertible X F → HasNoBasepoint X F s → Nonempty (LocalData X F s)

/-- [source] CLS2011 [locator] chart cover in the proof of Lemma 6.0.28.
[relation] the coefficient-data opens cover the base when the section family has no basepoint.
[status] proved [scope] derived from the exact fiber nonvanishing condition. -/
theorem localData_cover (L : LocalData X F s) (h : HasNoBasepoint X F s) :
    ∀ x : X, ∃ i : Fin (m + 1), x ∈ L.opens i := by
  intro x
  obtain ⟨i, hi⟩ := h x
  exact ⟨i, (L.mem_open i x).mpr hi⟩

/-- [source] CLS2011 [locator] complex regular functions in (6.0.5).
[relation] the actual structure morphism induces the scalar map from C to regular functions on the open subscheme.
[status] construction [scope] fixes the complex structure rather than allowing an arbitrary field map. -/
def scalarMap (U : X.Opens) : ℂ →+* Γ(U.toScheme, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (U.ι ≫ b).appTop).hom

/-- [source] CLS2011 [locator] the vector (h_i0,...,h_im) in (6.0.5).
[relation] transport the specified regular coefficients to top-open sections of the actual open subscheme.
[status] construction [scope] uses the canonical open inclusion map on sections. -/
def localVector (L : LocalData X F s) (i : Fin (m + 1)) :
    Fin (m + 1) → Γ((L.opens i).toScheme, ⊤) :=
  fun j => ((L.opens i).ι.appLE (L.opens i) ⊤ (by simp)) (L.coefficient i j)

/-- [source] CLS2011 [locator] polynomial evaluation defining the local projective map (6.0.5).
[relation] the actual polynomial ring map sends x_j to h_ij and constants through the given complex structure.
[status] construction [scope] the map is fixed by all its generators. -/
def localPolynomialMap (L : LocalData X F s) (i : Fin (m + 1)) :
    ProjectiveLineBundleData.Polynomial m →+* Γ((L.opens i).toScheme, ⊤) :=
  MvPolynomial.eval₂Hom (scalarMap X b (L.opens i)) (localVector X F s L i)

/-- [source] CLS2011 [locator] h_ii=1 makes (6.0.5) a projective morphism.
[relation] the actual polynomial map sends the irrelevant ideal onto the unit ideal.
[status] proved [scope] the image of x_i is one; x_i is homogeneous of positive degree. -/
theorem localPolynomialMap_irrelevant (L : LocalData X F s) (i : Fin (m + 1)) :
    (HomogeneousIdeal.irrelevant (ProjectiveLineBundleData.grading m)).toIdeal.map
      (localPolynomialMap X b F s L i) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  have hi : MvPolynomial.X i ∈
      (HomogeneousIdeal.irrelevant (ProjectiveLineBundleData.grading m)).toIdeal :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ (by decide : 0 < (1 : ℕ))
      (MvPolynomial.isHomogeneous_X ℂ i)
  have hmap := Ideal.mem_map_of_mem (localPolynomialMap X b F s L i) hi
  simpa [localPolynomialMap, localVector, L.normalized] using hmap

/-- [source] CLS2011 [locator] actual local morphism in (6.0.5).
[relation] the normalized regular coefficients define a genuine scheme morphism to polynomial Proj.
[status] construction [scope] uses the proved irrelevant-ideal condition, not an assumed morphism. -/
def localMap (L : LocalData X F s) (i : Fin (m + 1)) :
    (L.opens i).toScheme ⟶ ProjectiveLineBundleData.Base m :=
  Proj.fromOfGlobalSections (ProjectiveLineBundleData.grading m)
    (localPolynomialMap X b F s L i) (localPolynomialMap_irrelevant X b F s L i)

/-- [source] CLS2011 [locator] Lemma 6.0.28 and (6.0.5)--(6.0.6).
[relation] a unique global projective morphism restricts to the actual prescribed local coefficient maps and respects the complex base.
[status] statement; unproved [scope] includes gluing, uniqueness and base compatibility; a different projective embedding cannot satisfy this target without the required local equations. -/
def projectiveMapStatement (L : LocalData X F s) : Prop :=
  SheafFoundations.Invertible X F → HasNoBasepoint X F s →
    ∃! f : X ⟶ ProjectiveLineBundleData.Base m,
      (∀ i : Fin (m + 1), (L.opens i).ι ≫ f = localMap X b F s L i) ∧
        f ≫ ProjectiveGeometry.projectiveProjection ℂ m = b

/-- [source] CLS2011 [locator] basis s_0,...,s_m of W in Lemma 6.0.28.
[relation] the given basis of the actual global-section subspace determines its actual section family.
[status] construction [scope] scalars come from the fixed structure morphism. -/
def basisSections (W : Submodule ℂ (LineBundleSections.GlobalSections X b F))
    (e : Module.Basis (Fin (m + 1)) ℂ W) : Fin (m + 1) → Γ(F, ⊤) :=
  fun i => LineBundleSections.globalSectionEquiv X b F (e i).val

/-- [source] CLS2011 [locator] the basepoint-free condition on W used in Lemma 6.0.28.
[relation] a subspace has no basepoints exactly when its chosen finite basis has no simultaneous zero.
[status] statement; unproved [scope] uses the actual residue-field evaluation of each section. -/
def basisBasepointStatement (W : Submodule ℂ (LineBundleSections.GlobalSections X b F))
    (e : Module.Basis (Fin (m + 1)) ℂ W) : Prop :=
  LineBundleSections.NoBasepoints X b F W ↔ HasNoBasepoint X F (basisSections X b F W e)

end Toric.FullBook.LinearSystemMaps
