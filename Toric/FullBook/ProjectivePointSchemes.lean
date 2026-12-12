module

public import Toric.FullBook.ProjectiveMatrixMaps
public import Toric.CLS.Chapter02.ProjectiveCoordinates
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Analysis.Complex.Basic

/-! # Actual homogeneous complex points and their SPECIFIED polynomial-Proj morphisms -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory AlgebraicGeometry

namespace Toric.FullBook.ProjectivePointSchemes

attribute [local instance] MvPolynomial.gradedAlgebra

/-- [source] CLS2011 [locator] homogeneous coordinates in2.0 and3.2.1.
[relation] native nonzero-vector/unit-homothety quotient with its native complex quotient topology.
[status] definition reuse [scope] n+1 ORIGINAL coordinates, not all scheme primes or an arbitrary point set. -/
abbrev Points (n : ℕ) := Projectivization ℂ (Fin (n+1) → ℂ)

/-- [source] CLS2011 [locator] actual polynomial homogeneous coordinates,3.2.1.
[relation] original standard total-degree grading on s complex variables.
[status] definition reuse [scope] same original scalars and degree-one coordinates. -/
abbrev grading (s : ℕ) := ProjectiveMatrixMaps.grading ℂ s

/-- [source] CLS2011 [locator] homogeneous vector v as a projective point,2.0/3.2.1.
[relation] each ORIGINAL X_i maps to v_i*Y in the one-variable standard graded polynomial ring.
[status] construction [scope] fixed BEFORE descent/bijection/base comparisons; zero vectors also have this actual algebra map. -/
def polynomialMap {n : ℕ} (v : Fin (n+1) → ℂ) :
    MvPolynomial (Fin (n+1)) ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (v i) * MvPolynomial.X 0)

/-- [source] CLS2011 [locator] actual original projective coordinate map,3.2.1.
[relation] EVERY original variable has exactly its specified linear image.
[status] proved [scope] no arbitrary projective point map. -/
@[simp] theorem polynomialMap_X {n : ℕ} (v : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    polynomialMap v (MvPolynomial.X i) = MvPolynomial.C (v i)*MvPolynomial.X 0 := by
  simp [polynomialMap]

/-- [source] CLS2011 [locator] original complex base in homogeneous coordinates,3.2.1.
[relation] SAME actual polynomial coordinate map fixes every complex scalar.
[status] proved [scope] C-algebra map, not arbitrary coefficient endomorphism. -/
@[simp] theorem polynomialMap_C {n : ℕ} (v : Fin (n+1) → ℂ) (c : ℂ) :
    polynomialMap v (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [polynomialMap]

/-- [source] CLS2011 [locator] original homogeneous degree used by projective points,2.0/3.2.1.
[relation] specified map preserves EVERY actual homogeneous degree.
[status] proved [scope] degree compatibility is not supplied as a free certificate. -/
theorem polynomialMap_homogeneous {n k : ℕ} (v : Fin (n+1) → ℂ)
    {p : MvPolynomial (Fin (n+1)) ℂ} (hp : p.IsHomogeneous k) :
    (polynomialMap v p).IsHomogeneous k := by
  simpa only [polynomialMap, one_mul] using
    hp.aeval (fun i => MvPolynomial.C (v i)*MvPolynomial.X (0 : Fin 1))
      (fun i => MvPolynomial.isHomogeneous_C_mul_X (v i) (0 : Fin 1))

/-- [source] CLS2011 [locator] actual homogeneous coordinate map defining a complex Proj point,3.2.1.
[relation] SAME explicitly specified polynomial map bundled in native graded-ring interface.
[status] construction [scope] all original coordinate/scalar/degree laws are proved. -/
def gradedMap {n : ℕ} (v : Fin (n+1) → ℂ) : (grading (n+1)) →+*ᵍ grading 1 where
  __ := (polynomialMap v).toRingHom
  map_mem hp := polynomialMap_homogeneous v hp

/-- [source] CLS2011 [locator] choosing a nonzero original coordinate,2.0/3.2.1.
[relation] actual polynomial section Y maps to v_j inverse times ORIGINAL X_j.
[status] construction [scope] right-inverse result requires v_j nonzero; no arbitrary affine chart map. -/
def sectionPolynomial {n : ℕ} (v : Fin (n+1) → ℂ) (j : Fin (n+1)) :
    MvPolynomial (Fin 1) ℂ →ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ :=
  MvPolynomial.aeval (fun _ => MvPolynomial.C ((v j)⁻¹)*MvPolynomial.X j)

/-- [source] CLS2011 [locator] original normalized nonzero chart coordinate,2.0/3.2.1.
[relation] actual original section preserves every homogeneous degree.
[status] proved [scope] no inverse/irrelevant-ideal conclusion assumed. -/
theorem sectionPolynomial_homogeneous {n k : ℕ} (v : Fin (n+1) → ℂ) (j : Fin (n+1))
    {p : MvPolynomial (Fin 1) ℂ} (hp : p.IsHomogeneous k) :
    (sectionPolynomial v j p).IsHomogeneous k := by
  simpa only [sectionPolynomial, one_mul] using
    hp.aeval (fun _ : Fin 1 => MvPolynomial.C ((v j)⁻¹)*MvPolynomial.X j)
      (fun _ => MvPolynomial.isHomogeneous_C_mul_X ((v j)⁻¹) j)

/-- [source] CLS2011 [locator] original chart normalization and Proj point,2.0/3.2.1.
[relation] actual degree-preserving section map in the native graded-ring interface.
[status] construction [scope] same original coordinate j and same inverse scalar. -/
def sectionMap {n : ℕ} (v : Fin (n+1) → ℂ) (j : Fin (n+1)) :
    (grading 1) →+*ᵍ grading (n+1) where
  __ := (sectionPolynomial v j).toRingHom
  map_mem hp := sectionPolynomial_homogeneous v j hp

/-- [source] CLS2011 [locator] actual nonzero chart normalization,2.0/3.2.1.
[relation] SAME polynomial maps give a right inverse on EVERY polynomial when the original chosen coordinate is nonzero.
[status] proved [scope] not just equality on one selected point. -/
theorem polynomialMap_section {n : ℕ} (v : Fin (n+1) → ℂ) (j : Fin (n+1)) (hj : v j ≠ 0) :
    (polynomialMap v).comp (sectionPolynomial v j) = AlgHom.id ℂ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [sectionPolynomial, polynomialMap, ← mul_assoc, ← MvPolynomial.C_mul, hj]

/-- [source] CLS2011 [locator] actual irrelevant-ideal condition for a nonzero projective vector,2.0/3.2.1.
[relation] specified graded polynomial map induces a genuine native Proj morphism.
[status] proved [scope] derived from actual nonzero original vector and its original polynomial right inverse; no desired point/model comparison as a premise. -/
theorem irrelevant_le_map {n : ℕ} (v : Fin (n+1) → ℂ) (hv : v ≠ 0) :
    HomogeneousIdeal.irrelevant (grading 1) ≤
      (HomogeneousIdeal.irrelevant (grading (n+1))).map (gradedMap v) := by
  classical
  have hj : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨j, hj⟩ := hj
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro k hk p hp
  have hpre := HomogeneousIdeal.mem_irrelevant_of_mem _ hk ((sectionMap v j).map_mem hp)
  have hm := Ideal.mem_map_of_mem (gradedMap v).toRingHom hpre
  change polynomialMap v (sectionPolynomial v j p) ∈ _ at hm
  have he : polynomialMap v (sectionPolynomial v j p) = p :=
    congrArg (fun f : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ => f p)
      (polynomialMap_section v j hj)
  rw [he] at hm
  exact hm

/-- [source] CLS2011 [locator] actual projective homogeneous point,2.0/3.2.1; Stacks polynomial Proj.
[relation] ACTUAL SpecC -> P^n is inverse of the FIXED P^0 projection followed by Proj of SAME X_i->v_i*Y map.
[status] construction conditional on actual canonical P0 projection being an isomorphism [scope] that exact witness is an OUTPUT of comparisonStatement, not an assumed point bijection or arbitrary SpecC/P0 equivalence. -/
def vectorPoint {n : ℕ} (h0 : IsIso (ProjectiveGeometry.projectiveProjection ℂ 0))
    (v : Fin (n+1) → ℂ) (hv : v ≠ 0) :
    Spec (CommRingCat.of ℂ) ⟶ ProjectiveGeometry.projectiveSpace ℂ n :=
  letI := h0
  inv (ProjectiveGeometry.projectiveProjection ℂ 0) ≫ Proj.map (gradedMap v) (irrelevant_le_map v hv)

/-- [source] CLS2011 [locator] original actual projective homogeneous point in3.2.1.
[relation] fixed canonical native scheme map of the native projective quotient representative.
[status] construction [scope] independence from EVERY original representative is an explicit OUTPUT, not silently assumed. -/
def point {n : ℕ} (h0 : IsIso (ProjectiveGeometry.projectiveProjection ℂ 0)) (p : Points n) :
    Spec (CommRingCat.of ℂ) ⟶ ProjectiveGeometry.projectiveSpace ℂ n :=
  vectorPoint h0 p.rep p.rep_ne_zero

/-- [source] CLS2011 [locator] original projective complex points,3.2.1.
[relation] ACTUAL SpecC morphisms over SAME fixed original projective complex structure map.
[status] definition [scope] excludes arbitrary field endomorphisms and all nonclosed scheme primes. -/
abbrev CPoints (n : ℕ) := {p : Spec (CommRingCat.of ℂ) ⟶ ProjectiveGeometry.projectiveSpace ℂ n //
  p ≫ ProjectiveGeometry.projectiveProjection ℂ n = 𝟙 _}

/-- [source] CLS2011 [locator] actual complex-base compatibility of homogeneous points,3.2.1.
[relation] SAME explicitly built native point map commutes with SAME original complex base.
[status] statement; unproved [scope] actual maps fixed BEFORE any bijection claim. -/
def OverBase (n : ℕ) (h0 : IsIso (ProjectiveGeometry.projectiveProjection ℂ 0)) : Prop :=
  ∀ p : Points n, point h0 p ≫ ProjectiveGeometry.projectiveProjection ℂ n = 𝟙 _

/-- [source] CLS2011 [locator] homogeneous points as actual projective scheme C-points,3.2.1.
[relation] SAME fixed native map packaged with actual base compatibility.
[status] construction conditional on actual base law [scope] both canonical-P0/base-law witnesses are main OUTPUTS. -/
def cPoint {n : ℕ} (h0 : IsIso (ProjectiveGeometry.projectiveProjection ℂ 0)) (hb : OverBase n h0)
    (p : Points n) : CPoints n := ⟨point h0 p, hb p⟩

/-- [source] CLS2011 [locator] actual homogeneous quotient/standard polynomial Proj comparison needed in3.2.1.
[relation] exact canonical P0 projection, EVERY native quotient representative and ALL actual overC projective morphisms.
[status] statement; unproved [scope] ALL desired isomorphism/base/bijection/representative comparisons are OUTPUTS; no arbitrary projective point model or free equivalence is assumed. -/
def comparisonStatement (n : ℕ) : Prop :=
  IsIso (ProjectiveGeometry.projectiveProjection ℂ 0) ∧
  ∀ h0 : IsIso (ProjectiveGeometry.projectiveProjection ℂ 0),
    (∃ hb : OverBase n h0, Function.Bijective (cPoint h0 hb)) ∧
    ∀ (v : Fin (n+1) → ℂ) (hv : v ≠ 0),
      point h0 (Projectivization.mk ℂ v hv) = vectorPoint h0 v hv

end Toric.FullBook.ProjectivePointSchemes
