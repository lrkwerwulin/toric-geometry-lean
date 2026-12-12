module

public import Toric.FullBook.PolytopeProjectiveScheme
public import Toric.FullBook.ProjectivePointSchemes

/-! # Actual polynomial-Proj complex points from homogeneous coordinates

The coordinate count is s, including the empty s=0 boundary. Normalizing at
an actual nonzero coordinate constructs the map directly by the native
projective-coordinate cover; it does not need a chosen inverse P0 map.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory AlgebraicGeometry
open Toric.CLS.Chapter02
attribute [local instance] MvPolynomial.gradedAlgebra

namespace Toric.FullBook.ProjectiveCoordinatePoints

/-- [source] CLS2011; Stacks constructions [locator] complex points of projective space.
[relation] SAME native nonzero-vector/C-unit quotient with exact coordinate count s.
[status] construction reuse [scope] no truncated dimension in the point type; s=0 has no such points. -/
abbrev Points (s : ℕ) := ProjectivePoint s

/-- [source] CLS2011 [locator] actual polynomial projective space for s homogeneous coordinates.
[relation] SAME standard polynomial Proj as the coordinate-morphism construction.
[status] construction reuse [scope] no arbitrary projective-space scheme. -/
abbrev space (s : ℕ) := ProjectiveCoordinateMap.target s

/-- [source] CLS2011; Stacks constructions [locator] original complex base of polynomial Proj.
[relation] actual standard degreeZERO constants/Proj structure map.
[status] construction reuse [scope] exact generic coordinate-count map already used in5.4.7. -/
abbrev base (s : ℕ) := PolytopeProjectiveScheme.targetToBase s

/-- [source] CLS2011 [locator] a projective point has a nonzero homogeneous coordinate.
[relation] every actual nonzero coordinate vector has an actual nonzero entry.
[status] proved [scope] arbitrary coordinate count and every original vector. -/
theorem exists_nonzero {s : ℕ} (v : Fin s → ℂ) (hv : v ≠ 0) : ∃ j, v j ≠ 0 := by
  classical
  by_contra h
  apply hv
  funext i
  by_contra hi
  exact h ⟨i,hi⟩

/-- [source] CLS2011 [locator] normalizing actual homogeneous coordinates.
[relation] choose ONLY an actual nonzero coordinate of SAME original vector.
[status] construction [scope] independent-of-pivot conclusion is a separate output, not a choice of arbitrary point/model. -/
def pivot {s : ℕ} (v : Fin s → ℂ) (hv : v ≠ 0) : Fin s :=
  Classical.choose (exists_nonzero v hv)

/-- [source] CLS2011 [locator] normalization of nonzero homogeneous coordinate.
[relation] specified pivot coordinate is actually nonzero.
[status] proved [scope] directly from actual vector, no geometric comparison assumption. -/
theorem pivot_ne_zero {s : ℕ} (v : Fin s → ℂ) (hv : v ≠ 0) : v (pivot v hv) ≠ 0 :=
  Classical.choose_spec (exists_nonzero v hv)

/-- [source] CLS2011; Mathlib401d [locator] actual complex constants on SpecC.
[relation] canonical Gamma-Spec isomorphism sends original complex scalar to its actual global section.
[status] construction [scope] no field automorphism or free scalar structure. -/
def sections : ℂ →+* Γ(Spec (CommRingCat.of ℂ), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom

/-- [source] CLS2011; Stacks constructions [locator] homogeneous point with jth coordinate normalized toONE.
[relation] Xi maps to actual section of SAME original ratio v_i/v_j.
[status] construction [scope] every original coordinate retained, no reindexing. -/
def coordinateMap {s : ℕ} (v : Fin s → ℂ) (j : Fin s) :
    MvPolynomial (Fin s) ℂ →+* Γ(Spec (CommRingCat.of ℂ), ⊤) :=
  MvPolynomial.eval₂Hom sections (fun i => sections (v i/v j))

/-- [source] CLS2011; Stacks constructions [locator] actual coordinate cover defining a SpecC projective point.
[relation] the native basic open of SAME normalized nonzero coordinate covers ALL SpecC.
[status] proved [scope] actual sectionONE; no desired projective-space comparison premise. -/
theorem coordinateMap_cover {s : ℕ} (v : Fin s → ℂ) (j : Fin s) (hj : v j ≠ 0) :
    ProjectiveCoordinateMap.Covers (coordinateMap v j) := by
  change (⨆ i, ProjectiveCoordinateMap.coordinateOpen (coordinateMap v j) i) = ⊤
  have h0 : ProjectiveCoordinateMap.coordinateOpen (coordinateMap v j) j = ⊤ := by
    simp [ProjectiveCoordinateMap.coordinateOpen,coordinateMap,div_self hj]
  apply top_unique
  rw [← h0]
  exact le_iSup (ProjectiveCoordinateMap.coordinateOpen (coordinateMap v j)) j

/-- [source] CLS2011; Stacks constructions [locator] actual SpecC point defined by nonzero homogeneous vector.
[relation] native projective morphism glued from SAME normalized coordinate sections.
[status] construction [scope] no P0-isomorphism hypothesis or arbitrary point-valued function. -/
def vectorPoint {s : ℕ} (v : Fin s → ℂ) (hv : v ≠ 0) :
    Spec (CommRingCat.of ℂ) ⟶ space s :=
  ProjectiveCoordinateMap.morphism (coordinateMap v (pivot v hv))
    (coordinateMap_cover v (pivot v hv) (pivot_ne_zero v hv))

/-- [source] CLS2011; Stacks constructions [locator] native projective quotient point as an actual SpecC morphism.
[relation] SAME actual homogeneous quotient representative sent by specified coordinate morphism.
[status] construction [scope] representative/pivot independence and actual C-base compatibility are desired outputs below. -/
def point {s : ℕ} (p : Points s) : Spec (CommRingCat.of ℂ) ⟶ space s :=
  vectorPoint p.rep p.rep_ne_zero

/-- [source] Stacks constructions [locator] complex-valued points of polynomial projective space.
[relation] ALL actual SpecC morphisms over SAME original complex structure.
[status] construction [scope] excludes nontrivial coefficient-field endomorphisms and arbitrary scheme primes. -/
abbrev CPoints (s : ℕ) := {q : Spec (CommRingCat.of ℂ) ⟶ space s //
  q ≫ base s = 𝟙 (Spec (CommRingCat.of ℂ))}

/-- [source] Stacks constructions [locator] original complex base of actual homogeneous points.
[relation] SAME constructed coordinate morphisms preserve SpecC base.
[status] definition of comparison requirement [scope] actual base law is an output of comparisonStatement. -/
def OverBase (s : ℕ) : Prop := ∀ p : Points s,
  point p ≫ base s = 𝟙 (Spec (CommRingCat.of ℂ))

/-- [source] Stacks constructions [locator] homogeneous quotient versus ALL original complex points.
[relation] SAME specified map packaged using its actual C-base law.
[status] conditional construction [scope] the base law and bijection are main outputs, not source-model inputs. -/
def cPoint {s : ℕ} (hb : OverBase s) (p : Points s) : CPoints s := ⟨point p,hb p⟩

/-- [source] CLS2011; Stacks constructions [locator] homogeneous coordinates and polynomial Proj complex points.
[relation] fixed actual coordinate morphism gives a bijection onto ALL overC points and is independent of EVERY representative and EVERY nonzero pivot.
[status] statement; unproved [scope] zero coordinate-count boundary included; actual base/bijection/independence are outputs, no free successful comparison model. -/
def comparisonStatement (s : ℕ) : Prop := ∃ hb : OverBase s,
  Function.Bijective (cPoint hb) ∧
  (∀ (v : Fin s → ℂ) (hv : v ≠ 0), point (Projectivization.mk ℂ v hv) = vectorPoint v hv) ∧
  ∀ (v : Fin s → ℂ) (hv : v ≠ 0) (j : Fin s) (hj : v j ≠ 0),
    vectorPoint v hv = ProjectiveCoordinateMap.morphism (coordinateMap v j) (coordinateMap_cover v j hj)

/-- [source] CLS2011; Mathlib401d [locator] compatibility with fixed earlier canonical-P0 homogeneous point construction.
[relation] on SAME n+1 coordinates, new direct coordinate map agrees with SAME previous canonical P0 inverse-based map.
[status] statement; unproved [scope] every actual canonical-P0 isomorphism proof; frozen earlier modules unchanged. -/
def frozenComparisonStatement (n : ℕ) : Prop :=
  ∀ (h0 : IsIso (ProjectiveGeometry.projectiveProjection ℂ 0)) (p : Points (n+1)),
    point p = ProjectivePointSchemes.point h0 p

end Toric.FullBook.ProjectiveCoordinatePoints
