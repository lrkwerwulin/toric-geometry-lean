module

public import Toric.FullBook.CoxTwists
public import Toric.FullBook.ProjectiveGeometry
public import Mathlib.Algebra.MvPolynomial.Rename

/-! # The specified positive-dimensional projective Cox presentation -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements

namespace Toric.FullBook.ProjectiveCoxPresentation

variable (n : ℕ)

/-- [source] CLS2011 [locator] Examples 5.3.8 and 5.4.2.
[relation] u_0 is minus the sum of the standard basis; u_(j+1) is the jth basis vector.
[status] construction [scope] these formulas alone also make sense in rank zero; the projective Cox presentation below requires positive dimension. -/
def ray (i : Fin (n + 1)) : Lattice n :=
  fun j => if i = 0 then -1 else if i.val = j.val + 1 then 1 else 0

theorem ray_zero : ray n 0 = fun _ => -1 := by
  funext j
  simp [ray]

/-- [source] CLS2011 [locator] the standard projective fan in Example 5.4.2.
[relation] the actual cone spanned by a specified subset of the standard projective ray vectors.
[status] construction [scope] includes the zero cone from the empty subset. -/
def cone (I : Finset (Fin (n + 1))) : Cone n := coneOf (fun i : I => ray n i.val)

/-- [source] CLS2011 [locator] standard projective fan used in Examples 5.3.8 and 5.4.2.
[relation] all cones spanned by proper subsets of the n+1 specified rays.
[status] construction [scope] this fixes the fan combinatorics before any existence or scheme comparison is assumed. -/
def cones : Set (Cone n) := {C | ∃ I : Finset (Fin (n + 1)), I ≠ Finset.univ ∧ C = cone n I}

/-- [source] CLS2011 [locator] Example 5.3.8, the projective Cox presentation.
[relation] an actual fan with exactly the specified cones, its primitive ray indexing, the class-group generator, and its scheme comparison with polynomial Proj.
[status] definition [scope] positive dimension is explicit; P^0 has no toric rays and is not assigned an artificial Cox variable. -/
structure Data where
  positive : 0 < n
  fan : FiniteRationalFan n
  cones_eq : (fan.cones : Set (Cone n)) = cones n
  rays : RayEnumeration fan
  index : Fin rays.count ≃ Fin (n + 1)
  ray_formula : ∀ i, rays.vector i = ray n (index i)
  noTorus : CoxRing.NoTorusFactor rays
  classEquiv : CoxRing.DegreeGroup rays ≃+ ℤ
  class_variable : ∀ i, classEquiv (CoxGrading.weight rays i) = 1
  colimit : HasColimit (chartDiagram ℂ fan)
  openCharts : chartOpenImmersionStatement ℂ fan colimit
  coverCharts : chartCoverStatement ℂ fan colimit
  spaceIso : gluedFanScheme ℂ fan colimit ≅ ProjectiveGeometry.projectiveSpace ℂ n
  base_compatibility : spaceIso.hom ≫ ProjectiveGeometry.projectiveProjection ℂ n = gluedStructureMap ℂ fan colimit

/-- [source] CLS2011 [locator] Example 5.3.8.
[relation] the specified Cox presentation exists for positive-dimensional projective space.
[status] statement; unproved [scope] all fan, class-group and scheme identifications are conclusions in the data, not silently chosen structures. -/
def existenceStatement : Prop := 0 < n → Nonempty (Data n)

/-- [source] CLS2011 [locator] S=C[x_0,...,x_n] in Example 5.3.8.
[relation] the actual polynomial-algebra isomorphism reindexing the Cox variables by their specified projective indices.
[status] proved construction [scope] the coefficient field is preserved. -/
def coordinateEquiv (D : Data n) : CoxRing.Ring D.rays ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
  MvPolynomial.renameEquiv ℂ D.index

/-- [source] CLS2011 [locator] standard variables in Example 5.3.8.
[relation] the coordinate isomorphism sends each actual Cox variable to the specified projective variable.
[status] proved [scope] no independent polynomial isomorphism is used. -/
theorem coordinateEquiv_X (D : Data n) (i : Fin D.rays.count) :
    coordinateEquiv n D (MvPolynomial.X i) = MvPolynomial.X (D.index i) := by
  simp [coordinateEquiv]

/-- [source] CLS2011 [locator] standard grading in Example 5.3.8.
[relation] the actual coefficient-class grading corresponds to the standard total-degree grading through the specified coordinate and class isomorphisms.
[status] statement; unproved [scope] the set equality fixes the maps and every homogeneous polynomial, not only dimensions. -/
def degreePieceStatement (D : Data n) (d : ℕ) : Prop :=
  coordinateEquiv n D '' (CoxGrading.piece D.rays (D.classEquiv.symm (d : ℤ)) : Set (CoxRing.Ring D.rays)) =
    (ProjectiveGeometry.projectiveGrading ℂ n d : Set (MvPolynomial (Fin (n + 1)) ℂ))

end Toric.FullBook.ProjectiveCoxPresentation
