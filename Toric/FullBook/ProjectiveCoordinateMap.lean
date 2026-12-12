module

public import Toric.FullBook.ProjectiveGeometry
public import Mathlib.Basic.Complex.Basic

/-! # Actual projective morphisms from a covering family of global coordinates

Only a cover by the nonvanishing loci is required. The coordinates need not
generate the unit ideal in the ring of global functions of a nonaffine scheme.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TopologicalSpace TopologicalSpace.Opens
attribute [local instance] MvPolynomial.gradedAlgebra

namespace Toric.FullBook.ProjectiveCoordinateMap

variable (s : ℕ)

/-- [source] CLS2011; Stacks constructions [locator] coordinates in Proposition 5.4.7 and projective space.
[relation] the actual polynomial algebra on s homogeneous coordinates.
[status] construction [scope] s is a coordinate count, without truncated subtraction in the type. -/
abbrev CoordinateRing := MvPolynomial (Fin s) ℂ

/-- [source] CLS2011; Stacks constructions [locator] standard grading of projective coordinates.
[relation] the ordinary nonnegative-degree grading on the specified polynomial algebra.
[status] construction [scope] unrelated Cox class degrees are not used as projective coordinate degrees. -/
abbrev grading := MvPolynomial.homogeneousSubmodule (Fin s) ℂ

/-- [source] CLS2011; Stacks constructions [locator] target projective space in Proposition 5.4.7.
[relation] the actual Proj of the standard polynomial grading.
[status] construction [scope] for s>0 this is P^(s-1); s=0 is the empty Proj. -/
def target : Scheme := Proj (grading s)

/-- [source] CLS2011 [locator] projective coordinate charts in Proposition 5.4.7.
[relation] the ith coordinate is homogeneous of degree one.
[status] proved [scope] supplies the actual Proj chart construction. -/
theorem coordinateDegree (i : Fin s) : MvPolynomial.X i ∈ grading s 1 :=
  MvPolynomial.isHomogeneous_X ℂ i

variable {s} {X : Scheme} (F : CoordinateRing s →+* Γ(X, ⊤))

/-- [source] CLS2011 [locator] nonvanishing loci of the coordinates in Proposition 5.4.7.
[relation] the actual basic open of the ith specified global section.
[status] construction [scope] an open of the source scheme, not just its closed complex points. -/
def coordinateOpen (i : Fin s) : X.Opens := X.basicOpen (F (MvPolynomial.X i))

/-- [source] CLS2011 [locator] local construction of the projective morphism from coordinates.
[relation] the canonical map D(F_i) to D_+(Y_i), followed by its actual open immersion into Proj.
[status] construction [scope] Mathlib's map uses the ordinary and homogeneous localization maps on actual structure sheaves. -/
def localMap (i : Fin s) : (coordinateOpen F i).toScheme ⟶ target s :=
  Proj.toBasicOpenOfGlobalSections (grading s) F rfl (by decide : 0 < 1)
      (coordinateDegree s i) ≫ (Proj.basicOpen (grading s) (MvPolynomial.X i)).ι

/-- [source] CLS2011 [locator] absence of common zeros in Proposition 5.4.7.
[relation] the specified coordinate nonvanishing opens cover the entire source scheme.
[status] definition [scope] does not replace this condition by generation of the unit ideal of global sections. -/
abbrev Covers : Prop := IsOpenCover (coordinateOpen F)

/-- [source] CLS2011 [locator] gluing the coordinate maps in Proposition 5.4.7.
[relation] the actual open cover supplied by the coordinate opens.
[status] construction [scope] every covering map is the canonical open-subscheme inclusion. -/
def cover (h : Covers F) : X.OpenCover := X.openCoverOfIsOpenCover (coordinateOpen F) h

/-- [source] CLS2011 [locator] compatibility of local projective coordinates in Proposition 5.4.7.
[relation] the specified local morphisms agree on their actual scheme-theoretic overlaps.
[status] proved [scope] follows from homogeneous-localization compatibility on the product coordinate. -/
theorem localMap_compatible (h : Covers F) (i j : Fin s) :
    pullback.fst ((cover F h).f i) ((cover F h).f j) ≫ localMap F i =
      pullback.snd ((cover F h).f i) ((cover F h).f j) ≫ localMap F j := by
  let e : pullback ((cover F h).f i) ((cover F h).f j) ≅
      (X.basicOpen (F (MvPolynomial.X i * MvPolynomial.X j))).toScheme :=
    (isPullback_opens_inf _ _).isoPullback.symm ≪≫ X.isoOfEq (by simp [coordinateOpen])
  rw [← cancel_epi e.inv]
  simp only [e, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd]
  have hp : (MvPolynomial.X i * MvPolynomial.X j : CoordinateRing s) ∈ grading s 2 :=
    SetLike.GradedMul.mul_mem (A := grading s) (coordinateDegree s i) (coordinateDegree s j)
  trans Proj.toBasicOpenOfGlobalSections (grading s) F
      (t := MvPolynomial.X i * MvPolynomial.X j)
      (x := F (MvPolynomial.X i * MvPolynomial.X j)) (d := 2) rfl (by decide) hp ≫
        (Proj.basicOpen (grading s) (MvPolynomial.X i * MvPolynomial.X j)).ι
  · simpa [cover, coordinateOpen, localMap, Scheme.isoOfEq_inv] using
      (Proj.homOfLE_toBasicOpenOfGlobalSections_ι (grading s) F
        (t := MvPolynomial.X i) (t' := MvPolynomial.X i * MvPolynomial.X j)
        (x := F (MvPolynomial.X i)) (x' := F (MvPolynomial.X i * MvPolynomial.X j))
        (d := 1) (d' := 2) (hd := coordinateDegree s i) (hd' := hp)
        rfl rfl (coordinateDegree s j))
  · simpa [cover, coordinateOpen, localMap, Scheme.isoOfEq_inv] using
      (Proj.homOfLE_toBasicOpenOfGlobalSections_ι (grading s) F
        (t := MvPolynomial.X j) (t' := MvPolynomial.X i * MvPolynomial.X j)
        (x := F (MvPolynomial.X j)) (x' := F (MvPolynomial.X i * MvPolynomial.X j))
        (d := 1) (d' := 2) (hd := coordinateDegree s j) (hd' := hp)
        (mul_comm (MvPolynomial.X j) (MvPolynomial.X i)) (add_comm 1 1)
        (coordinateDegree s i)).symm

/-- [source] CLS2011; Stacks constructions [locator] projective map from nonvanishing coordinates, Proposition 5.4.7.
[relation] the actual scheme morphism obtained by gluing the specified localization maps.
[status] proved construction [scope] the only hypothesis is the explicit coordinate-open cover. -/
def morphism (h : Covers F) : X ⟶ target s :=
  (cover F h).glueMorphisms (localMap F) (localMap_compatible F h)

/-- [source] CLS2011 [locator] coordinate-chart formula for the projective map.
[relation] restricting the constructed morphism to a coordinate open gives the prescribed local map.
[status] proved [scope] equality of actual scheme morphisms. -/
theorem morphism_local (h : Covers F) (i : Fin s) :
    (coordinateOpen F i).ι ≫ morphism F h = localMap F i :=
  (cover F h).ι_glueMorphisms (localMap F) (localMap_compatible F h) i

/-- [source] CLS2011 [locator] uniqueness of a projective morphism with fixed local coordinate maps.
[relation] the actual glued morphism is determined by its canonical restrictions.
[status] proved [scope] no quotient of arbitrary set maps is used. -/
theorem morphism_unique (h : Covers F) (g : X ⟶ target s)
    (hg : ∀ i : Fin s, (coordinateOpen F i).ι ≫ g = localMap F i) : g = morphism F h := by
  apply (cover F h).hom_ext
  intro i
  exact (hg i).trans (morphism_local F h i).symm

/-- [source] CLS2011 [locator] nonvanishing coordinates of the glued morphism.
[relation] the inverse image of each standard projective open is the corresponding source basic open.
[status] statement; unproved [scope] formulated for all scheme points, including nonclosed points. -/
def preimageStatement (h : Covers F) : Prop :=
  ∀ i : Fin s, morphism F h ⁻¹ᵁ Proj.basicOpen (grading s) (MvPolynomial.X i) = coordinateOpen F i

end Toric.FullBook.ProjectiveCoordinateMap
