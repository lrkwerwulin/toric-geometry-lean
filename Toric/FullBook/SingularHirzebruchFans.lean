module

public import Toric.FullBook.ToricWallIntersections
public import Toric.FullBook.GlobalOrbitClosures
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # The ORIGINAL modified four-ray surface of CLS Exercise 6.4.7 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ConeFaceStatements
open Toric.PolytopeSupportStatements
open scoped Classical

namespace Toric.FullBook.SingularHirzebruchFans

variable (r : ℕ)

/-- [source] CLS2011 [locator] Exercise6.4.7, not the unrelated Example6.4.7.
[relation] EXACT original modified rays (-r,1),(0,1),(1,0),(0,-1), in source order1,...,4.
[status] construction [scope] Lean labels0,...,3 retain original labels1,...,4. The source domain is r>1; the smooth Hirzebruch ray(-1,r) is NOT substituted. -/
def ray : Fin 4 → Lattice 2 := ![![-(r : ℤ), 1], ![0, 1], ![1, 0], ![0, -1]]

/-- [source] CLS2011 [locator] the unchanged original cyclic adjacency in Exercise6.4.7.
[relation] previous original ray in the exact original clockwise four-cycle.
[status] construction [scope] wrap-around labels are explicit. -/
def previous : Fin 4 → Fin 4 := ![3, 0, 1, 2]

/-- [source] CLS2011 [locator] the unchanged original cyclic adjacency in Exercise6.4.7.
[relation] next original ray in the exact original clockwise four-cycle.
[status] construction [scope] the original fan is changed only by replacing its first vector. -/
def next : Fin 4 → Fin 4 := ![1, 2, 3, 0]

/-- [source] CLS2011 [locator] original adjacent maximal cones in Exercise6.4.7.
[relation] ACTUAL nonnegative hull of the two specified ORIGINAL integral vectors.
[status] construction [scope] no singularity or intersection number defines the cone. -/
def adjacentCone (i j : Fin 4) : Cone 2 :=
  coneOf (fun k : Fin 2 => if k = 0 then ray r i else ray r j)

/-- [source] CLS2011 [locator] the original fan of P_r in Exercise6.4.7.
[relation] a rational fan of EXACTLY ALL faces of the FOUR original adjacent cones, with a bijection onto ALL original native rays.
[status] structure definition [scope] completeness, singularities, smoothness, intersections and numerical classes are NOT fields; existence is a conclusion only in the source r>1 domain. -/
structure Data where
  fan : FiniteRationalFan 2
  cones : ∀ C : Cone 2, C ∈ fan.cones ↔ ∃ i : Fin 4, C.IsFaceOf (adjacentCone r i (next i))
  rays : RayEnumeration fan
  index : Fin rays.count ≃ Fin 4
  rayFormula : ∀ ρ, rays.vector ρ = ray r (index ρ)

variable (A : Data r)

/-- [source] CLS2011 [locator] original ray labels in Exercise6.4.7.
[relation] the exact native original ray index of an ORIGINAL source label.
[status] construction [scope] the labeling is exhaustive and bijective. -/
def rayIndex (i : Fin 4) : Fin A.rays.count := A.index.symm i

/-- [source] CLS2011 [locator] the modified ORIGINAL vectors in Exercise6.4.7.
[relation] every original native primitive ray has EXACTLY its original labeled vector.
[status] proved [scope] no change of lattice or relabeling is hidden. -/
theorem rayIndex_vector (i : Fin 4) : A.rays.vector (rayIndex r A i) = ray r i := by
  simpa only [rayIndex, A.index.apply_symm_apply] using A.rayFormula (rayIndex r A i)

/-- [source] CLS2011 [locator] the four original walls in Exercise6.4.7(c).
[relation] native ORIGINAL walls have EXACT original ray faces and adjacent original full cones, with all original wall supports exhausted.
[status] structure definition [scope] no curve, singular point, relation coefficient, degree or extremality is a field. -/
structure Walls where
  wall : Fin 4 → ToricWalls.Wall A.fan
  faceEq : ∀ i, (wall i).face.val = rayOf (ray r i)
  leftEq : ∀ i, (wall i).left.val = adjacentCone r (previous i) i
  rightEq : ∀ i, (wall i).right.val = adjacentCone r i (next i)
  exhaustive : ∀ W : ToricWalls.Wall A.fan, ∃ i, W.face = (wall i).face

/-- [source] CLS2011 [locator] the complete singular surface fan in Exercise6.4.7.
[relation] the EXACT original fan is complete and simplicial, is NOT smooth, and has all four prescribed original walls.
[status] statement; unproved [scope] these are conclusions under the enclosing source r>1 premise. -/
def fanProperties : Prop := IsComplete A.fan ∧ ToricDivisors.IsSimplicial A.fan ∧
  ¬ IsSmooth A.fan ∧ Nonempty (Walls r A)

/-- [source] CLS2011 [locator] original fan existence in Exercise6.4.7.
[relation] EVERY original r>1 has the exact original modified four-ray fan with its stated properties.
[status] statement; unproved [scope] no fan exists as a requested conclusion outside the printed domain. -/
def existenceStatement : Prop := 1 < r → ∃ A : Data r, fanProperties r A

/-- [source] CLS2011 [locator] a1D1+...+a4D4 in Exercise6.4.7(b).
[relation] transfer EVERY original integer coefficient vector through the exhaustive original native labeling.
[status] construction [scope] coefficient data are not by definition a geometric Cartier divisor. -/
def coefficients (a : Fin 4 → ℤ) : DivisorCoefficients A.rays := fun ρ => a (A.index ρ)

/-- [source] CLS2011 [locator] original affine-cone index computation for Exercise6.4.7(a).
[relation] exact integer determinant of the two ORIGINAL adjacent primitive ray vectors.
[status] construction [scope] geometric singularity is independently defined through the actual structure morphism. -/
def determinant (i : Fin 4) : ℤ :=
  ray r i 0 * ray r (next i) 1 - ray r i 1 * ray r (next i) 0

/-- [source] CLS2011 [locator] original cone determinant calculation in Exercise6.4.7(a).
[relation] the four exact original determinants are (-r,-1,-1,-r).
[status] proved [scope] this is an integer calculation, not the geometric singular-locus comparison. -/
theorem determinants : (fun i : Fin 4 => determinant r i) = ![-(r : ℤ), -1, -1, -(r : ℤ)] := by
  funext i
  fin_cases i <;> simp [determinant, ray, next]

variable (h : HasColimit (chartDiagram ℂ A.fan)) (G : ToricAmbientVarieties.Geometry A.fan h)

/-- [source] CLS2011; Mathlib401d [locator] the actual finite-type complex surface of Exercise6.4.7; locally finite presentation over a noetherian base.
[relation] the ORIGINAL finite-type structure morphism has native local finite presentation.
[status] proved construction [scope] no smoothness or singular-locus statement is assumed. -/
theorem finitePresentation (G : ToricAmbientVarieties.Geometry A.fan h) :
    LocallyOfFinitePresentation (gluedStructureMap ℂ A.fan h) := by
  let : LocallyOfFiniteType (gluedStructureMap ℂ A.fan h) := G.finiteType.1
  infer_instance

/-- [source] CLS2011; Stacks morphisms [locator] singular points in Exercise6.4.7(a); actual smooth locus of a finite-type characteristic-zero variety.
[relation] the complement of the ORIGINAL structure morphism's ACTUAL native smooth locus.
[status] construction [scope] not defined by nonsmooth cone labels or by an assigned pair of points. -/
def singularLocus : Set (gluedFanScheme ℂ A.fan h) :=
  letI := finitePresentation r A h G
  ((gluedStructureMap ℂ A.fan h).smoothLocus : Set (gluedFanScheme ℂ A.fan h))ᶜ

/-- [source] CLS2011 [locator] the original fixed points associated with full cones in Exercise6.4.7(a).
[relation] the ACTUAL mapped monomial-kernel generic point for the EXACT original full cone following wall i.
[status] construction [scope] no arbitrary chosen singular point is supplied; closedness and singularity are conclusions below. -/
def fixedPoint (W : Walls r A) (i : Fin 4) : gluedFanScheme ℂ A.fan h :=
  GlobalOrbitClosures.genericPoint A.fan h (W.wall i).right

/-- [source] CLS2011 [locator] count ALL singular points in Exercise6.4.7(a).
[relation] the ACTUAL entire singular locus consists of EXACTLY TWO distinct closed original fixed points, for cones12 and41; its actual point subtype is finite of cardinal TWO and the original surface is not smooth.
[status] statement; unproved [scope] this concerns ALL actual scheme points, not just a list of nonsmooth cones. The source domain r>1 is supplied by the original closed statement. -/
def singularityStatement (W : Walls r A) : Prop :=
  fixedPoint r A h W 0 ≠ fixedPoint r A h W 3 ∧
  IsClosed ({fixedPoint r A h W 0} : Set (gluedFanScheme ℂ A.fan h)) ∧
  IsClosed ({fixedPoint r A h W 3} : Set (gluedFanScheme ℂ A.fan h)) ∧
  singularLocus r A h G = {fixedPoint r A h W 0, fixedPoint r A h W 3} ∧
  Finite {x : gluedFanScheme ℂ A.fan h // x ∈ singularLocus r A h G} ∧
  Nat.card {x : gluedFanScheme ℂ A.fan h // x ∈ singularLocus r A h G} = 2 ∧
  ¬ Smooth (gluedStructureMap ℂ A.fan h)

/-- [source] CLS2011 [locator] Exercise6.4.7(a) from the ORIGINAL modified four rays.
[relation] every original r>1 supplies the exact fan, actual original geometry and all four original wall supports, with the actual TWO-point singular-locus conclusion for EVERY such wall realization.
[status] statement; unproved [scope] only original r is input; all fan/geometry/wall data and desired geometric properties are conclusions. -/
def originalInputStatement : Prop := 1 < r → ∃ A : Data r,
  fanProperties r A ∧ ∃ h : HasColimit (chartDiagram ℂ A.fan),
    ∃ G : ToricAmbientVarieties.Geometry A.fan h,
      ∀ W : Walls r A, singularityStatement r A h G W

end Toric.FullBook.SingularHirzebruchFans
