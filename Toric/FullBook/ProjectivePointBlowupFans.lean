module

public import Toric.FullBook.ProjectiveFiberLattice
public import Toric.FullBook.FanMorphisms
public import Toric.FullBook.PrimitiveRelations
public import Toric.FullBook.ToricWalls

/-! # The exact original star subdivision for a fixed-point blowup of projective space -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements
open scoped BigOperators Classical

namespace Toric.FullBook.ProjectivePointBlowupFans

/-- [source] CLS2011 [locator] the rank-two Picard setting of Exercise6.4.6.
[relation] original projective dimension n=s+2, retaining ALL dimensions n>=2.
[status] construction [scope] the raw rank-two conclusion cannot include the blowup of a Cartier point on P1. The printed dimensional context and lower-dimensional reading are reviewed separately; this is not claimed an author erratum. -/
abbrev dimension (s : ℕ) : ℕ := s + 2

variable (s : ℕ) (κ : Fin (dimension s + 1))

/-- [source] CLS2011 [locator] original projective rays used to compute Exercise6.4.6.
[relation] the SAME native projective quotient rays v0=(-1,...,-1),v_(i+1)=e_i in original Z^n.
[status] construction [scope] preserves original lattice coordinates and all n+1 projective labels. -/
def baseRay : Fin (dimension s + 1) → Lattice (dimension s) := ProjectiveFiberLattice.ray (dimension s)

/-- [source] CLS2011 [locator] original projective fan relation underlying Exercise6.4.6.
[relation] the sum of ALL ORIGINAL projective primitive rays is zero.
[status] proved [scope] exact integral lattice equation, not an asserted primitive numerical class. -/
theorem base_sum : ∑ i : Fin (dimension s + 1), baseRay s i = 0 := by
  ext k
  simp [baseRay, Fin.sum_univ_succ, ProjectiveFiberLattice.ray_zero,
    ProjectiveFiberLattice.ray_succ, Pi.single_apply]

/-- [source] CLS2011 [locator] new ray in the star subdivision for Exercise6.4.6.
[relation] the ORIGINAL new integral vector w=-v_kappa, the sum of all original rays of the center cone.
[status] construction [scope] kappa ranges over EVERY original fixed-point maximal cone; not only the first coordinate point is selected. -/
def exceptionalRay : Lattice (dimension s) := -baseRay s κ

/-- [source] CLS2011 [locator] original center-cone ray sum for Exercise6.4.6.
[relation] ALL original rays except v_kappa sum to EXACTLY the new original vector w.
[status] proved [scope] preserves every original coefficient ONE in the star subdivision relation. -/
theorem center_sum : (∑ i ∈ Finset.univ.erase κ, baseRay s i) = exceptionalRay s κ := by
  have h := Finset.sum_erase_add Finset.univ (fun i => baseRay s i) (Finset.mem_univ κ)
  rw [base_sum] at h
  exact eq_neg_of_add_eq_zero_left h

/-- [source] CLS2011 [locator] original and exceptional ray labels in Exercise6.4.6.
[relation] original n+1 labels plus ONE distinct exceptional label.
[status] construction [scope] the new ray is not confused with an old projective coordinate ray. -/
abbrev RayLabel := Fin (dimension s + 1) ⊕ Unit

/-- [source] CLS2011 [locator] all original rays in the fixed-point blowup computation of Exercise6.4.6.
[relation] the exact original projective vectors and the EXACT original added vector w.
[status] construction [scope] all original labels remain in the same integral lattice. -/
def ray : RayLabel s → Lattice (dimension s) := Sum.elim (baseRay s) (fun _ => exceptionalRay s κ)

/-- [source] CLS2011 [locator] original maximal projective cones for Exercise6.4.6.
[relation] actual nonnegative hull of all original projective rays EXCEPT the omitted one.
[status] construction [scope] cone kappa is the original fixed-point center cone. -/
def baseCone (j : Fin (dimension s + 1)) : Cone (dimension s) :=
  coneOf (fun i : {i : Fin (dimension s + 1) // i ≠ j} => baseRay s i.val)

/-- [source] CLS2011 [locator] new maximal cones of the original star subdivision for Exercise6.4.6.
[relation] actual hull of w and all original rays OTHER than v_kappa,v_j.
[status] construction [scope] only j!=kappa is used as a new maximal cone in the fan prescription. -/
def newCone (j : Fin (dimension s + 1)) : Cone (dimension s) :=
  coneOf (fun t : Option {i : Fin (dimension s + 1) // i ≠ κ ∧ i ≠ j} =>
    Option.elim t (exceptionalRay s κ) (fun i => baseRay s i.val))

/-- [source] CLS2011 [locator] base and blowup fans underlying Exercise6.4.6.
[relation] exact ORIGINAL all-face projective fan and its exact star subdivision at the selected original maximal cone, with exhaustive native original ray labels for both.
[status] structure definition [scope] no scheme, blowup universal property, Picard basis, intersection or Mori cone is a field. Actual blowup identification remains a separate geometric task. -/
structure Data where
  baseFan : FiniteRationalFan (dimension s)
  baseCones : ∀ C : Cone (dimension s), C ∈ baseFan.cones ↔ ∃ j, C.IsFaceOf (baseCone s j)
  baseRays : RayEnumeration baseFan
  baseIndex : Fin baseRays.count ≃ Fin (dimension s + 1)
  baseRayFormula : ∀ ρ, baseRays.vector ρ = baseRay s (baseIndex ρ)
  fan : FiniteRationalFan (dimension s)
  cones : ∀ C : Cone (dimension s), C ∈ fan.cones ↔
    ∃ j : Fin (dimension s + 1), j ≠ κ ∧ (C.IsFaceOf (baseCone s j) ∨ C.IsFaceOf (newCone s κ j))
  rays : RayEnumeration fan
  index : Fin rays.count ≃ RayLabel s
  rayFormula : ∀ ρ, rays.vector ρ = ray s κ (index ρ)

variable (A : Data s κ)

/-- [source] CLS2011 [locator] the actual original center cone in Exercise6.4.6.
[relation] the specified old maximal cone as a native ORIGINAL base-fan cone.
[status] proved construction [scope] fan membership follows from the exact all-face prescription. -/
def centerCone : ConeIndex A.baseFan := ⟨baseCone s κ, (A.baseCones _).2 ⟨κ, .rfl⟩⟩

/-- [source] CLS2011 [locator] original Cartier prime labels for Exercise6.4.6.
[relation] the native ORIGINAL blown-fan index of any original or exceptional label.
[status] construction [scope] the map is a bijection onto ALL original native rays. -/
def rayIndex (i : RayLabel s) : Fin A.rays.count := A.index.symm i

/-- [source] CLS2011 [locator] original vector labels in Exercise6.4.6.
[relation] the native original primitive vector is EXACTLY the original prescribed old/new vector.
[status] proved [scope] no lattice automorphism or free vector-space identification is inserted. -/
theorem rayIndex_vector (i : RayLabel s) : A.rays.vector (rayIndex s κ A i) = ray s κ i := by
  simpa only [rayIndex, A.index.apply_symm_apply] using A.rayFormula (rayIndex s κ A i)

/-- [source] CLS2011 [locator] original primitive collections for Exercise6.4.6(b).
[relation] the original n-ray center collection, with EVERY old label except kappa.
[status] construction [scope] native primitive classification is a separate conclusion. -/
def centerCollection : Finset (Fin A.rays.count) :=
  ((Finset.univ.erase κ).image (Sum.inl : Fin (dimension s + 1) → RayLabel s)).image A.index.symm

/-- [source] CLS2011 [locator] original primitive collections for Exercise6.4.6(b).
[relation] the exact pair consisting of old ray v_kappa and the new ray w=-v_kappa.
[status] construction [scope] all labels are actual original native ray indices. -/
def oppositeCollection : Finset (Fin A.rays.count) :=
  ({Sum.inl κ, Sum.inr ()} : Finset (RayLabel s)).image A.index.symm

/-- [source] CLS2011 [locator] the identity-lattice blowdown associated with Exercise6.4.6.
[relation] the ACTUAL original star-subdivided fan refines the original projective fan under the identity lattice map.
[status] statement; unproved [scope] no scheme morphism is an input; its canonical chart descent is constructed separately. -/
def refinementStatement : Prop :=
  FanMorphisms.Compatible A.fan A.baseFan (AddMonoidHom.id (Lattice (dimension s)))

/-- [source] CLS2011 [locator] determine the original primitive collections in Exercise6.4.6(b).
[relation] ALL native ORIGINAL primitive collections are EXACTLY the center collection and the opposite old/new pair.
[status] statement; unproved [scope] uses native actual cone minimal noncontainment, not an assigned collection predicate. -/
def primitiveClassificationStatement : Prop := ∀ P : Finset (Fin A.rays.count),
  CoxRing.IsPrimitiveCollection A.rays P ↔ P = centerCollection s κ A ∨ P = oppositeCollection s κ A

/-- [source] CLS2011 [locator] original fan existence needed for Exercise6.4.6.
[relation] each dimension n>=2 and EACH original projective fixed-point cone has the specified smooth complete original fan and exact star subdivision, original refinement and native primitive classification.
[status] statement; unproved [scope] actual fan/label/refinement existence is a conclusion. This does NOT yet identify the fan scheme with the actual geometric blowup; that comparison and actual Picard/Mori assertions remain required. -/
def existenceStatement : Prop := ∃ A : Data s κ,
  IsSmooth A.baseFan ∧ IsComplete A.baseFan ∧ IsSmooth A.fan ∧ IsComplete A.fan ∧
    refinementStatement s κ A ∧ primitiveClassificationStatement s κ A

end Toric.FullBook.ProjectivePointBlowupFans
