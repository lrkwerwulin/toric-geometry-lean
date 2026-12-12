module

public import Toric.FullBook.CoxGradedModules
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.Localization.Module

/-!
# Homogeneous localization of a Cox module

The scalar ring is the actual degree-zero homogeneous localization.
A degree-a module element is literally a fraction m/f^k with
deg(m)=a+k*deg(f). Closure is proved, including zero or torsion degrees.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open Toric.FanoMirrorStatements

namespace Toric.FullBook.CoxLocalization

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)

/-- [source] CLS2011 [locator] (S_f)_0 preceding Proposition 5.3.3.
[relation] the actual degree-zero homogeneous localization ring.
[status] construction [scope] the degree group is the coefficient cokernel and may have torsion. -/
abbrev ZeroRing (f : CoxRing.Ring R) := HomogeneousLocalization.Away (CoxGrading.piece R) f

/-- [source] CLS2011 [locator] M_f in the proof of Proposition 5.3.3.
[relation] localization of the actual underlying S-module at powers of f.
[status] construction [scope] no grading is assumed for the ambient localized module. -/
abbrev Ambient (f : CoxRing.Ring R) (M : CoxGradedModules.Data R) :=
  LocalizedModule (Submonoid.powers f) M.carrier

instance scalarModule (f : CoxRing.Ring R) (M : CoxGradedModules.Data R) :
    Module (ZeroRing R f) (Ambient R f M) :=
  Module.compHom _ (algebraMap (ZeroRing R f) (Localization.Away f))

instance scalarTower (f : CoxRing.Ring R) (M : CoxGradedModules.Data R) :
    IsScalarTower (ZeroRing R f) (Localization.Away f) (Ambient R f M) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- [source] CLS2011 [locator] homogeneous fractions in Proposition 5.3.3.
[relation] the actual denominator f^k as an element of the powers submonoid.
[status] construction [scope] k may be zero. -/
def denominator (f : CoxRing.Ring R) (k : ℕ) : Submonoid.powers f := ⟨f ^ k, k, rfl⟩

theorem denominator_add (f : CoxRing.Ring R) (k l : ℕ) :
    denominator R f (k + l) = denominator R f k * denominator R f l := by
  apply Subtype.ext
  exact pow_add f k l

variable (f : CoxRing.Ring R) (d : CoxRing.DegreeGroup R) (hf : f ∈ CoxGrading.piece R d)

/-- [source] CLS2011 [locator] (M_f)_a in Proposition 5.3.3 and Lemma 5.3.5.
[relation] the actual submodule of fractions m/f^k with m homogeneous of degree a+k*d.
[status] proved construction [scope] addition and the action of the actual degree-zero ring are verified by common denominators. -/
def component (M : CoxGradedModules.Data R) (a : CoxRing.DegreeGroup R) :
    Submodule (ZeroRing R f) (Ambient R f M) where
  carrier := {z | ∃ (k : ℕ) (m : M.carrier), m ∈ M.piece (a + k • d) ∧
    LocalizedModule.mk m (denominator R f k) = z}
  zero_mem' := ⟨0, 0, by simp, by simp [denominator]⟩
  add_mem' := by
    rintro _ _ ⟨k, m, hm, rfl⟩ ⟨l, q, hq, rfl⟩
    refine ⟨k + l, f ^ l • m + f ^ k • q, ?_, ?_⟩
    · apply AddSubgroup.add_mem
      · simpa [add_nsmul, add_assoc, add_comm, add_left_comm] using
          M.smul_mem (SetLike.pow_mem_graded l hf) hm
      · simpa [add_nsmul, add_assoc, add_comm, add_left_comm] using
          M.smul_mem (SetLike.pow_mem_graded k hf) hq
    · rw [denominator_add]
      simpa only [denominator, Submonoid.smul_def] using
        (LocalizedModule.mk_add_mk (m1 := m) (m2 := q)
          (s1 := denominator R f k) (s2 := denominator R f l)).symm
  smul_mem' := by
    rintro c _ ⟨k, m, hm, rfl⟩
    obtain ⟨l, s, hs, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (CoxGrading.piece R) hf c
    refine ⟨l + k, s • m, ?_, ?_⟩
    · simpa [add_nsmul, add_assoc, add_comm, add_left_comm] using M.smul_mem hs hm
    · change LocalizedModule.mk (s • m) (denominator R f (l + k)) =
        (HomogeneousLocalization.Away.mk (CoxGrading.piece R) hf l s hs).val •
          LocalizedModule.mk m (denominator R f k)
      rw [HomogeneousLocalization.Away.val_mk, denominator_add]
      simpa only [denominator] using
        (LocalizedModule.mk_smul_mk s m (denominator R f l) (denominator R f k)).symm

/-- [source] CLS2011 [locator] homogeneous fraction description in Proposition 5.3.3.
[relation] membership in the local degree-a module is exactly the stated homogeneous-fraction condition.
[status] proved [scope] zero and zero divisors are handled by the actual localization equivalence relation. -/
theorem mem_component_iff (M : CoxGradedModules.Data R) (a : CoxRing.DegreeGroup R)
    (z : Ambient R f M) :
    z ∈ component R f d hf M a ↔ ∃ (k : ℕ) (m : M.carrier),
      m ∈ M.piece (a + k • d) ∧ LocalizedModule.mk m (denominator R f k) = z := Iff.rfl

/-- [source] CLS2011 [locator] the degree-zero localized module defining the affine sheaf in Proposition 5.3.3.
[relation] the actual degree-zero submodule over (S_f)_0.
[status] construction [scope] the homogeneous numerator has degree k*d. -/
abbrev degreeZero (M : CoxGradedModules.Data R) := component R f d hf M 0

/-- [source] CLS2011 [locator] localization of a graded map, Example 6.0.10.
[relation] the actual linear map between localized underlying modules.
[status] construction [scope] linear over the full localized scalar ring before restriction to degree zero. -/
def ambientMap {M N : CoxGradedModules.Data R} (g : M ⟶ N) :
    Ambient R f M →ₗ[Localization.Away f] Ambient R f N :=
  LocalizedModule.map (Submonoid.powers f) g.linear.hom

/-- [source] CLS2011 [locator] localization of a graded map, Example 6.0.10.
[relation] numerator-wise formula for the actual localized map.
[status] proved [scope] the denominator is unchanged. -/
theorem ambientMap_fraction {M N : CoxGradedModules.Data R} (g : M ⟶ N)
    (m : M.carrier) (k : ℕ) :
    ambientMap R f g (LocalizedModule.mk m (denominator R f k)) =
      LocalizedModule.mk (g.linear m) (denominator R f k) :=
  LocalizedModule.map_mk _ _ _ _

/-- [source] CLS2011 [locator] taking the degree-a part after localization, Example 6.0.10.
[relation] a degree-preserving map restricts to the actual localized degree-a submodules.
[status] construction [scope] its scalar ring is (S_f)_0. -/
def componentMap {M N : CoxGradedModules.Data R} (g : M ⟶ N) (a : CoxRing.DegreeGroup R) :
    component R f d hf M a →ₗ[ZeroRing R f] component R f d hf N a where
  toFun z := ⟨ambientMap R f g z, by
    obtain ⟨k, m, hm, he⟩ := z.property
    exact ⟨k, g.linear m, g.degree _ _ hm, by rw [← he, ambientMap_fraction]⟩⟩
  map_add' x y := Subtype.ext ((ambientMap R f g).map_add x y)
  map_smul' c x := Subtype.ext (((ambientMap R f g).restrictScalars (ZeroRing R f)).map_smul c x)

end Toric.FullBook.CoxLocalization
