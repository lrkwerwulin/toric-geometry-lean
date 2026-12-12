module

public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The internal grading of an external direct sum

For a multiplicative family of submodules, its external direct sum has an
actual ring structure even when the submodules overlap in the ambient
ring. Its internal grading is by the ranges of the component inclusions.
This is needed for the Proj of the semi-invariant section ring: distinct
degrees must stay distinct even when the character has finite order.
-/

@[expose] public noncomputable section
namespace Toric.FullBook.ExternalGrading

open DirectSum

universe u v
variable (R : Type u) [CommRing R] {B : Type v} [CommRing B] [Algebra R B]
variable (M : ℕ → Submodule R B) [SetLike.GradedMonoid M]

/-- [source] Mathlib direct-sum algebra; CLS2011 [locator] equation (14.1.2).
[status] definition [scope] actual external direct sum with the multiplication
induced from the ambient ring and the graded-family multiplication law. -/
abbrev Ring := ⨁ d, M d

instance ringCommRing : CommRing (Ring R M) :=
  inferInstanceAs (CommRing (⨁ d, M d))

instance ringAlgebra : Algebra R (Ring R M) :=
  inferInstanceAs (Algebra R (⨁ d, M d))

/-- [source] Mathlib direct-sum algebra; CLS2011 [locator] equation (14.1.2).
[status] definition [scope] the degree-d submodule inside the external direct sum. -/
def piece (d : ℕ) : Submodule R (Ring R M) :=
  LinearMap.range (DirectSum.lof R ℕ (fun i => M i) d)

/-- The actual inclusion of a component into its degree submodule. -/
def toPiece (d : ℕ) : M d →ₗ[R] piece R M d :=
  (DirectSum.lof R ℕ (fun i => M i) d).rangeRestrict

omit [SetLike.GradedMonoid M] in
@[simp] theorem coe_toPiece (d : ℕ) (a : M d) :
    (toPiece R M d a : Ring R M) = DirectSum.of (fun i => M i) d a := rfl

instance pieceGradedMonoid : SetLike.GradedMonoid (piece R M) where
  one_mem := ⟨⟨1, SetLike.GradedOne.one_mem⟩, rfl⟩
  mul_mem := by
    rintro i j _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨⟨(a : B) * (b : B), SetLike.GradedMul.mul_mem a.property b.property⟩,
      (DirectSum.of_mul_of (A := fun i => M i) a b).symm⟩

/-- [source] Mathlib direct-sum decomposition; CLS2011 [locator] equation (14.1.2).
[status] definition [scope] relabels each actual component by its image,
without identifying elements of different degrees. -/
def decomposeHom : Ring R M →+ ⨁ d, piece R M d :=
  DirectSum.map (fun d => (toPiece R M d).toAddMonoidHom)

theorem coe_decomposeHom :
    (DirectSum.coeAddMonoidHom (piece R M)).comp (decomposeHom R M) =
      AddMonoidHom.id (Ring R M) := by
  apply DirectSum.addHom_ext
  intro d a
  simp [decomposeHom]

theorem decomposeHom_coe :
    (decomposeHom R M).comp (DirectSum.coeAddMonoidHom (piece R M)) =
      AddMonoidHom.id (⨁ d, piece R M d) := by
  apply DirectSum.addHom_ext
  intro d a
  obtain ⟨b, hb⟩ := a.property
  have ha : a = toPiece R M d b := Subtype.ext hb.symm
  subst a
  simp [decomposeHom]

/-- [source] Mathlib direct-sum decomposition; CLS2011 [locator] equation (14.1.2).
[status] definition [scope] the canonical decomposition, with both inverse laws proved. -/
@[instance_reducible] def decomposition : DirectSum.Decomposition (piece R M) :=
  DirectSum.Decomposition.ofAddHom (piece R M) (decomposeHom R M)
    (coe_decomposeHom R M) (decomposeHom_coe R M)

instance pieceGradedAlgebra : GradedAlgebra (piece R M) :=
  { (inferInstance : SetLike.GradedMonoid (piece R M)), decomposition R M with }

/-- [source] Mathlib graded algebra; CLS2011 [locator] §7.0, degree-zero algebra.
[status] definition [scope] actual degree-zero subalgebra of the original ambient algebra. -/
def zeroAlgebra : Subalgebra R B := SetLike.GradeZero.subalgebra M

/-- The canonical algebra map into the degree-zero external component. -/
def zeroPieceMap : zeroAlgebra R M →ₐ[R] piece R M 0 where
  toFun a := toPiece R M 0 a
  map_zero' := by apply Subtype.ext; exact (DirectSum.of (fun i => M i) 0).map_zero
  map_add' a b := by apply Subtype.ext; exact (DirectSum.of (fun i => M i) 0).map_add a b
  map_one' := by apply Subtype.ext; rfl
  map_mul' a b := by
    apply Subtype.ext
    exact (DirectSum.of_mul_of (A := fun i => M i) a b).symm
  commutes' c := by apply Subtype.ext; rfl

/-- [source] Mathlib graded algebra; CLS2011 [locator] §7.0, degree-zero algebra.
[status] proved construction [scope] identifies the actual internal
degree-zero component of the external ring with the original degree-zero algebra. -/
def zeroPieceEquiv : zeroAlgebra R M ≃ₐ[R] piece R M 0 :=
  AlgEquiv.ofBijective (zeroPieceMap R M) ⟨by
    intro a b h
    exact DirectSum.of_injective 0 (congrArg Subtype.val h), by
    intro a
    obtain ⟨b, hb⟩ := a.property
    exact ⟨b, Subtype.ext hb⟩⟩

end Toric.FullBook.ExternalGrading
