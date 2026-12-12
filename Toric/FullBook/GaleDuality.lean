module

public import Toric.Cone
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Gale duality from the actual relation space

CLS §14.3 starts with a spanning list β in W, takes V=ker(γ) for
γ : R^r → W, and restricts the coordinate functionals to V. This
module performs those constructions; ν is never unrelated input data.
-/

@[expose] public noncomputable section
namespace Toric.FullBook.GaleDuality

open scoped BigOperators Classical

universe u
variable {W : Type u} [AddCommGroup W] [Module ℝ W] {r : ℕ}

/-- [source] CLS2011 [locator] equation (14.3.1), γ(e_i)=β_i.
[status] definition [scope] the actual linear combination map. -/
def coefficientMap (β : Fin r → W) : (Fin r → ℝ) →ₗ[ℝ] W where
  toFun c := ∑ i, c i • β i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum, smul_smul]

/-- [source] CLS2011 [locator] equation (14.3.1), V.
[status] definition [scope] the kernel subspace, not an independently supplied vector space. -/
def relationSpace (β : Fin r → W) : Submodule ℝ (Fin r → ℝ) :=
  LinearMap.ker (coefficientMap β)

/-- [source] CLS2011 [locator] equation (14.3.2), ν_i=δ*(e_i).
[status] definition [scope] the coordinate functional restricted to the actual kernel. -/
def galeVector (β : Fin r → W) (i : Fin r) : Module.Dual ℝ (relationSpace β) :=
  (LinearMap.proj i).comp (relationSpace β).subtype

/-- [source] CLS2011 [locator] the coordinate formula following (14.3.2).
[status] proved [scope] verifies that the Gale vector really is the specified coordinate restriction. -/
theorem galeVector_apply (β : Fin r → W) (i : Fin r) (v : relationSpace β) :
    galeVector β i v = v.val i := rfl

/-- [source] CLS2011 [locator] equation (14.3.1), exactness at R^r.
[status] proved [scope] an element of the constructed relation space is an actual relation. -/
theorem relationSpace_relation (β : Fin r → W) (v : relationSpace β) :
    ∑ i, v.val i • β i = 0 := v.property

/-- [source] CLS2011 [locator] §14.3, spanning hypothesis on β.
[status] definition [scope] actual real span of the finite vector list. -/
def Spans (β : Fin r → W) : Prop := Submodule.span ℝ (Set.range β) = ⊤

/-- [source] CLS2011 [locator] Lemma 14.3.1, basis families.
[status] definition [scope] linear independence together with spanning,
for the actual indexed family in its actual vector space. -/
def IsBasisFamily {ι : Type*} (v : ι → W) : Prop :=
  LinearIndependent ℝ v ∧ Submodule.span ℝ (Set.range v) = ⊤

/-- [source] CLS2011 [locator] Lemma 14.3.1.
[status] statement [scope] β restricted to I and ν restricted to the
complement are the actual families in W and V* respectively. -/
def complementaryBasesStatement (β : Fin r → W) (I : Finset (Fin r)) : Prop :=
  Spans β →
    (IsBasisFamily (fun i : {i : Fin r // i ∈ I} => β i.val) ↔
      IsBasisFamily (fun j : {j : Fin r // j ∉ I} => galeVector β j.val))

/-- [source] CLS2011 [locator] §14.3, C_β.
[status] definition [scope] the actual nonnegative hull of the spanning vectors. -/
def betaCone (β : Fin r → W) : PointedCone ℝ W := PointedCone.hull ℝ (Set.range β)

/-- [source] CLS2011 [locator] §14.3, C_ν.
[status] definition [scope] the actual nonnegative hull of the constructed Gale vectors. -/
def galeCone (β : Fin r → W) : PointedCone ℝ (Module.Dual ℝ (relationSpace β)) :=
  PointedCone.hull ℝ (Set.range (galeVector β))

/-- [source] CLS2011 [locator] Lemma 14.3.2, strong convexity.
[status] definition [scope] the only vector shared by the cone and its negative is zero. -/
def HasNoLine {E : Type*} [AddCommGroup E] [Module ℝ E] (C : PointedCone ℝ E) : Prop :=
  ∀ x ∈ C, -x ∈ C → x = 0

/-- [source] CLS2011 [locator] Lemma 14.3.2(a), first implication.
[status] statement [scope] full β-cone implies a strongly convex Gale cone. -/
def fullBetaImpliesPointedGaleStatement (β : Fin r → W) : Prop :=
  Spans β → betaCone β = ⊤ → HasNoLine (galeCone β)

/-- [source] CLS2011 [locator] Lemma 14.3.2(a), converse.
[status] statement [scope] the nonzero Gale-vector hypothesis is retained. -/
def pointedGaleImpliesFullBetaStatement (β : Fin r → W) : Prop :=
  Spans β → (∀ i, galeVector β i ≠ 0) → HasNoLine (galeCone β) → betaCone β = ⊤

/-- [source] CLS2011 [locator] Lemma 14.3.2(b), first implication.
[status] statement [scope] the actual dual relation-space cone fills its ambient space. -/
def fullGaleImpliesPointedBetaStatement (β : Fin r → W) : Prop :=
  Spans β → galeCone β = ⊤ → HasNoLine (betaCone β)

/-- [source] CLS2011 [locator] Lemma 14.3.2(b), converse.
[status] statement [scope] zero β vectors are excluded exactly as in the source. -/
def pointedBetaImpliesFullGaleStatement (β : Fin r → W) : Prop :=
  Spans β → (∀ i, β i ≠ 0) → HasNoLine (betaCone β) → galeCone β = ⊤

/-- [source] CLS2011 [locator] Lemma 14.3.3(a).
[status] definition [scope] an actual face contains exactly the selected entries of β. -/
def HasFaceWithIndices (β : Fin r → W) (I : Finset (Fin r)) : Prop :=
  ∃ F : PointedCone ℝ W, F.IsFaceOf (betaCone β) ∧ ∀ i, β i ∈ F ↔ i ∈ I

/-- [source] CLS2011 [locator] Lemma 14.3.3.
[status] statement [scope] the coefficients on the entire complementary
index set are strictly positive; zeros or just nonnegative coefficients would be weaker. -/
def facePositiveRelationStatement (β : Fin r → W) (I : Finset (Fin r)) : Prop :=
  Spans β →
    (HasFaceWithIndices β I ↔
      ∃ b : {j : Fin r // j ∉ I} → ℝ, (∀ j, 0 < b j) ∧
        ∑ j, b j • galeVector β j.val = 0)

end Toric.FullBook.GaleDuality
