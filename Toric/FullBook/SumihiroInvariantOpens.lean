module

public import Toric.FullBook.TorusSchemeActions
public import Toric.FullBook.CoherentSheaves

/-! # Theorem 3.1.7: actual invariant affine neighborhoods for a joint torus action -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.SumihiroInvariantOpens

variable {n : ℕ} {X : Scheme} (b : X ⟶ Spec (CommRingCat.of ℂ))
  (A : TorusSchemeActions.Data (n := n) b)

/-- [source] CLS2011 [locator] T_N-invariant open inTheorem3.1.7.
[relation] SAME joint regular action and second projection have EXACTLY the same inverse image of the actual open subset.
[status] definition [scope] every scheme point of actual T times_C X, not only constant complex torus parameters or closed points. -/
def InvariantOpen (U : X.Opens) : Prop :=
  A.action ⁻¹' (U : Set X) =
    (pullback.snd (RegularTorusPoints.base n) b) ⁻¹' (U : Set X)

/-- [source] CLS2011; Stacks groupoids [locator] actual invariant open inTheorem3.1.7.
[relation] native open invariance is equivalent to the SAME membership equivalence for EVERY actual product-scheme point.
[status] proved [scope] full point space, including nonclosed points; no chosen complex-point action. -/
theorem invariantOpen_iff (U : X.Opens) : InvariantOpen b A U ↔
    ∀ z : (pullback (RegularTorusPoints.base n) b : Scheme),
      A.action z ∈ U ↔ (pullback.snd (RegularTorusPoints.base n) b) z ∈ U := by
  exact Set.ext_iff

/-- [source] CLS2011 [locator] invariant affine neighborhoods inTheorem3.1.7.
[relation] actual collection of opens whose ORIGINAL restricted schemes are affine and invariant under the SAME joint action.
[status] construction [scope] no affine-neighborhood existence or cover property built into the collection. -/
def affineInvariantOpens : Set X.Opens := {U | IsAffineOpen U ∧ InvariantOpen b A U}

/-- [source] CLS2011 [locator] FULLTheorem3.1.7(Sumihiro).
[relation] any joint regular action of the ORIGINAL rank-n complex torus on an actual finite-type normal separated complex scheme has an invariant affine neighborhood at EVERY original point.
[status] statement; unproved [scope] finite type, normality and separatedness are SOURCE hypotheses. No fan, dense orbit, linearization, projectivity or desired invariant cover is assumed. -/
def originalInputStatement : Prop :=
  LocallyOfFiniteType b → QuasiCompact b → IsSeparated b →
    CoherentSheaves.IsNormalScheme X →
    ∀ p : X, ∃ U : X.Opens, p ∈ U ∧ U ∈ affineInvariantOpens b A

end Toric.FullBook.SumihiroInvariantOpens
