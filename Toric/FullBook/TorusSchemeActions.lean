module

public import Toric.FullBook.RegularTorusPoints

/-! # Joint algebraic torus actions tested on arbitrary complex schemes -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.TorusSchemeActions

variable {n : ℕ} {X : Scheme} (b : X ⟶ Spec (CommRingCat.of ℂ))

/-- [source] CLS2011; Stacks groupoids [locator] toric-vector-bundle paragraph after (7.3.1); definition-action-group-scheme.
[relation] a joint regular morphism from the actual product T times X over C, preserving the complex structure.
[status] structure definition [scope] this is stronger than a separate scheme automorphism for each complex torus point. -/
structure Map where
  action : pullback (RegularTorusPoints.base n) b ⟶ X
  over : action ≫ b = pullback.snd (RegularTorusPoints.base n) b ≫ b

variable {b}

/-- [source] CLS2011; Stacks groupoids [locator] functor-of-points form of an algebraic action.
[relation] the action on an S-valued point is obtained from the SAME joint regular morphism by the actual pullback lift.
[status] construction [scope] S and its tuple of invertible regular functions are arbitrary. -/
def Map.act (A : Map (n := n) b) {S : Scheme} (c : S ⟶ Spec (CommRingCat.of ℂ))
    (t : Torus Γ(S, ⊤) n) (x : S ⟶ X) (hx : x ≫ b = c) : S ⟶ X :=
  pullback.lift (RegularTorusPoints.point c t) x ((RegularTorusPoints.point_over c t).trans hx.symm) ≫ A.action

/-- [source] CLS2011 [locator] algebraic torus actions over C in the definition after (7.3.1).
[relation] applying the joint action to an S-valued point retains the given complex structure.
[status] proved [scope] exact scheme-morphism equality. -/
theorem Map.act_over (A : Map (n := n) b) {S : Scheme} (c : S ⟶ Spec (CommRingCat.of ℂ))
    (t : Torus Γ(S, ⊤) n) (x : S ⟶ X) (hx : x ≫ b = c) :
    A.act c t x hx ≫ b = c := by
  simp only [Map.act, Category.assoc, A.over, pullback.lift_snd_assoc, hx]

variable (b)

/-- [source] Stacks groupoids [locator] definition-action-group-scheme, evaluation on a test scheme.
[relation] evaluate the joint morphism using the complex structure already induced by the original point x.
[status] construction [scope] removes only the redundant base-equality witness; the same actual product morphism is used. -/
def actSelf (A : Map (n := n) b) {S : Scheme} (t : Torus Γ(S, ⊤) n) (x : S ⟶ X) : S ⟶ X :=
  A.act (x ≫ b) t x rfl

/-- [source] CLS2011; Stacks groupoids [locator] algebraic torus action after (7.3.1); definition-action-group-scheme.
[relation] the joint morphism satisfies the identity and multiplication action laws on ALL complex test schemes.
[status] structure definition [scope] units-valued regular parameters include nonreduced schemes; no merely complex-point action is substituted. -/
structure Data extends Map (n := n) b where
  one : ∀ (S : Scheme) (c : S ⟶ Spec (CommRingCat.of ℂ)) (x : S ⟶ X) (hx : x ≫ b = c),
    toMap.act c 1 x hx = x
  mul : ∀ (S : Scheme) (c : S ⟶ Spec (CommRingCat.of ℂ))
      (t u : Torus Γ(S, ⊤) n) (x : S ⟶ X) (hx : x ≫ b = c),
    toMap.act c (t * u) x hx =
      toMap.act c t (toMap.act c u x hx) (toMap.act_over c u x hx)

/-- [source] CLS2011 [locator] original complex torus translation associated with a joint algebraic action.
[relation] fix a constant torus parameter in the actual joint morphism.
[status] construction [scope] produces a genuine scheme endomorphism of the same X. -/
def translation (A : Data (n := n) b) (t : Torus ℂ n) : X ⟶ X :=
  A.toMap.act b (RegularTorusPoints.constant b t) (𝟙 X) (by simp)

/-- [source] CLS2011 [locator] complex-base compatibility of torus translations.
[relation] every constant-parameter translation of the joint action is over the original complex base.
[status] proved [scope] a consequence of the joint morphism. -/
theorem translation_over (A : Data (n := n) b) (t : Torus ℂ n) : translation b A t ≫ b = b :=
  A.toMap.act_over _ _ _ _

/-- [source] CLS2011 [locator] the identity torus translation.
[relation] the constant identity parameter gives the identity morphism.
[status] proved [scope] derived from the action law on the test scheme X itself. -/
theorem translation_one (A : Data (n := n) b) : translation b A 1 = 𝟙 X := by
  unfold translation
  rw [RegularTorusPoints.constant_one]
  exact A.one _ _ _ _

/-- [source] CLS2011 [locator] equivariance of a projection in the toric-vector-bundle definition after (7.3.1).
[relation] the actual product map T times V to T times X induced by the original projection.
[status] construction [scope] keeps the same torus and both fixed complex structure maps. -/
def productProjection {V : Scheme} (p : V ⟶ X) :
    pullback (RegularTorusPoints.base n) (p ≫ b) ⟶ pullback (RegularTorusPoints.base n) b :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ p)
    (by rw [Category.assoc]; exact pullback.condition)

/-- [source] CLS2011 [locator] projection equivariance in the definition after (7.3.1).
[relation] the joint action on V followed by p equals product projection followed by the joint action on X.
[status] definition [scope] equality of actual joint scheme morphisms, rather than only of complex-point functions. -/
def Equivariant {V : Scheme} (p : V ⟶ X) (A : Data (n := n) b)
    (B : Data (n := n) (p ≫ b)) : Prop :=
  B.action ≫ p = productProjection b p ≫ A.action

end Toric.FullBook.TorusSchemeActions
