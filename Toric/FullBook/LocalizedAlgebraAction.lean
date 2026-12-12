module

public import Toric.FullBook.InvariantAlgebra
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Basic.Complex.Basic

/-! # Extending an algebra action to a stable principal localization

The extension is constructed by the localization universal property and
its group laws are proved on the original algebra.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Toric.FullBook.LocalizedAlgebraAction

universe u v
variable {A : Type u} [CommRing A] [Algebra ℂ A] {G : Type v} [Group G]
variable (ρ : InvariantAlgebra.AlgebraAction (k := ℂ) (A := A) (G := G)) (f : A)

/-- [source] CLS2011; StacksProject [locator] Exercise 5.3.1(b); localization universal property.
[relation] every translate of the denominator is a unit in the actual principal localization.
[status] definition [scope] this states the precise condition for extending the given action, not a new action supplied as data. -/
def StableDenominator : Prop :=
  ∀ g : G, IsUnit (algebraMap A (Localization.Away f) (ρ g f))

/-- [source] CLS2011 [locator] Exercise 5.3.1(b), extension to a localization.
[relation] first act on the original algebra and then apply its canonical localization map.
[status] construction [scope] a complex-algebra map with prescribed values on every element of A. -/
def inputMap (g : G) : A →ₐ[ℂ] Localization.Away f :=
  (IsScalarTower.toAlgHom ℂ A (Localization.Away f)).comp (ρ g).toAlgHom

variable (hf : StableDenominator ρ f)

/-- [source] CLS2011 [locator] Exercise 5.3.1(b).
[relation] the unique localized algebra map extending the given group element's action.
[status] construction [scope] it is induced by the actual localization universal property. -/
def localMap (g : G) : Localization.Away f →ₐ[ℂ] Localization.Away f :=
  IsLocalization.Away.liftAlgHom f (show IsUnit (inputMap ρ f g f) from hf g)

/-- [source] CLS2011 [locator] Exercise 5.3.1(b), restriction to the original ring.
[relation] the localized map sends a/1 to (g*a)/1.
[status] proved [scope] fixes its extension property for all original algebra elements. -/
theorem localMap_on_base (g : G) (a : A) :
    localMap ρ f hf g (algebraMap A (Localization.Away f) a) =
      algebraMap A (Localization.Away f) (ρ g a) :=
  IsLocalization.Away.lift_eq f (hf g) a

theorem localMap_one : localMap ρ f hf 1 = AlgHom.id ℂ _ := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  apply RingHom.ext
  intro a
  change localMap ρ f hf 1 (algebraMap A (Localization.Away f) a) = algebraMap A (Localization.Away f) a
  rw [localMap_on_base]
  simp

theorem localMap_mul (g h : G) : localMap ρ f hf (g * h) = (localMap ρ f hf g).comp (localMap ρ f hf h) := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  apply RingHom.ext
  intro a
  change localMap ρ f hf (g * h) (algebraMap A (Localization.Away f) a) =
    localMap ρ f hf g (localMap ρ f hf h (algebraMap A (Localization.Away f) a))
  rw [localMap_on_base, localMap_on_base, localMap_on_base]
  congr 1
  exact congrArg (fun e : A ≃ₐ[ℂ] A => e a) (ρ.map_mul g h)

/-- [source] CLS2011 [locator] Exercise 5.3.1(b).
[relation] each localized map is an automorphism, with the inverse induced by the inverse group element.
[status] proved construction [scope] both inverse laws follow from the verified extension and multiplication laws. -/
def localEquiv (g : G) : Localization.Away f ≃ₐ[ℂ] Localization.Away f :=
  AlgEquiv.ofAlgHom (localMap ρ f hf g) (localMap ρ f hf g⁻¹)
    (by rw [← localMap_mul, mul_inv_cancel, localMap_one])
    (by rw [← localMap_mul, inv_mul_cancel, localMap_one])

/-- [source] CLS2011 [locator] the induced group action on S_f in Exercise 5.3.1(b).
[relation] the actual action by complex-algebra automorphisms of the principal localization.
[status] proved construction [scope] the original action is extended, and the complete group laws are verified. -/
def action : InvariantAlgebra.AlgebraAction (k := ℂ) (A := Localization.Away f) (G := G) where
  toFun := localEquiv ρ f hf
  map_one' := by
    apply AlgEquiv.coe_toAlgHom_injective
    exact localMap_one ρ f hf
  map_mul' g h := by
    apply AlgEquiv.coe_toAlgHom_injective
    exact localMap_mul ρ f hf g h

/-- [source] CLS2011 [locator] Exercise 5.3.1(b).
[relation] the constructed group action agrees with the original action on every numerator with denominator one.
[status] proved [scope] no alternative group action on the localization is used. -/
theorem action_on_base (g : G) (a : A) :
    action ρ f hf g (algebraMap A (Localization.Away f) a) =
      algebraMap A (Localization.Away f) (ρ g a) :=
  localMap_on_base ρ f hf g a

end Toric.FullBook.LocalizedAlgebraAction
