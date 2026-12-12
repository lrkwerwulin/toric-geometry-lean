module

public import Toric.Action
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Basic.Complex.Basic

/-! # Actual character scaling on a semigroup algebra and its spectrum -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory AlgebraicGeometry

namespace Toric.FullBook.TorusCharacterScaling

variable {n : ℕ} (S : AddSubmonoid (Lattice n))

/-- [source] CLS2011 [locator] torus action on affine charts in section 3.1; fixed points in 7.2.9.
[relation] the character-weighted basis monomial as a multiplicative monoid map.
[status] construction [scope] positive character sign gives pullback of the point action t times p. -/
def weightedCharacter (t : Torus ℂ n) : Multiplicative S →* AddMonoidAlgebra ℂ S where
  toFun s := (character s.toAdd.val t : ℂ) • chi s.toAdd
  map_one' := by
    change (character (0 : Lattice n) t : ℂ) • (chi (0 : S)) = 1
    simp
  map_mul' a b := by
    change (character (a.toAdd.val + b.toAdd.val) t : ℂ) • chi (a.toAdd + b.toAdd) =
      ((character a.toAdd.val t : ℂ) • chi a.toAdd) *
        ((character b.toAdd.val t : ℂ) • chi b.toAdd)
    rw [character_add, Units.val_mul, chi_add, smul_mul_smul_comm]

/-- [source] CLS2011 [locator] character formula for the affine torus action.
[relation] actual algebra homomorphism multiplying each basis character by its value at t.
[status] construction [scope] defined by the semigroup-algebra universal property. -/
def rescale (t : Torus ℂ n) : AddMonoidAlgebra ℂ S →ₐ[ℂ] AddMonoidAlgebra ℂ S :=
  AddMonoidAlgebra.lift ℂ _ S (weightedCharacter S t)

/-- [source] CLS2011 [locator] the torus action on characters.
[relation] exact scaling formula on every semigroup exponent.
[status] proved [scope] fixes the sign of the resulting scheme map. -/
@[simp] theorem rescale_chi (t : Torus ℂ n) (s : S) :
    rescale S t (chi s) = (character s.val t : ℂ) • chi s := by
  simp [rescale, chi, weightedCharacter]

/-- [source] CLS2011 [locator] identity law of the torus action.
[relation] identity torus element gives the identity algebra homomorphism.
[status] proved [scope] verified by the actual monomial generators. -/
theorem rescale_one : rescale S 1 = AlgHom.id ℂ _ := by
  apply AddMonoidAlgebra.algHom_ext
  · intro s
    change rescale S 1 (chi s) = chi s
    simp
  · ext

/-- [source] CLS2011 [locator] group law of the torus action.
[relation] composition of the prescribed scaling homomorphisms is multiplication of torus elements.
[status] proved [scope] uses commutativity of the torus and complex scalars. -/
theorem rescale_comp (t u : Torus ℂ n) :
    (rescale S t).comp (rescale S u) = rescale S (t * u) := by
  apply AddMonoidAlgebra.algHom_ext
  · intro s
    change rescale S t (rescale S u (chi s)) = rescale S (t * u) (chi s)
    simp only [rescale_chi, map_smul, MonoidHom.map_mul, Units.val_mul, smul_smul]
    congr 1
    exact mul_comm _ _
  · ext

/-- [source] CLS2011 [locator] invertibility of torus translations.
[relation] the actual inverse scaling is the scaling by t inverse.
[status] construction [scope] both inverse laws are proved algebraically. -/
def algebraEquiv (t : Torus ℂ n) : AddMonoidAlgebra ℂ S ≃ₐ[ℂ] AddMonoidAlgebra ℂ S :=
  AlgEquiv.ofAlgHom (rescale S t) (rescale S t⁻¹)
    (by rw [rescale_comp, mul_inv_cancel, rescale_one])
    (by rw [rescale_comp, inv_mul_cancel, rescale_one])

/-- [source] CLS2011 [locator] compatibility of affine toric charts.
[relation] exponent-preserving semigroup maps commute with torus scaling.
[status] proved [scope] the underlying lattice exponent equality is explicit. -/
theorem natural {T : AddSubmonoid (Lattice n)} (j : S →+ T)
    (hj : ∀ s : S, (j s).val = s.val) (t : Torus ℂ n) :
    (rescale T t).comp (algebraMapOf j) = (algebraMapOf j).comp (rescale S t) := by
  apply AddMonoidAlgebra.algHom_ext
  · intro s
    change rescale T t (algebraMapOf j (chi s)) = algebraMapOf j (rescale S t (chi s))
    rw [algebraMapOf_chi, rescale_chi, rescale_chi, map_smul, algebraMapOf_chi, hj]
  · ext

/-- [source] CLS2011 [locator] affine toric chart and torus action.
[relation] the actual spectrum of the semigroup algebra.
[status] construction [scope] can also be used for non-finitely-generated semigroups. -/
abbrev space := Spec (CommRingCat.of (AddMonoidAlgebra ℂ S))

/-- [source] CLS2011 [locator] affine torus translation.
[relation] actual scheme morphism induced by character scaling.
[status] construction [scope] algebraic automorphism laws are checked below. -/
def map (t : Torus ℂ n) : space S ⟶ space S :=
  Spec.map (CommRingCat.ofHom (rescale S t).toRingHom)

/-- [source] CLS2011 [locator] identity action on an affine toric chart.
[relation] the actual scheme map of the identity torus point is the identity morphism.
[status] proved [scope] follows from the algebra identity. -/
theorem map_one : map S 1 = 𝟙 _ := by
  simp [map, rescale_one]

/-- [source] CLS2011 [locator] multiplication law on affine toric charts.
[relation] scheme translations compose according to multiplication in the torus.
[status] proved [scope] the contravariant Spec composition reverses the two algebra maps. -/
theorem map_comp (t u : Torus ℂ n) : map S t ≫ map S u = map S (t * u) := by
  unfold map
  rw [← Spec.map_comp]
  congr 1
  change CommRingCat.ofHom ((rescale S t).comp (rescale S u)).toRingHom = _
  rw [rescale_comp]

/-- [source] CLS2011 [locator] gluing torus actions on cone charts.
[relation] an exponent-preserving affine spectrum map commutes with the translations.
[status] proved [scope] the two scheme maps are the contravariant images of the algebra naturality formula. -/
theorem map_natural {T : AddSubmonoid (Lattice n)} (j : S →+ T)
    (hj : ∀ s : S, (j s).val = s.val) (t : Torus ℂ n) :
    map T t ≫ Spec.map (CommRingCat.ofHom (algebraMapOf (k := ℂ) j).toRingHom) =
      Spec.map (CommRingCat.ofHom (algebraMapOf (k := ℂ) j).toRingHom) ≫ map S t := by
  unfold map
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f.toRingHom)) (natural S j hj t)

/-- [source] CLS2011 [locator] action on closed complex points of an affine toric chart.
[relation] evaluation after scaling is evaluation at the previously defined semigroup point action.
[status] proved [scope] compares the actual coordinate algebra maps on all functions. -/
theorem evaluation (t : Torus ℂ n) (p : SemigroupPoint ℂ S) :
    (pointEquiv p).comp (rescale S t) = pointEquiv (torusAction S t p) := by
  apply AddMonoidAlgebra.algHom_ext
  · intro s
    change pointEquiv p (rescale S t (chi s)) = pointEquiv (torusAction S t p) (chi s)
    simp [torusAction_apply, pointEquiv_chi]
  · ext

end Toric.FullBook.TorusCharacterScaling
