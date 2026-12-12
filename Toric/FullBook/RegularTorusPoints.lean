module

public import Toric.FullBook.FanTorusAction
public import Toric.ToricBoundaryStatements
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! # Regular torus parameters on arbitrary complex test schemes -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory AlgebraicGeometry

namespace Toric.FullBook.RegularTorusPoints

/-- [source] CLS2011 [locator] algebraic torus in the toric-vector-bundle paragraph after (7.3.1).
[relation] the original Laurent spectrum has its actual structure map to Spec C.
[status] construction [scope] fixed independently of any proposed action. -/
def base (n : ℕ) : ToricBoundaryStatements.torusScheme ℂ n ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ (Lattice n))))

/-- [source] CLS2011; Mathlib401d [locator] regular parameters of an algebraic torus action; Gamma-Spec adjunction.
[relation] the specified complex structure induces the actual scalar map on global regular functions.
[status] construction [scope] no arbitrary coefficient-field action is supplied. -/
def coefficient {S : Scheme} (c : S ⟶ Spec (CommRingCat.of ℂ)) : ℂ →+* Γ(S, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ c.appTop).hom

/-- [source] CLS2011 [locator] regular torus parameters in the definition of toric vector bundle after (7.3.1).
[relation] evaluate each original Laurent character in the tuple of invertible global functions on S.
[status] construction [scope] t ranges over units of Gamma(S,O_S), including nonreduced test schemes. -/
def coordinateMap {S : Scheme} (c : S ⟶ Spec (CommRingCat.of ℂ)) {n : ℕ}
    (t : Torus Γ(S, ⊤) n) : AddMonoidAlgebra ℂ (Lattice n) →+* Γ(S, ⊤) := by
  letI : Algebra ℂ Γ(S, ⊤) := (coefficient c).toAlgebra
  exact (AddMonoidAlgebra.lift ℂ Γ(S, ⊤) (Lattice n) (torusEvaluation t)).toRingHom

/-- [source] CLS2011 [locator] regular character formula for an algebraic torus action.
[relation] the actual evaluation ring map sends chi^m to the specified unit character.
[status] proved [scope] arbitrary test scheme and original character lattice. -/
theorem coordinateMap_chi {S : Scheme} (c : S ⟶ Spec (CommRingCat.of ℂ)) {n : ℕ}
    (t : Torus Γ(S, ⊤) n) (m : Lattice n) :
    coordinateMap c t (chi m) = (character m t : Γ(S, ⊤)) := by
  let : Algebra ℂ Γ(S, ⊤) := (coefficient c).toAlgebra
  simp [coordinateMap, chi, torusEvaluation]

/-- [source] CLS2011 [locator] the torus action is over the given complex base.
[relation] the evaluation ring map has exactly the original scalar map.
[status] proved [scope] this supplies base compatibility of its actual spectrum morphism. -/
theorem coordinateMap_scalar {S : Scheme} (c : S ⟶ Spec (CommRingCat.of ℂ)) {n : ℕ}
    (t : Torus Γ(S, ⊤) n) (z : ℂ) :
    coordinateMap c t (algebraMap ℂ (AddMonoidAlgebra ℂ (Lattice n)) z) = coefficient c z := by
  let : Algebra ℂ Γ(S, ⊤) := (coefficient c).toAlgebra
  exact (AddMonoidAlgebra.lift ℂ Γ(S, ⊤) (Lattice n) (torusEvaluation t)).commutes z

/-- [source] CLS2011; Stacks groupoids [locator] algebraic torus action, definition-action-group-scheme.
[relation] a tuple of invertible regular functions gives an actual S-valued point of the Laurent torus.
[status] construction [scope] uses the canonical Gamma-Spec morphism, not a set-valued point assignment. -/
def point {S : Scheme} (c : S ⟶ Spec (CommRingCat.of ℂ)) {n : ℕ}
    (t : Torus Γ(S, ⊤) n) : S ⟶ ToricBoundaryStatements.torusScheme ℂ n :=
  S.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (coordinateMap c t))

/-- [source] CLS2011 [locator] regular torus parameters over the complex base.
[relation] the constructed regular torus point preserves the specified complex structure.
[status] proved [scope] follows from the scalar evaluation and the actual Gamma-Spec adjunction. -/
theorem point_over {S : Scheme} (c : S ⟶ Spec (CommRingCat.of ℂ)) {n : ℕ}
    (t : Torus Γ(S, ⊤) n) : point c t ≫ base n = c := by
  have h : CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ (Lattice n))) ≫
      CommRingCat.ofHom (coordinateMap c t) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ c.appTop := by
    ext z
    exact coordinateMap_scalar c t z
  unfold point base
  rw [Category.assoc, ← Spec.map_comp, h, Spec.map_comp,
    ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- [source] Stacks groupoids [locator] definition-action-group-scheme, G(T) for the split torus.
[relation] the constructed regular torus point is an actual morphism over the original complex base.
[status] construction [scope] both the underlying scheme map and its base triangle are retained. -/
def overPoint {S : Scheme} (c : S ⟶ Spec (CommRingCat.of ℂ)) {n : ℕ}
    (t : Torus Γ(S, ⊤) n) : Over.mk c ⟶ Over.mk (base n) :=
  Over.homMk (point c t) (point_over c t)

/-- [source] Stacks groupoids [locator] G(T) in definition-action-group-scheme; CLS split torus definition in section 1.1.
[relation] the original tuple-of-units construction parametrizes ALL actual S-valued torus points over C, uniquely.
[status] statement; unproved [scope] this is the precise representability bridge used by the all-test-scheme action laws; S may be nonreduced. -/
def representabilityStatement {S : Scheme} (c : S ⟶ Spec (CommRingCat.of ℂ)) (n : ℕ) : Prop :=
  Function.Bijective (overPoint c (n := n))

/-- [source] CLS2011 [locator] comparison with the original complex torus translations.
[relation] a complex torus point becomes the tuple of its constant invertible regular functions on S.
[status] construction [scope] scalar transport uses the given complex structure c. -/
def constant {S : Scheme} (c : S ⟶ Spec (CommRingCat.of ℂ)) {n : ℕ}
    (t : Torus ℂ n) : Torus Γ(S, ⊤) n := fun i => Units.map (coefficient c).toMonoidHom (t i)

/-- [source] CLS2011 [locator] identity parameter in the algebraic torus action.
[relation] the constant identity parameter is the identity tuple of regular units.
[status] proved [scope] exact equality of regular parameters. -/
@[simp] theorem constant_one {S : Scheme} (c : S ⟶ Spec (CommRingCat.of ℂ)) (n : ℕ) :
    constant c (1 : Torus ℂ n) = 1 := by ext i; simp [constant]

/-- [source] CLS2011 [locator] multiplication of constant torus parameters.
[relation] scalar transport preserves multiplication of the original torus points.
[status] proved [scope] pointwise units multiplication. -/
theorem constant_mul {S : Scheme} (c : S ⟶ Spec (CommRingCat.of ℂ)) {n : ℕ}
    (t u : Torus ℂ n) : constant c (t * u) = constant c t * constant c u := by
  ext i
  exact map_mul _ _ _

end Toric.FullBook.RegularTorusPoints
