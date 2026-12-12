module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Abelian.Ext
public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Two-element Koszul resolutions and actual Ext computations

The differentials are the literal matrices (a b) and (-b a)^t. Their
composition is proved zero. Regularity is an explicit hypothesis in the
resolution statement; the underlying complex is constructed for every pair.
-/

@[expose] public noncomputable section
namespace Toric.FullBook.TwoElementKoszul

open CategoryTheory CategoryTheory.Limits
universe u
variable {R : Type u} [CommRing R] (a b : R)

/-- [source] Stacks more-algebra, definition-koszul-complex; CLS2011 [locator] §9.5.
[status] definition [scope] the first differential of the two-element Koszul chain complex. -/
def firstDifferential : (R × R) →ₗ[R] R where
  toFun v := a * v.1 + b * v.2
  map_add' v w := by simp [mul_add, add_assoc, add_left_comm]
  map_smul' c v := by simp [mul_left_comm, mul_add]

/-- [source] Stacks more-algebra, definition-koszul-complex; CLS2011 [locator] §9.5.
[status] definition [scope] t maps to (-bt,at), using the exterior-basis sign convention. -/
def secondDifferential : R →ₗ[R] (R × R) where
  toFun t := (-b * t, a * t)
  map_add' v w := by ext <;> simp [mul_add]
  map_smul' c v := by ext <;> simp [mul_left_comm]

/-- [source] Stacks more-algebra, definition-koszul-complex; CLS2011 [locator] §9.5.
[status] proved [scope] square-zero follows from commutativity of R. -/
theorem differential_squared :
    (firstDifferential a b).comp (secondDifferential a b) = 0 := by
  apply LinearMap.ext
  intro t
  change a * (-b * t) + b * (a * t) = 0
  rw [neg_mul, mul_neg, mul_left_comm b a t, neg_add_cancel]

/-- [source] Stacks more-algebra, definition-koszul-complex; CLS2011 [locator] §9.5.
[status] definition [scope] R, R^2, R in degrees 0,1,2 and the zero module thereafter. -/
def term : ℕ → ModuleCat.{u} R
  | 0 => ModuleCat.of R R
  | 1 => ModuleCat.of R (R × R)
  | 2 => ModuleCat.of R R
  | _ + 3 => ModuleCat.of R PUnit

def differential : ∀ n, term (R := R) (n + 1) ⟶ term (R := R) n
  | 0 => ModuleCat.ofHom (firstDifferential a b)
  | 1 => ModuleCat.ofHom (secondDifferential a b)
  | _ + 2 => 0

theorem consecutiveDifferentials (n : ℕ) :
    differential a b (n + 1) ≫ differential a b n = 0 := by
  cases n with
  | zero =>
    apply ModuleCat.hom_ext
    exact differential_squared a b
  | succ n =>
    cases n with
    | zero =>
      change (0 : ModuleCat.of R PUnit ⟶ ModuleCat.of R R) ≫
        ModuleCat.ofHom (secondDifferential a b) = 0
      exact zero_comp
    | succ n =>
      dsimp only [differential]
      exact zero_comp

/-- [source] Stacks more-algebra, definition-koszul-complex; CLS2011 [locator] §9.5.
[status] proved construction [scope] actual chain complex, not a matrix with an assumed square-zero law. -/
def complex : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (term (R := R)) (differential a b) (consecutiveDifferentials a b)

/-- [source] Stacks more-algebra, lemma-regular-koszul-regular; CLS2011 [locator] §9.5.
[status] definition [scope] actual quotient R/(a,b). -/
def ideal : Ideal R := Ideal.span ({a, b} : Set R)

def quotientMap : R →ₗ[R] R ⧸ ideal a b := (ideal a b).mkQ

theorem firstDifferential_quotientMap :
    (quotientMap a b).comp (firstDifferential a b) = 0 := by
  apply LinearMap.ext
  intro v
  change (Submodule.Quotient.mk (a * v.1 + b * v.2) : R ⧸ ideal a b) = 0
  apply (Submodule.Quotient.mk_eq_zero (ideal a b)).mpr
  exact Ideal.add_mem _
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

/-- [source] Stacks more-algebra, lemma-regular-koszul-regular; CLS2011 [locator] §9.5.
[status] proved construction [scope] canonical augmentation by reduction modulo (a,b). -/
def augmentation : complex a b ⟶ (ChainComplex.single₀ (ModuleCat.{u} R)).obj
    (ModuleCat.of R (R ⧸ ideal a b)) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom (quotientMap a b), by
    simp only [complex]
    apply ModuleCat.hom_ext
    exact firstDifferential_quotientMap a b⟩

/-- [source] Stacks more-algebra, lemma-regular-koszul-regular; CLS2011 [locator] §9.5.
[status] statement [scope] a regular pair makes this actual augmentation a quasi-isomorphism. -/
def regularResolutionStatement : Prop :=
  RingTheory.Sequence.IsRegular R [a, b] → QuasiIso (augmentation a b)

/-- [source] Stacks more-algebra, lemma-regular-koszul-regular; CLS2011 [locator] §9.5.
[status] proved [scope] every term is an actual projective module, independently of regularity. -/
theorem term_projective (n : ℕ) : Projective (term (R := R) n) := by
  cases n with
  | zero =>
    change Projective (ModuleCat.of R R)
    infer_instance
  | succ n =>
    cases n with
    | zero =>
      change Projective (ModuleCat.of R (R × R))
      infer_instance
    | succ n =>
      cases n with
      | zero =>
        change Projective (ModuleCat.of R R)
        infer_instance
      | succ n =>
        dsimp only [term]
        infer_instance

/-- [source] Mathlib projective resolutions and Ext; CLS2011 [locator] §9.5.
[status] proved construction [scope] once exactness is supplied, use the
actual Koszul complex and augmentation as a projective resolution. -/
def resolution (h : QuasiIso (augmentation a b)) :
    ProjectiveResolution (ModuleCat.of R (R ⧸ ideal a b)) where
  complex := complex a b
  projective := term_projective
  π := augmentation a b
  quasiIso := h

/-- [source] Mathlib CategoryTheory.ProjectiveResolution.isoExt; CLS2011 [locator] §9.5.
[status] proved construction [scope] actual canonical Ext computation using
this resolution, conditional on its explicit quasi-isomorphism premise. -/
def extComputation (h : QuasiIso (augmentation a b)) (M : ModuleCat.{u} R) (n : ℕ) :
    ((Ext R (ModuleCat.{u} R) n).obj (Opposite.op (ModuleCat.of R (R ⧸ ideal a b)))).obj M ≅
      ((complex a b).linearYonedaObj R M).homology n :=
  (resolution a b h).isoExt n M

end Toric.FullBook.TwoElementKoszul
