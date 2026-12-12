module

public import Toric.FullBook.WeightedCoxExample
public import Toric.FullBook.AffineSheafExactness
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Lean.Elab.Tactic.Omega

/-! # Local vanishing in the weighted-plane example

The fraction sets below are the literal degree-zero pieces of the concrete
shifted module. Their vanishing is proved directly, before forming submodules.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.WeightedCoxLocalizations

open WeightedCoxExample

/-- [source] CLS2011 [locator] Example 5.3.11, homogeneous pieces of M.
[relation] every even-degree component of the concrete shifted module is zero.
[status] proved [scope] zero is still homogeneous; the assertion concerns every element of a fixed even piece. -/
theorem even_piece_zero (k : ℤ) (p : WeightedCoxExample.Module) (hp : p ∈ modulePiece (2 * k)) : p = 0 := by
  apply Polynomial.ext
  intro n
  simp only [Polynomial.coeff_zero]
  by_contra hne
  have h := hp n hne
  omega

/-- [source] CLS2011 [locator] x, y and z acting on the quotient module in Example 5.3.11.
[relation] the action is evaluation at (0,0,z), followed by multiplication.
[status] proved [scope] the integer grading does not change the underlying scalar action. -/
theorem variable_smul (i : Fin 3) (p : WeightedCoxExample.Module) :
    (MvPolynomial.X i : WeightedCoxExample.Ring) • p =
      (if i = 2 then Polynomial.X else 0) * p := by
  change quotientEvaluation (MvPolynomial.X i) * p = _
  simp [quotientEvaluation]

/-- [source] CLS2011 [locator] localizations at coordinate variables in Example 5.3.11.
[relation] the actual ambient localized module M_(x_i).
[status] construction [scope] the module localization uses the fixed S-module action. -/
abbrev Ambient (i : Fin 3) :=
  LocalizedModule (Submonoid.powers (MvPolynomial.X i : WeightedCoxExample.Ring)) WeightedCoxExample.Module

/-- [source] CLS2011 [locator] (S_(x_i))_0 in Example 5.3.11.
[relation] the actual degree-zero homogeneous localization of the weighted polynomial ring.
[status] construction [scope] the natural nonnegative polynomial grading is used for the scalar ring. -/
abbrev LocalRing (i : Fin 3) := HomogeneousLocalization.Away ringPiece (MvPolynomial.X i)

instance scalarModule (i : Fin 3) : _root_.Module (LocalRing i) (Ambient i) :=
  _root_.Module.compHom _ (algebraMap (LocalRing i)
    (Localization.Away (MvPolynomial.X i : WeightedCoxExample.Ring)))

/-- [source] CLS2011 [locator] M_x=M_y=0 in Example 5.3.11.
[relation] localization at either variable acting by zero is the zero module.
[status] proved [scope] covers both i=0 and i=1 without an injectivity assumption on the localization map. -/
theorem ambient_subsingleton (i : Fin 3) (hi : i ≠ 2) : Subsingleton (Ambient i) := by
  apply LocalizedModule.subsingleton_iff.mpr
  intro p
  refine ⟨MvPolynomial.X i, ⟨1, pow_one _⟩, ?_⟩
  change (MvPolynomial.X i : WeightedCoxExample.Ring) • p = 0
  simp [variable_smul, hi]

/-- [source] CLS2011 [locator] fractions in Example 5.3.11.
[relation] the kth power of the coordinate as an actual localization denominator.
[status] construction [scope] includes the denominator one. -/
def denominator (i : Fin 3) (k : ℕ) : Submonoid.powers (MvPolynomial.X i : WeightedCoxExample.Ring) :=
  ⟨(MvPolynomial.X i) ^ k, k, rfl⟩

/-- [source] CLS2011 [locator] degree-zero fractions in Example 5.3.11.
[relation] fractions p/(x_i)^k whose shifted numerator degree is k*weight(i).
[status] construction [scope] membership refers to the actual localization equivalence relation. -/
def zeroDegreeCarrier (i : Fin 3) : Set (Ambient i) :=
  {z | ∃ (k : ℕ) (p : WeightedCoxExample.Module),
    p ∈ modulePiece ((k : ℤ) * (weight i : ℤ)) ∧
      LocalizedModule.mk p (denominator i k) = z}

theorem zero_mem_carrier (i : Fin 3) : (0 : Ambient i) ∈ zeroDegreeCarrier i := by
  refine ⟨0, 0, ?_, LocalizedModule.zero_mk _⟩
  exact (modulePiece _).zero_mem

/-- [source] CLS2011 [locator] (M_x)_0=(M_y)_0=(M_z)_0=0 in Example 5.3.11.
[relation] every literal degree-zero localized fraction is zero.
[status] proved [scope] the z-chart uses the proved absence of even numerator degrees. -/
theorem carrier_element_zero (i : Fin 3) (z : Ambient i) (hz : z ∈ zeroDegreeCarrier i) : z = 0 := by
  by_cases hi : i = 2
  · subst i
    obtain ⟨k, p, hp, he⟩ := hz
    have hp' : p ∈ modulePiece (2 * (k : ℤ)) := by simpa [weight, mul_comm] using hp
    have hp0 := even_piece_zero (k : ℤ) p hp'
    rw [← he, hp0]
    exact LocalizedModule.zero_mk _
  · letI := ambient_subsingleton i hi
    exact Subsingleton.elim _ _

/-- [source] CLS2011 [locator] the local degree-zero modules in Example 5.3.11.
[relation] the literal fraction carrier forms an actual module over the local degree-zero ring.
[status] proved construction [scope] closure follows from its proved vanishing, rather than changing the carrier definition. -/
def degreeZero (i : Fin 3) : Submodule (LocalRing i) (Ambient i) where
  carrier := zeroDegreeCarrier i
  zero_mem' := zero_mem_carrier i
  add_mem' := by
    intro x y hx hy
    rw [carrier_element_zero i x hx, carrier_element_zero i y hy, zero_add]
    exact zero_mem_carrier i
  smul_mem' := by
    intro c x hx
    rw [carrier_element_zero i x hx, smul_zero]
    exact zero_mem_carrier i

instance degreeZero_subsingleton (i : Fin 3) : Subsingleton (degreeZero i) := by
  constructor
  intro x y
  apply Subtype.ext
  exact (carrier_element_zero i x.val x.property).trans (carrier_element_zero i y.val y.property).symm

/-- [source] CLS2011 [locator] the affine associated sheaves in Example 5.3.11.
[relation] the actual tilde sheaf of the constructed local degree-zero module.
[status] construction [scope] the source module has been proved to be zero on every coordinate chart. -/
def localSheaf (i : Fin 3) : (Spec (CommRingCat.of (LocalRing i))).Modules :=
  tilde (ModuleCat.of (LocalRing i) (degreeZero i))

/-- [source] CLS2011 [locator] local sheaf vanishing in Example 5.3.11.
[relation] each actual affine associated sheaf is a zero object.
[status] proved [scope] transfers the proved local module vanishing through the actual tilde functor. -/
theorem localSheafVanishingStatement : ∀ i : Fin 3, IsZero (localSheaf i) := by
  intro i
  let F := tilde.functor (CommRingCat.of (LocalRing i))
  letI : F.PreservesZeroMorphisms := ⟨fun _ _ => tilde.map_zero⟩
  change IsZero (F.obj (ModuleCat.of (LocalRing i) (degreeZero i)))
  exact F.map_isZero (ModuleCat.isZero_of_subsingleton _)

end Toric.FullBook.WeightedCoxLocalizations
