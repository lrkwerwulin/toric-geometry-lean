module

public import Toric.FullBook.CoxAffineSheaves
public import Toric.FullBook.CoxRegularLocalization
public import Toric.FanSchemeStatements

/-! # Specified Cox chart comparisons and face-localization statements

The comparison is constrained on constants and every character by an explicit
cleared-denominator formula. Existence remains a proposition to be proved.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ConeMorphismStatements

namespace Toric.FullBook.CoxChartComparison

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)

/-- [source] CLS2011 [locator] character substitution preceding equation (5.3.1).
[relation] integer exponent after multiplication by the kth power of x-hat-sigma.
[status] construction [scope] only rays outside sigma receive the denominator-clearing exponent. -/
def clearedExponent (σ : Cone n) (m : Lattice n) (k : ℕ) (i : Fin R.count) : ℤ := by
  classical
  exact pairing m (R.vector i) + if realize (R.vector i) ∈ σ then 0 else (k : ℤ)

/-- [source] CLS2011 [locator] character substitution preceding equation (5.3.1).
[relation] the polynomial numerator with the prescribed cleared exponent vector.
[status] construction [scope] the formula is used only with explicit nonnegativity of every exponent. -/
def numerator (σ : Cone n) (m : Lattice n) (k : ℕ) : CoxRing.Ring R := by
  classical
  exact MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
    (fun i => (clearedExponent R σ m k i).toNat)) 1

/-- [source] CLS2011 [locator] denominator clearing preceding equation (5.3.1).
[relation] a dual-cone character has a polynomial numerator after a sufficiently large complement power.
[status] statement; unproved [scope] the cone is an actual fan cone; nonnegativity is required on all ray exponents. -/
def denominatorClearingStatement : Prop :=
  ∀ (C : ConeIndex fan) (m : dualSemigroup C.val),
    ∃ k : ℕ, ∀ i, 0 ≤ clearedExponent R C.val m k i

/-- [source] CLS2011 [locator] equation (5.3.1), degree-zero assertion.
[relation] the cleared numerator has the same class degree as its denominator.
[status] statement; unproved [scope] the principal character coefficient has zero class in the actual cokernel. -/
def numeratorDegreeStatement : Prop :=
  ∀ (C : ConeIndex fan) (m : dualSemigroup C.val) (k : ℕ),
    (∀ i, 0 ≤ clearedExponent R C.val m k i) →
      numerator R C.val m k ∈ CoxGrading.piece R (k • CoxGrading.complementDegree R C.val)

/-- [source] CLS2011 [locator] the isomorphism pi_sigma^* in equation (5.3.1).
[relation] a comparison of actual rings with its prescribed action on complex constants and characters.
[status] definition [scope] this is data to be constructed, not an assumption hidden in the fan. -/
structure Comparison (C : ConeIndex fan) where
  ringEquiv : AddMonoidAlgebra ℂ (dualSemigroup C.val) ≃+* CoxAffineSheaves.ChartRing R C.val
  scalar_formula : ∀ c : ℂ,
    (ringEquiv (algebraMap ℂ (AddMonoidAlgebra ℂ (dualSemigroup C.val)) c)).val =
      algebraMap (CoxRing.Ring R) (Localization.Away (CoxRing.complementMonomial R C.val))
        (MvPolynomial.C c)
  character_formula : ∀ (m : dualSemigroup C.val) (k : ℕ),
    (∀ i, 0 ≤ clearedExponent R C.val m k i) →
      (ringEquiv (chi (k := ℂ) m)).val =
        Localization.mk (numerator R C.val m k)
          (CoxLocalization.denominator R (CoxRing.complementMonomial R C.val) k)

/-- [source] CLS2011 [locator] equation (5.3.1).
[relation] the prescribed coordinate-ring comparison exists on every fan chart.
[status] statement; unproved [scope] retains the no-torus-factor hypothesis used in section 5.1. -/
def comparisonExistsStatement : Prop :=
  CoxRing.NoTorusFactor R → ∀ C : ConeIndex fan, Nonempty (Comparison R C)

/-- [source] CLS2011 [locator] Lemma 5.3.2, horizontal face map.
[relation] transport of the actual semigroup inclusion through the specified comparison maps.
[status] construction [scope] no localization property is assumed by the construction. -/
def faceMap {C D : ConeIndex fan} (eC : Comparison R C) (eD : Comparison R D)
    (hCD : C.val ≤ D.val) :
    CoxAffineSheaves.ChartRing R D.val →+* CoxAffineSheaves.ChartRing R C.val :=
  eC.ringEquiv.toRingHom.comp
    ((faceAlgebraMap ℂ hCD).toRingHom.comp eD.ringEquiv.symm.toRingHom)

/-- [source] CLS2011 [locator] Lemma 5.3.2, commuting comparison square.
[relation] the transported face map commutes with the specified comparison isomorphisms.
[status] proved [scope] this proves the transport identity; the localization property remains a separate target. -/
theorem faceMap_comparison {C D : ConeIndex fan} (eC : Comparison R C) (eD : Comparison R D)
    (hCD : C.val ≤ D.val) (s : AddMonoidAlgebra ℂ (dualSemigroup D.val)) :
    faceMap R eC eD hCD (eD.ringEquiv s) = eC.ringEquiv (faceAlgebraMap ℂ hCD s) := by
  simp [faceMap]

/-- [source] CLS2011 [locator] Lemma 5.3.2, degree-zero face localization.
[relation] the target chart ring is the localization at the specified supporting character, with the specified face algebra map.
[status] statement; unproved [scope] uses the actual supporting face and the actual induced scalar structure, rather than an abstract ring isomorphism. -/
def faceLocalizationStatement {C D : ConeIndex fan} (eC : Comparison R C) (eD : Comparison R D)
    (hCD : C.val ≤ D.val) (m : dualSemigroup D.val) : Prop :=
  C.val = supportingFace D.val m →
    letI : Algebra (CoxAffineSheaves.ChartRing R D.val) (CoxAffineSheaves.ChartRing R C.val) :=
      (faceMap R eC eD hCD).toAlgebra
    IsLocalization.Away (eD.ringEquiv (chi (k := ℂ) m)) (CoxAffineSheaves.ChartRing R C.val)

end Toric.FullBook.CoxChartComparison
