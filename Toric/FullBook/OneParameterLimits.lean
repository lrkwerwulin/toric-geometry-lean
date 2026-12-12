module

public import Toric.FullBook.AffineMonomialLimits
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # FULL3.2.2: original one-parameter subgroup limits and regular affine-line extensions -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory AlgebraicGeometry Filter
open Toric.FanoMirrorStatements Toric.ConeMorphismStatements
open scoped Topology

namespace Toric.FullBook.OneParameterLimits

open AffineMonomialLimits

variable {n : ℕ} (C : Cone n)

/-- [source] CLS2011 [locator] SAME original lambda^u inProposition3.2.2.
[relation] actual original oneParameter u followed by actual original affine torus inclusion.
[status] construction [scope] original integer lattice and positive character/cocharacter pairing retained; zero argument is ignored by actual punctured limit filter. -/
def parameter (u : Lattice n) : ℂ → Points C := torusPath C (oneParameter u)

/-- [source] CLS2011 [locator] chi^m(lambda^u(t))=t^<m,u>,Proposition3.2.2.
[relation] EVERY original dual-semigroup monomial of the actual parameter has the EXACT original integer power at EVERY nonzero complex argument.
[status] proved [scope] positive original pairing, all original exponents and all complex units, not only a chosen generating family. -/
theorem parameter_value (u : Lattice n) (z : ℂ) (hz : z ≠ 0) (m : dualSemigroup C) :
    values C (parameter C u z) m = z ^ pairing m.val u := by
  change (character m.val (AffineMonomialLimits.extend (oneParameter u) z) : ℂ) = _
  rw [extend_of_ne _ z hz, character_oneParameter, Units.val_zpow_eq_zpow_val]
  rfl

/-- [source] CLS2011 [locator] ORIGINAL distinguished gamma_sigma inProposition3.2.2.
[relation] same native zero/one semigroup point as the independently constructed original actual orbit.
[status] definition reuse [scope] not a freely chosen or coordinatewise all-ones point. -/
def distinguished : Points C :=
  OrbitConeStatements.orbitDistinguishedPoint ℂ (C := C) (F := C) le_rfl

/-- [source] CLS2011 [locator] FULL existence equivalence inProposition3.2.2.
[relation] original integral u lies in SAME cone iff SAME actual one-parameter path has an actual classical affine limit.
[status] statement; unproved [scope] all original integral cocharacters, not only relative-interior ones. -/
def existenceStatement : Prop := ∀ u : Lattice n,
  realize u ∈ C ↔ HasLimit C (oneParameter u)

/-- [source] CLS2011 [locator] FULL relative-interior assertion inProposition3.2.2.
[relation] actual native convergence to SAME original gamma_sigma for EVERY original relative-interior cocharacter.
[status] statement; unproved [scope] actual relative interior of original real span, including lower-dimensional and zero cones. -/
def distinguishedStatement : Prop := ∀ u : Lattice n,
  realize u ∈ Toric.CLS.Chapter01.Cones.relativeInterior C →
    Tendsto (parameter C u) atZero (@nhds _ (classicalTopology C) (distinguished C))

/-- [source] CLS2011 [locator] ALL original limit monomials in proof3.2.2 andExercise3.2.2(b).
[relation] limit point has exact original ZERO/ONE values determined by original integer pairings.
[status] statement; unproved [scope] all point/existence/nonnegativity/formula witnesses are conclusions, no zero-evaluation semigroup map with negative exponents is postulated. -/
def monomialLimitStatement : Prop := ∀ u : Lattice n, realize u ∈ C →
  ∃ p : Points C, Tendsto (parameter C u) atZero (@nhds _ (classicalTopology C) p) ∧
    ∀ m : dualSemigroup C, 0 ≤ pairing m.val u ∧
      values C p m = if pairing m.val u = 0 then 1 else 0

/-- [source] CLS2011 [locator] relative-interior strictness used in3.2.2, referencingExercise1.2.2.
[relation] EXACT original integer pairing vanishes precisely on ENTIRE original annihilator and is positive on every other dual-semigroup exponent.
[status] statement; unproved [scope] real-span relative interior retained, not ordinary interior of the ambient space. -/
def interiorPairingStatement : Prop := ∀ u : Lattice n,
  realize u ∈ Toric.CLS.Chapter01.Cones.relativeInterior C →
    ∀ m : dualSemigroup C,
      (m.val ∈ OrbitConeStatements.annihilatorLattice C ↔ pairing m.val u = 0) ∧
      (m.val ∉ OrbitConeStatements.annihilatorLattice C ↔ 0 < pairing m.val u)

/-- [source] CLS2011 [locator] original affine line used by one-parameter limits,3.2.2.
[relation] actual polynomial affine line over SAME original C.
[status] construction [scope] native scheme, not an abstract curve or point set. -/
abbrev line : Scheme := Spec (CommRingCat.of (Polynomial ℂ))

/-- [source] CLS2011 [locator] actual scalar argument of an affine-line extension,3.2.2.
[relation] Spec of actual polynomial evaluation at the SAME complex number.
[status] construction [scope] every original scalar argument, including zero. -/
def linePoint (z : ℂ) : Spec (CommRingCat.of ℂ) ⟶ line :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z))

/-- [source] CLS2011 [locator] actual original semigroup point inU_sigma,3.2.2.
[relation] canonical native Spec of SAME C-algebra evaluation.
[status] construction [scope] scalar preserving, not a chosen scheme-prime point. -/
def pointMorphism (hC : RationalPolyhedral C) (p : Points C) :
    Spec (CommRingCat.of ℂ) ⟶ coneScheme ℂ hC :=
  Spec.map (CommRingCat.ofHom (pointEquiv p).toRingHom)

/-- [source] CLS2011 [locator] regular extension of SAME lambda^u at zero,3.2.2.
[relation] actual contravariant Spec of a SAME-complex-scalar algebra map to C[t].
[status] construction conditional on actual algebra map [scope] main statement concludes existence and exact EVERY-original-monomial formula of that map. -/
def extensionMorphism (hC : RationalPolyhedral C)
    (F : AddMonoidAlgebra ℂ (dualSemigroup C) →ₐ[ℂ] Polynomial ℂ) : line ⟶ coneScheme ℂ hC :=
  Spec.map (CommRingCat.ofHom F.toRingHom)

/-- [source] CLS2011 [locator] regular one-parameter extension underlying3.2.2's limit, and original coefficient formulas.
[relation] SAME original lambda^u has an ACTUAL polynomial Spec extension with every original exponent and ALL complex-point comparisons fixed.
[status] statement; unproved [scope] no arbitrary affine-line map/limit point/power/nonnegativity certificate as input; all witnesses are outputs. Not a claim that an arbitrary exercise function is regular. -/
def regularExtensionStatement (hC : RationalPolyhedral C) : Prop :=
  ∀ u : Lattice n, realize u ∈ C →
    ∃ (F : AddMonoidAlgebra ℂ (dualSemigroup C) →ₐ[ℂ] Polynomial ℂ) (p : Points C),
      (∀ m : dualSemigroup C, 0 ≤ pairing m.val u ∧
        F (chi m) = Polynomial.X ^ (pairing m.val u).toNat) ∧
      (∀ (z : ℂ) (_hz : z ≠ 0), linePoint z ≫ extensionMorphism C hC F =
        pointMorphism C hC (parameter C u z)) ∧
      linePoint 0 ≫ extensionMorphism C hC F = pointMorphism C hC p ∧
      Tendsto (parameter C u) atZero (@nhds _ (classicalTopology C) p) ∧
      (realize u ∈ Toric.CLS.Chapter01.Cones.relativeInterior C →
        linePoint 0 ≫ extensionMorphism C hC F = pointMorphism C hC (distinguished C))

/-- [source] CLS2011 [locator] FULLProposition3.2.2, required genericExercise3.2.2 and listed original monomial/relative-interior/regular-extension details.
[relation] actual original one-parameter limit criterion, SAME original gamma_sigma and ALL original character values.
[status] statement; unproved [scope] original strongly convex rational polyhedral cone hypotheses retained. All desired analytic/algebraic existence and comparisons are outputs; arbitrary-function criterion is not restricted to one-parameter subgroups. -/
def originalInputStatement : Prop := StronglyConvex C → ∀ hC : RationalPolyhedral C,
  AffineMonomialLimits.originalInputStatement C ∧ existenceStatement C ∧ distinguishedStatement C ∧
    monomialLimitStatement C ∧ interiorPairingStatement C ∧ regularExtensionStatement C hC

end Toric.FullBook.OneParameterLimits
