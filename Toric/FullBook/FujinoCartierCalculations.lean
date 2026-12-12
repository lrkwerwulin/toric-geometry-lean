module

public import Toric.FullBook.FujinoCounterexampleFan

/-! # Exact integral Cartier characters of the Fujino nef generator -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric Toric.FanoMirrorStatements Toric.PolytopeSupportStatements
open Toric.FullBook.FujinoCounterexampleFan
open scoped Classical

namespace Toric.FullBook.FujinoCartierCalculations

/-- [source] CLS2011 [locator] 3(D_1+D_4) in Example 6.3.26 and Exercise 6.3.5(c).
[relation] the EXACT original six integer coefficients of the original nef generator.
[status] construction [scope] original labels one and four have coefficient THREE, all others ZERO. -/
def generatorVector : Fin 6 → ℤ := ![3, 0, 0, 3, 0, 0]

/-- [source] CLS2011 [locator] Cartier calculation required by Exercise 6.3.5(b)(c).
[relation] the six integral local characters obtained by solving the EXACT original ray equations for 3(D_1+D_4).
[status] construction [scope] derived coordinates, not a transcription of an additional displayed formula. The original six maximal cones retain their source order and four-ray cones. -/
def generatorParts : Fin 6 → Lattice 3 :=
  ![![-2, 1, -1], ![-3, 0, 0], ![-3, 0, 0], ![-3, 3, 0], ![0, 0, 0], ![-2, 1, 1]]

/-- [source] CLS2011 [locator] the original Cartier ray equations in Exercise 6.3.5(b)(c).
[relation] the displayed derived integer characters satisfy EVERY exact original maximal-cone equation with the original negative coefficient sign.
[status] proved [scope] finite exact integer computation; this alone is not the geometric Cartier or nef comparison. -/
theorem generator_equations : CharacterEquations generatorVector generatorParts := by
  unfold CharacterEquations
  decide

/-- [source] CLS2011 [locator] the convexity calculation for Exercise 6.3.5(c).
[relation] EVERY derived original local character lies in EVERY original ray half-space of the original coefficient polyhedron.
[status] proved [scope] all thirty-six inequalities are exact integer inequalities. Geometric nefness and assembly are separate targets. -/
theorem generator_inequalities : ∀ j i : Fin 6,
    -generatorVector i ≤ pairing (generatorParts j) (ray i) := by decide

variable (A : Data)

/-- [source] CLS2011 [locator] the actual local Cartier data needed by Exercise 6.3.5(b)(c).
[relation] the original generator has NATIVE integral local Cartier data on EVERY original fan cone, and EVERY such datum has EXACTLY the derived characters on the SIX original maximal cones.
[status] statement; unproved [scope] extension from maximal cones to all faces is an existence conclusion. No global geometric Cartier divisor or nef assertion is defined by these inequalities. -/
def localDataStatement : Prop :=
  Nonempty (LocalCartierData A.fan A.rays (coefficients A generatorVector)) ∧
  ∀ d : LocalCartierData A.fan A.rays (coefficients A generatorVector),
    characterSystem A generatorVector d = generatorParts

end Toric.FullBook.FujinoCartierCalculations
