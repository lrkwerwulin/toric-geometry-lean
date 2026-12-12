module

public import Toric.FullBook.SplitProjectiveGeometry
public import Toric.FullBook.PrimitiveNumericalRelations
public import Toric.FullBook.MoriExtremalRays

/-! # The two actual extremal Mori classes in CLS Example 7.3.5 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements
open scoped Classical

namespace Toric.FullBook.SplitProjectiveMori

variable (s r : ℕ) (a : Fin r → ℤ) (B : SplitProjectiveGeometry.Realization s r a)

/-- [source] CLS2011 [locator] e_0+...+e_r=0 in Example 7.3.5.
[relation] the EXACT original coefficient vector is zero on every base ray and one on every fiber ray.
[status] construction [scope] the original fan enumeration and its specified base/fiber labeling are retained. -/
def fiberCoefficients : Fin B.totalFan.rays.count → ℝ := fun ρ =>
  Sum.elim (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) (B.totalFan.index ρ)

/-- [source] CLS2011 [locator] v_0+...+v_s=a_1 e_1+...+a_r e_r in Example 7.3.5.
[relation] the EXACT original relation coefficients are one on each base ray, zero on e_0 and MINUS a_i on e_i for i>0.
[status] construction [scope] uses the original left-minus-right convention of Definition 6.4.10, including vanishing twists. -/
def baseCoefficients : Fin B.totalFan.rays.count → ℝ := fun ρ =>
  Sum.elim (fun _ => (1 : ℝ))
    (fun i : Fin (r + 1) => Fin.cases (0 : ℝ) (fun j => -(a j : ℝ)) i) (B.totalFan.index ρ)

variable (G : ToricAmbientVarieties.Geometry B.totalFan.fan B.colimit)
variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient B.totalFan.fan B.colimit G))
variable [IsIntegral (ToricAmbientVarieties.ambient B.totalFan.fan B.colimit G).scheme]
variable (D : ToricDualSequences.Data B.totalFan.fan B.colimit G B.totalFan.rays K)
variable (E : ToricDualSequences.Exactness B.totalFan.fan B.colimit G B.totalFan.rays K D)

/-- [source] CLS2011 [locator] the two extremal primitive relations and Mori cone in Example 7.3.5.
[relation] BOTH original collections have actual native primitive relations with the EXACT displayed coefficients; their CONSTRUCTED original numerical classes are nonzero genuine Mori faces and generate the ACTUAL Mori cone.
[status] statement; unproved [scope] numerical classes are fixed inverse values of the original beta-star intersection map. No arbitrary extremal generators or abstract two-dimensional cone is supplied. All relation and kernel proofs are conclusions. -/
def moriConclusions : Prop :=
  ∃ qF : PrimitiveRelations.Relation B.totalFan.fan B.totalFan.rays
      (SplitProjectiveFans.fiberCollection s r a B.totalFan),
  ∃ qB : PrimitiveRelations.Relation B.totalFan.fan B.totalFan.rays
      (SplitProjectiveFans.baseCollection s r a B.totalFan),
    PrimitiveNumericalRelations.coefficients B.totalFan.fan B.totalFan.rays _ qF =
      fiberCoefficients s r a B ∧
    PrimitiveNumericalRelations.coefficients B.totalFan.fan B.totalFan.rays _ qB =
      baseCoefficients s r a B ∧
    ∃ hF : PrimitiveNumericalRelations.kernelStatement B.totalFan.fan B.totalFan.rays _ qF,
    ∃ hB : PrimitiveNumericalRelations.kernelStatement B.totalFan.fan B.totalFan.rays _ qB,
      let cF := PrimitiveNumericalRelations.primitiveClass B.totalFan.fan B.totalFan.rays
        B.colimit G K D E _ qF hF
      let cB := PrimitiveNumericalRelations.primitiveClass B.totalFan.fan B.totalFan.rays
        B.colimit G K D E _ qB hB
      MoriExtremalRays.IsExtremalClass (ToricAmbientVarieties.ambient B.totalFan.fan B.colimit G) K cF ∧
      MoriExtremalRays.IsExtremalClass (ToricAmbientVarieties.ambient B.totalFan.fan B.colimit G) K cB ∧
      NefMoriCones.moriCone (ToricAmbientVarieties.ambient B.totalFan.fan B.colimit G) K =
        Submodule.span (Nonneg ℝ) {cF, cB}

/-- [source] CLS2011 [locator] the geometric and Mori assertions of Example 7.3.5.
[relation] admissible original twists give actual geometric smoothness/projectivity, exactly the two original primitive collections and their actual extremal Mori generators.
[status] statement; unproved [scope] projectivity and primitive classification are conclusions alongside extremality; they are not supplied as the desired input certificates. -/
def fullStatement : Prop := SplitProjectiveRays.Admissible s r a →
  Smooth (gluedStructureMap ℂ B.totalFan.fan B.colimit) ∧
  ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ B.totalFan.fan B.colimit) ∧
  (∀ P, CoxRing.IsPrimitiveCollection B.totalFan.rays P ↔
    P = SplitProjectiveFans.baseCollection s r a B.totalFan ∨
    P = SplitProjectiveFans.fiberCollection s r a B.totalFan) ∧
  moriConclusions s r a B G K D E

/-- [source] CLS2011 [locator] Example 7.3.5 from its ORIGINAL integer input.
[relation] the actual split bundle, exact fan geometry, actual numerical context and dual sequence exist, and the two prescribed primitive relations yield genuine extremal generators of the ACTUAL Mori cone.
[status] statement; unproved [scope] every geometric, sheaf, Q-Cartier, numerical and exactness witness is a conclusion. The only original inputs are s, r and the admissible twists. -/
def originalInputStatement : Prop := SplitProjectiveRays.Admissible s r a →
  ∃ B : SplitProjectiveGeometry.Realization s r a,
  ∃ G : ToricAmbientVarieties.Geometry B.totalFan.fan B.colimit,
    letI : IsIntegral (ToricAmbientVarieties.ambient B.totalFan.fan B.colimit G).scheme :=
      (ToricAmbientVarieties.ambient B.totalFan.fan B.colimit G).integral
    ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient B.totalFan.fan B.colimit G),
    ∃ D : ToricDualSequences.Data B.totalFan.fan B.colimit G B.totalFan.rays K,
    ∃ E : ToricDualSequences.Exactness B.totalFan.fan B.colimit G B.totalFan.rays K D,
      Smooth (gluedStructureMap ℂ B.totalFan.fan B.colimit) ∧
      ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ B.totalFan.fan B.colimit) ∧
      (∀ P, CoxRing.IsPrimitiveCollection B.totalFan.rays P ↔
        P = SplitProjectiveFans.baseCollection s r a B.totalFan ∨
        P = SplitProjectiveFans.fiberCollection s r a B.totalFan) ∧
      moriConclusions s r a B G K D E

end Toric.FullBook.SplitProjectiveMori
