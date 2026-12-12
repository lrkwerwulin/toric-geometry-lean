module

public import Toric.FullBook.SplitProjectiveGeometry

/-! # Actual sums of projective twisting sheaves and the twist in Exercise 7.3.8 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry

namespace Toric.FullBook.ProjectiveTwistSums

variable (n r : ℕ) (d : Fin r → ℤ)

/-- [source] CLS2011 [locator] sums of O(d_i) in Exercises 7.3.7--7.3.8.
[relation] the actual finite biproduct of the specified twisting-transition sheaves.
[status] construction [scope] includes rank zero as a sheaf sum, without assigning a projectivization to it. -/
def sheaf (T : ∀ i, ProjectiveLineBundles.Realization n (d i)) : (ProjectiveLineBundleData.Base n).Modules :=
  FiniteSheafSums.directSum _ (fun i => (T i).sections.moduleSheaf)

/-- [source] CLS2011 [locator] tensoring the split sheaf by O(k), Exercise 7.3.8(b).
[relation] the shifted sum agrees with the tensor sheaf of the original sum and the specified O(k).
[status] statement; unproved [scope] each summand and the tensor sheaf are constructed independently. -/
def shiftComparisonStatement (k : ℤ) (T : ∀ i, ProjectiveLineBundles.Realization n (d i))
    (L : ProjectiveLineBundles.Realization n k)
    (T' : ∀ i, ProjectiveLineBundles.Realization n (d i + k)) : Prop :=
  Nonempty (sheaf n r (fun i => d i + k) T' ≅
    Toric.CartierTensorStatements.tensorSheaf (ProjectiveLineBundleData.Base n)
      (sheaf n r d T) L.sections.moduleSheaf)

/-- [source] CLS2011 [locator] the trivial summand O=O(0), Exercise 7.3.8(b).
[relation] the fixed zero-exponent realization has the actual structure-module sheaf as its section sheaf.
[status] statement; unproved [scope] an arbitrary object is not named O by fiat. -/
def zeroTwistStatement (T : ProjectiveLineBundles.Realization n 0) : Prop :=
  Nonempty (T.sections.moduleSheaf ≅ SheafOfModules.unit (ProjectiveLineBundleData.Base n).ringCatSheaf)

/-- [source] CLS2011 [locator] original split degrees in Example 7.3.5.
[relation] include the zero degree before the specified a_1,...,a_r.
[status] construction [scope] book indices are represented by zero and successors. -/
def originalDegree (a : Fin r → ℤ) (i : Fin (r + 1)) : ℤ := Fin.cases 0 a i

/-- [source] CLS2011 [locator] O(1),O(a_1+1),...,O(a_r+1), Exercise 7.3.8(b).
[relation] add one to every original degree, including the initial zero.
[status] construction [scope] the first summand really has degree one. -/
def positiveDegree (a : Fin r → ℤ) (i : Fin (r + 1)) : ℤ := originalDegree r a i + 1

/-- [source] CLS2011 [locator] the first shifted degree in Exercise 7.3.8(b).
[relation] the original O summand shifts to O(1).
[status] proved [scope] direct evaluation of the fixed degree family. -/
theorem positiveDegree_zero (a : Fin r → ℤ) : positiveDegree r a 0 = 1 := rfl

/-- [source] CLS2011 [locator] the other shifted degrees in Exercise 7.3.8(b).
[relation] each original degree a_i shifts to a_i+1.
[status] proved [scope] direct evaluation at a successor index. -/
theorem positiveDegree_succ (a : Fin r → ℤ) (i : Fin r) : positiveDegree r a i.succ = a i + 1 := rfl

variable (s : ℕ) (a : Fin r → ℤ) (B : SplitProjectiveGeometry.Realization s r a)

/-- [source] CLS2011 [locator] Exercise 7.3.8(b).
[relation] the original split toric projective bundle is isomorphic over P^s to the projectivization of the explicitly shifted sum.
[status] statement; unproved [scope] supplies all shifted sheaves and their actual dual-convention projectivization. -/
def twistBundleStatement : Prop := SplitProjectiveRays.Admissible s r a →
  ∃ (T : ∀ i : Fin (r + 1), ProjectiveLineBundles.Realization s (positiveDegree r a i))
    (P : SheafProjectivization.Data (ProjectiveLineBundleData.Base s)
      (ProjectiveGeometry.projectiveProjection ℂ s) (sheaf s (r + 1) (positiveDegree r a) T) r),
    ∃ e : SplitProjectiveGeometry.space s r a B ≅ P.projectiveBundle.total,
      e.hom ≫ P.projectiveBundle.projection = SplitProjectiveGeometry.projection s r a B

/-- [source] CLS2011 [locator] Exercise 7.3.8(a).
[relation] projectivity of the actual original fan scheme over the complex base.
[status] statement; unproved [scope] uses the fixed structure map rather than an arbitrary projective presentation. -/
def projectivityStatement : Prop := SplitProjectiveRays.Admissible s r a →
  ProjectiveGeometry.IsProjectiveOverAffine ℂ
    (Toric.FanSchemeStatements.gluedStructureMap ℂ B.totalFan.fan B.colimit)

end Toric.FullBook.ProjectiveTwistSums
