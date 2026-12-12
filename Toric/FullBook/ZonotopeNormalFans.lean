module

public import Toric.FullBook.MinkowskiNormalFans
public import Toric.CLS.Chapter02.ForwardBridges

/-! # Actual zonotopes and their central hyperplane arrangements

The arrangement is made from the original segment directions and the actual
coordinate pairing. Zero segments are harmless in the all-representations
formula. The source existence statement supplies a presentation with genuine
nonzero normals, rather than calling the whole space a hyperplane.
-/

@[expose] public noncomputable section

open Toric

namespace Toric.FullBook.ZonotopeNormalFans

open CLS.Chapter02.Polytopes
open GeneralizedFans DegenerateNormalFans

variable {n r : ℕ}

/-- [source] CLS2011 [locator] zonotopes before Proposition 6.2.18.
[relation] the actual finite Minkowski sum of the specified closed segments, with the original empty-sum convention.
[status] definition reuse [scope] arbitrary real endpoints are permitted; lattice hypotheses are imposed on the resulting source polytope. -/
abbrev segmentSum (a b : Fin r → RealSpace n) : Set (RealSpace n) :=
  CLS.Chapter02.ForwardBridges.segmentSum a b

/-- [source] CLS2011 [locator] central hyperplanes H_i in the proof of Proposition 6.2.18.
[relation] the actual original direction functional's kernel through the origin.
[status] construction [scope] this is a proper hyperplane when the specified direction is nonzero. -/
def hyperplane (a : RealSpace n) : Submodule ℝ (RealSpace n) := (realPairing a).ker

/-- [source] CLS2011 [locator] fan determined by the central arrangement in Proposition 6.2.18.
[relation] ALL closed sign cones of the original linear forms, including every sign-zero face.
[status] definition reuse [scope] the same actual arrangement construction was used in the Chapter2 forward reference. -/
abbrev arrangementFan (a : Fin r → RealSpace n) : Set (Cone n) :=
  CLS.Chapter02.NormalFans.arrangementFan a

/-- [source] CLS2011 [locator] proof of Proposition 6.2.18 via Proposition 6.2.13 and Example 6.2.4.
[relation] the normal fan of the actual segment sum equals the sign fan of its ORIGINAL directions.
[status] statement; unproved [scope] lower affine dimensions and zero-length segments are included; the resulting polytope is required to be a lattice polytope. -/
def segmentSumStatement (a b : Fin r → RealSpace n) : Prop :=
  LatticePolytope (segmentSum a b) →
    IsComplete (normalFan (segmentSum a b)) ∧
    normalFan (segmentSum a b) = arrangementFan (fun i => b i - a i)

/-- [source] CLS2011 [locator] Proposition 6.2.18, with the concluding intersection H_1 intersect ... intersect H_s={0}.
[relation] a genuine central arrangement with nonzero normals, EXACT normal-fan equality and trivial actual common kernel.
[status] statement; unproved [scope] original lattice-polytope, zonotope and FULL-DIMENSIONAL hypotheses are retained; no integrality of a particular segment presentation is assumed. -/
def arrangementStatement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → FullDimensional P → CLS.Chapter02.NormalFans.Zonotope P →
    ∃ (s : ℕ) (a : Fin s → RealSpace n),
      (∀ i, a i ≠ 0) ∧ normalFan P = arrangementFan a ∧
      CLS.Chapter02.NormalFans.IsFan (arrangementFan a) ∧
      (∀ u : RealSpace n, (∀ i, u ∈ hyperplane (a i)) → u = 0)

/-- [source] CLS2011 [locator] Example 6.2.17 and its written three-segment decomposition.
[relation] the exact original hexagon equals [0,e1]+[0,e2]+[0,e1+e2], and its actual normal fan is the corresponding original three-line arrangement.
[status] statement; unproved [scope] reuses identical original coordinates; no unavailable figure is claimed to have been visually checked. -/
def hexagonStatement : Prop :=
  let e₁ : RealSpace 2 := ![1, 0]
  let e₂ : RealSpace 2 := ![0, 1]
  let a : Fin 3 → RealSpace 2 := ![e₁, e₂, e₁ + e₂]
  CLS.Chapter02.NormalFans.hexagon = segmentSum (fun _ : Fin 3 => 0) a ∧
  CLS.Chapter02.NormalFans.Zonotope CLS.Chapter02.NormalFans.hexagon ∧
  normalFan CLS.Chapter02.NormalFans.hexagon = arrangementFan a ∧
  (∀ u : RealSpace 2, (∀ i, u ∈ hyperplane (a i)) → u = 0)

end Toric.FullBook.ZonotopeNormalFans
