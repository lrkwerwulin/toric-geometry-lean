module

public import Toric.FullBook.NormalFanToricSchemes

/-! # Exercise6.2.9: the ACTUAL sum preserves the SAME original toric variety

The source's X_Sigma is interpreted in its fixed ORIGINAL torus, as in the
written normal-fan classification in6.2.14. Arbitrary abstract scheme
isomorphisms or a free lattice automorphism do not replace this source domain.
-/

@[expose] public noncomputable section

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements

namespace Toric.FullBook.MinkowskiSameToricVariety

open CLS.Chapter02.Polytopes NormalFanToricSchemes

variable {n : ℕ} (P Q : Set (RealSpace n)) (S : Set (Cone n))

/-- [source] CLS2011 [locator] SAME original X_Sigma inExercise6.2.9, toric-identity reading from6.2.14.
[relation] ACTUAL isomorphism of specified original native chart colimits preserves C, SAME original torus identity and EVERY original translation.
[status] definition [scope] actual given source/target realizations, not merely existence of unrelated abstract isomorphic varieties. -/
def OverOriginalTorus {T U : Set (Cone n)} (A : OriginalRealization T)
    (B : OriginalRealization U) (i : originalSpace T A ≅ originalSpace U B) : Prop :=
  i.hom ≫ gluedStructureMap ℂ B.fan B.colimit = gluedStructureMap ℂ A.fan A.colimit ∧
  ToricBoundaryStatements.fanTorusInclusion ℂ A.fan A.colimit ≫ i.hom =
    ToricBoundaryStatements.fanTorusInclusion ℂ B.fan B.colimit ∧
  ∀ t : Torus ℂ n,
    FanTorusAction.translation A.fan A.colimit t ≫ i.hom =
      i.hom ≫ FanTorusAction.translation B.fan B.colimit t

/-- [source] CLS2011 [locator] Exercise6.2.9, normal-fan content.
[relation] ACTUAL original Minkowski sum is full-dimensional lattice and BOTH native normal-fan constructions equal the SAME original fan S.
[status] statement; unproved [scope] original lattice/sets/translation retained, including rankzero; sum is not a freely supplied full-polytope witness. -/
def sameFanStatement : Prop :=
  LatticePolytope P → FullDimensional P → LatticePolytope Q → FullDimensional Q →
  CLS.Chapter02.NormalFans.normalFan P = S → CLS.Chapter02.NormalFans.normalFan Q = S →
    LatticePolytope (minkowskiSum P Q) ∧ FullDimensional (minkowskiSum P Q) ∧
    CLS.Chapter02.NormalFans.normalFan (minkowskiSum P Q) = S ∧
    DegenerateNormalFans.normalFan (minkowskiSum P Q) = S

/-- [source] CLS2011 [locator] Exercise6.2.9, geometric SAME X_Sigma conclusion.
[relation] for EVERY specified original source and X_Sigma realization and EVERY given original-torus-preserving source comparison, ACTUAL sum fan has native geometry and an isomorphism to THAT SAME specified X_Sigma.
[status] statement; unproved [scope] all sum realization/geometry/isomorphism witnesses are outputs; neither a free target variety nor only fan equinumerosity substitutes. -/
def sameModelStatement : Prop :=
  ∀ (A : OriginalRealization (CLS.Chapter02.NormalFans.normalFan P))
    (B : OriginalRealization (CLS.Chapter02.NormalFans.normalFan Q))
    (X : OriginalRealization S),
    ToricAmbientVarieties.Geometry A.fan A.colimit →
    ToricAmbientVarieties.Geometry B.fan B.colimit →
    ToricAmbientVarieties.Geometry X.fan X.colimit →
    ∀ (iP : originalSpace _ A ≅ originalSpace _ X)
      (iQ : originalSpace _ B ≅ originalSpace _ X),
      OverOriginalTorus A X iP → OverOriginalTorus B X iQ →
      ∃ C : OriginalRealization (CLS.Chapter02.NormalFans.normalFan (minkowskiSum P Q)),
        ToricAmbientVarieties.Geometry C.fan C.colimit ∧
        ∃ i : originalSpace _ C ≅ originalSpace _ X, OverOriginalTorus C X i

/-- [source] CLS2011 [locator] ALLExercise6.2.9 source hypotheses/conclusion.
[relation] full original lattice P,Q yielding SAME original torus-fixed X_Sigma have ACTUAL full lattice sum with SAME literal original fans and SAME original toric structure, uniformly for EVERY specified native X_Sigma model.
[status] statement; unproved [scope] only original source polytope/domain hypotheses are premises; all technical sum data/geometry/comparisons output. SameOriginalToricStructure is the contextual original-torus/fan reading, not a claimed arbitrary abstract-isomorphism theorem. -/
def originalInputStatement : Prop :=
  LatticePolytope P → FullDimensional P → LatticePolytope Q → FullDimensional Q →
  SameOriginalToricStructure (CLS.Chapter02.NormalFans.normalFan P) S →
  SameOriginalToricStructure (CLS.Chapter02.NormalFans.normalFan Q) S →
    LatticePolytope (minkowskiSum P Q) ∧ FullDimensional (minkowskiSum P Q) ∧
    CLS.Chapter02.NormalFans.normalFan P = S ∧ CLS.Chapter02.NormalFans.normalFan Q = S ∧
    CLS.Chapter02.NormalFans.normalFan (minkowskiSum P Q) = S ∧
    DegenerateNormalFans.normalFan (minkowskiSum P Q) = S ∧
    SameOriginalToricStructure (CLS.Chapter02.NormalFans.normalFan (minkowskiSum P Q)) S ∧
    sameModelStatement P Q S

end Toric.FullBook.MinkowskiSameToricVariety
