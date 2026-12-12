module

public import Toric.FullBook.RelativeProjective
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # CLS 7.0.2--7.0.6, relative projectivity properties

These are proposition-valued theorem statements, except for explicitly
marked structural identities. All products and fibers are scheme products.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FullBook.RelativeProjective

namespace Toric.FullBook.RelativeProjectiveStatements

/-- [source] CLS2011 [locator] Proposition 7.0.2(a), affine case.
[relation] a finite type affine complex scheme admits the required open projective embedding.
[status] statement; unproved [scope] the finite type assumption excludes arbitrary infinite-dimensional affine spectra. -/
def affineQuasiprojectiveStatement {X : Scheme} (bX : X ⟶ complexPoint) : Prop :=
  FiniteTypeOverComplex bX → IsAffine X → IsQuasiprojective bX

/-- [source] CLS2011 [locator] Proposition 7.0.2(b).
[relation] closed subschemes of a quasiprojective complex scheme are quasiprojective with their induced structure map.
[status] statement; unproved [scope] actual closed immersion, with no separately chosen scalar structure. -/
def closedQuasiprojectiveStatement {X Y : Scheme} (i : X ⟶ Y)
    (bY : Y ⟶ complexPoint) : Prop :=
  IsClosedImmersion i → IsQuasiprojective bY → IsQuasiprojective (i ≫ bY)

/-- [source] CLS2011 [locator] Proposition 7.0.2(c).
[relation] the actual fiber product over C is quasiprojective.
[status] statement; unproved [scope] not the absolute scheme product over Spec Z. -/
def productQuasiprojectiveStatement {X Y : Scheme}
    (bX : X ⟶ complexPoint) (bY : Y ⟶ complexPoint) : Prop :=
  IsQuasiprojective bX → IsQuasiprojective bY →
    IsQuasiprojective (pullback.fst bX bY ≫ bX)

/-- [source] CLS2011; StacksProject [locator] Proposition 7.0.4(a); morphisms.tex, lemma-locally-projective-proper.
[relation] common-line-bundle projectivity implies the actual scheme properness predicate.
[status] statement; unproved [scope] properness is finite type, separated and universally closed. -/
def properStatement {X Y : Scheme} (f : X ⟶ Y) (bY : Y ⟶ complexPoint) : Prop :=
  IsProjective f bY → IsProper f

/-- [source] CLS2011 [locator] Proposition 7.0.4(b).
[relation] every actual scheme fiber is projective over its point's residue field.
[status] statement; unproved [scope] this also describes nonclosed scheme points, whose residue fields need not be C. -/
def fiberStatement {X Y : Scheme} (f : X ⟶ Y) (bY : Y ⟶ complexPoint) : Prop :=
  IsProjective f bY → ∀ y : Y,
    ProjectiveGeometry.IsProjectiveOverAffine (Y.residueField y) (f.fiberToSpecResidueField y)

/-- [source] CLS2011 [locator] Proposition 7.0.5(a).
[relation] composition of the specified relative projective morphisms.
[status] statement; unproved [scope] the two complex structures are required to agree by composition. -/
def compositionStatement {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z)
    (bZ : Z ⟶ complexPoint) : Prop :=
  FiniteTypeOverComplex bZ → IsProjective f (g ≫ bZ) → IsProjective g bZ →
    IsProjective (f ≫ g) bZ

/-- [source] CLS2011 [locator] Proposition 7.0.5(b).
[relation] a closed immersion admits the common-line-bundle local section description.
[status] statement; unproved [scope] target is finite type over C as in the book. -/
def closedImmersionStatement {X Y : Scheme} (i : X ⟶ Y)
    (bY : Y ⟶ complexPoint) : Prop :=
  FiniteTypeOverComplex bY → IsClosedImmersion i → IsProjective i bY

/-- [source] CLS2011 [locator] Proposition 7.0.5(c).
[relation] equivalence of the common-line-bundle definition and an actual projective-space embedding over C.
[status] statement; unproved [scope] compares two independent definitions, rather than declaring them equal. -/
def absoluteComparisonStatement {X : Scheme} (bX : X ⟶ complexPoint) : Prop :=
  FiniteTypeOverComplex bX →
    (IsProjective bX (𝟙 complexPoint) ↔ ProjectiveGeometry.IsProjectiveOverAffine ℂ bX)

/-- [source] CLS2011 [locator] Proposition 7.0.6.
[relation] proper iff projective when the domain has the specified quasiprojective complex structure.
[status] statement; unproved [scope] both domain and target are finite type over C; quasiprojectivity is not inferred from properness. -/
def properIffProjectiveStatement {X Y : Scheme} (f : X ⟶ Y)
    (bY : Y ⟶ complexPoint) : Prop :=
  FiniteTypeOverComplex bY → IsQuasiprojective (f ≫ bY) →
    (IsProper f ↔ IsProjective f bY)

/-- [source] CLS2011 [locator] (7.0.2) and proof of Proposition 7.0.6.
[relation] the exact paired map with a proper first component and open-immersion second component is a closed immersion.
[status] statement; unproved [scope] the second target is projective over C, hence separated; the paired map is not chosen existentially. -/
def properGraphStatement {X Y Z : Scheme} (f : X ⟶ Y) (g : X ⟶ Z)
    (bY : Y ⟶ complexPoint) (bZ : Z ⟶ complexPoint)
    (h : f ≫ bY = g ≫ bZ) : Prop :=
  ProjectiveGeometry.IsProjectiveOverAffine ℂ bZ → IsOpenImmersion g → IsProper f →
    IsClosedImmersion (pullback.lift f g h)

end Toric.FullBook.RelativeProjectiveStatements
