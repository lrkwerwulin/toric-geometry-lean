module

public import Toric.FullBook.PolytopeSectionNormalization

/-! # The height-graded semigroup algebra in the proof of CLS 5.4.8 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric Toric.FanoMirrorStatements Toric.PolytopeSupportStatements
open Toric.CLS.Chapter02.Polytopes

namespace Toric.FullBook.PolytopeConeRing

variable {n : ℕ} {P : Set (RealSpace n)} (A : PolytopeDivisors.Data P)

/-- [source] CLS2011 [locator] proof of Theorem 5.4.8, C[C(P) intersect (M times Z)].
[relation] the actual complex semigroup algebra of the lattice points of the homogenized cone.
[status] construction [scope] uses the existing explicit last-coordinate cone and lattice. -/
abbrev Ring (P : Set (RealSpace n)) := AddMonoidAlgebra ℂ (coneLatticePoints P)

/-- [source] CLS2011 [locator] character chi^m t^k in the proof of Theorem 5.4.8.
[relation] the canonical basis monomial at an actual cone lattice point.
[status] construction [scope] coefficient is one, and the last lattice coordinate records height. -/
def monomial (u : coneLatticePoints P) : Ring P := AddMonoidAlgebra.single u (1 : ℂ)

/-- [source] CLS2011 [locator] height grading in the proof of Theorem 5.4.8.
[relation] the span of precisely the cone characters with specified last coordinate.
[status] construction [scope] this constructs the actual submodule without assuming a grading theorem. -/
def heightPiece (d : ℕ) : Submodule ℂ (Ring P) :=
  Submodule.span ℂ {f | ∃ u : coneLatticePoints P,
    u.val (Fin.last n) = (d : ℤ) ∧ f = monomial u}

/-- [source] CLS2011 [locator] the nonnegative height grading in the proof of Theorem 5.4.8.
[relation] all actual lattice points of the homogenized polytope cone have nonnegative height.
[status] statement; unproved [scope] excludes negative integer degrees by an explicit geometric assertion. -/
def heightNonnegativeStatement : Prop :=
  ∀ u : coneLatticePoints P, 0 ≤ u.val (Fin.last n)

/-- [source] CLS2011 [locator] S_(k alpha) character basis in the proof of Theorem 5.4.8.
[relation] the prescribed homogenization of a section exponent for kD_P, retained in external degree k.
[status] construction [scope] coefficient-class compatibility follows from the additive quotient map. -/
def sectionCharacter (k : ℕ) (m : sectionExponents A.rays (k • A.coefficients)) :
    PolytopeCoordinateRing.SectionRing A :=
  CoxSectionRing.component A.rays (PolytopeCoordinateRing.degree A) k
    ⟨(CoxHomogenization.monomial A.rays (k • A.coefficients) m).val, by
      have hm := (CoxHomogenization.monomial A.rays (k • A.coefficients) m).property
      simpa only [CoxSectionRing.family, PolytopeCoordinateRing.degree, map_nsmul] using hm⟩

/-- [source] CLS2011 [locator] the graded isomorphism in the proof of Theorem 5.4.8.
[relation] a comparison must send every prescribed section character to chi^m t^k and each actual graded submodule to the height submodule.
[status] structure definition [scope] contains only the requested comparison and its explicit laws; existence is stated separately. -/
structure Comparison where
  equiv : PolytopeCoordinateRing.SectionRing A ≃ₐ[ℂ] Ring P
  cone_mem : ∀ (k : ℕ) (m : sectionExponents A.rays (k • A.coefficients)),
    heightLift m.val (k : ℤ) ∈ coneLatticePoints P
  character : ∀ (k : ℕ) (m : sectionExponents A.rays (k • A.coefficients)),
    equiv (sectionCharacter A k m) = monomial ⟨heightLift m.val (k : ℤ), cone_mem k m⟩
  graded : ∀ k : ℕ,
    (CoxSectionRing.grading A.rays (PolytopeCoordinateRing.degree A) k).map equiv.toLinearMap =
      heightPiece (P := P) k

/-- [source] CLS2011 [locator] graded algebra isomorphism used in Theorem 5.4.8(a).
[relation] existence of the explicitly character-compatible and height-compatible comparison.
[status] statement; unproved [scope] full-dimensional lattice-polytope data is explicit, and no very-ampleness assumption is needed for this comparison. -/
def comparisonStatement : Prop := Nonempty (Comparison A)

/-- [source] CLS2011 [locator] normality of the cone semigroup algebra in the proof of Theorem 5.4.8(a).
[relation] the specified cone lattice-point algebra is a normal domain.
[status] statement; unproved [scope] the data supplies a lattice polytope; no arbitrary normal ring substitutes for this algebra. -/
def normalityStatement (_A : PolytopeDivisors.Data P) : Prop :=
  IsDomain (Ring P) ∧ IsIntegrallyClosed (Ring P)

/-- [source] CLS2011 [locator] Exercise 5.4.5 and the normalization argument in Theorem 5.4.8(b).
[relation] the height-one lattice points generate the full ambient lattice as an additive group.
[status] statement; unproved [scope] full dimensionality is supplied by A; the group is not silently replaced by a saturated ambient lattice. -/
def fullLatticeStatement (_A : PolytopeDivisors.Data P) : Prop :=
  VeryAmple P → AddSubgroup.closure (heightOneGenerators P) = ⊤

/-- [source] CLS2011 [locator] Exercise 5.4.5, hint using Z' A.
[relation] all differences of lattice points of P generate the whole original lattice.
[status] statement; unproved [scope] this is the first-n-coordinates version of M times {0}. -/
def differenceLatticeStatement (_A : PolytopeDivisors.Data P) : Prop :=
  VeryAmple P → AddSubgroup.closure
    {m : Lattice n | ∃ p q : LatticePoints P, m = p.val - q.val} = ⊤

end Toric.FullBook.PolytopeConeRing
