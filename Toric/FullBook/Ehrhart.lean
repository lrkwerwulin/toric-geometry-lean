module

public import Toric.CLS.Chapter02.PolytopeDefs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # The lattice-counting statement in CLS Theorem 9.4.2 -/

@[expose] public noncomputable section

namespace Toric.FullBook.Ehrhart

open CLS.Chapter02.Polytopes
variable {n : ℕ}

/-- [source] CLS2011 [locator] §9.4, L(P).
[status] definition [scope] the finite lattice-point count under the hypotheses
of the statements below; no count of real points is substituted. -/
def latticeCount (P : Set (RealSpace n)) : ℕ := (LatticePoints P).ncard

/-- [source] CLS2011 [locator] §9.4, L*(P).
[status] definition [scope] ambient interior; Theorem 9.4.2 below explicitly
requires full dimension, so ambient and relative interiors agree there. -/
def interiorLatticeCount (P : Set (RealSpace n)) : ℕ :=
  (LatticePoints (interior P)).ncard

/-- [source] CLS2011 [locator] Theorem 9.4.2, first assertion.
[status] definition [scope] evaluation on every nonnegative integer, including zero. -/
def IsEhrhartPolynomial (P : Set (RealSpace n)) (E : Polynomial ℚ) : Prop :=
  ∀ k : ℕ, E.eval (k : ℚ) = (latticeCount (dilate (k : ℝ) P) : ℚ)

/-- [source] CLS2011 [locator] Theorem 9.4.2 (Ehrhart reciprocity).
[status] statement [scope] full-dimensional nonempty lattice polytope; all
positive integer arguments, with the sign determined by actual dimension. -/
def reciprocityStatement (P : Set (RealSpace n)) : Prop :=
  LatticePolytope P → FullDimensional P →
    ∃ E : Polynomial ℚ, IsEhrhartPolynomial P E ∧
      ∀ k : ℕ, 0 < k →
        E.eval (-(k : ℚ)) = (-1 : ℚ) ^ n *
          (interiorLatticeCount (dilate (k : ℝ) P) : ℚ)

/-- [source] CLS2011 [locator] §9.4, uniqueness implicit in Ehr_P.
[status] statement [scope] uniqueness is not obtained by selecting an arbitrary
polynomial before its required interpolation identities are known. -/
def ehrhartUniqueStatement (P : Set (RealSpace n)) : Prop :=
  ∀ E F : Polynomial ℚ, IsEhrhartPolynomial P E →
    IsEhrhartPolynomial P F → E = F

end Toric.FullBook.Ehrhart
