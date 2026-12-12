module

public import Toric.Semigroup
public import Toric.Cone
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.RingTheory.Localization.Basic

/-!
# Formal character sums and their rational values

CLS §13.2 writes Z[[M]] for arbitrary coefficient families on a lattice.
This is a module over the finite Laurent polynomials Z[M], not a ring of
arbitrarily convolved families. We construct the Laurent action by the
universal property of the actual group algebra. Summability is exactly
the source's finite denominator-clearing condition.
-/

@[expose] public noncomputable section
namespace Toric.FullBook.FormalCharacters

open scoped BigOperators Classical
variable {n : ℕ}

/-- [source] CLS2011 [locator] §13.2, Z[M].
[status] definition [scope] actual finite Laurent sums on the coordinate lattice. -/
abbrev LaurentRing (n : ℕ) := AddMonoidAlgebra ℤ (Lattice n)

/-- [source] CLS2011 [locator] §13.2, Z[[M]].
[status] definition [scope] all coefficient functions, with no unsupported
multiplication of two arbitrary infinite families. -/
abbrev FormalSeries (n : ℕ) := Lattice n → ℤ

/-- [source] CLS2011 [locator] §13.2, multiplication by a character.
[status] definition [scope] the coefficient at u after multiplying by χ^m
is the old coefficient at u-m. -/
def shiftOperator (m : Lattice n) : Module.End ℤ (FormalSeries n) where
  toFun f u := f (u - m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- [source] CLS2011 [locator] §13.2, Z[M]-module structure.
[status] definition [scope] the actual representation by translation operators. -/
def shiftRepresentation : Multiplicative (Lattice n) →* Module.End ℤ (FormalSeries n) where
  toFun m := shiftOperator m.toAdd
  map_one' := by
    ext f u
    simp [shiftOperator]
  map_mul' a b := by
    ext f u
    change f (u - (a.toAdd + b.toAdd)) = f ((u - a.toAdd) - b.toAdd)
    rw [sub_add_eq_sub_sub]

/-- [source] CLS2011 [locator] §13.2, finite Laurent multiplication.
[status] definition [scope] the universal group-algebra extension of
translation. Its ring-homomorphism laws are supplied by Mathlib's lift. -/
def actionHom : LaurentRing n →ₐ[ℤ] Module.End ℤ (FormalSeries n) :=
  AddMonoidAlgebra.lift ℤ (Module.End ℤ (FormalSeries n)) (Lattice n) shiftRepresentation

instance : Module (LaurentRing n) (FormalSeries n) :=
  Module.compHom (FormalSeries n) (actionHom (n := n)).toRingHom

/-- [source] CLS2011 [locator] §13.2, coefficient rule for χ^m f.
[status] proved [scope] verifies the sign and the actual group-algebra action. -/
theorem chi_smul_apply (m u : Lattice n) (f : FormalSeries n) :
    ((Toric.chi m : LaurentRing n) • f) u = f (u - m) := by
  change (actionHom (n := n) (Toric.chi m)) f u = _
  simp [actionHom, Toric.chi, AddMonoidAlgebra.lift_single,
    shiftRepresentation, shiftOperator]

/-- [source] CLS2011 [locator] §13.2, finite sums inside formal sums.
[status] definition [scope] the actual coefficient function of the group-algebra element. -/
def polynomialSeries (g : LaurentRing n) : FormalSeries n := fun u => g.coeff u

/-- [source] CLS2011 [locator] §13.2, inclusion Z[M] into Z[[M]].
[status] proved [scope] different finite Laurent sums have different coefficient families. -/
theorem polynomialSeries_injective : Function.Injective (polynomialSeries (n := n)) := by
  intro g h eq
  ext m
  exact congrFun eq m

/-- [source] CLS2011 [locator] Definition 13.2.2.
[status] definition [scope] the actual product ∏(1-χ^m), in the finite Laurent ring. -/
def denominator (I : Finset (Lattice n)) : LaurentRing n :=
  ∏ m ∈ I, (1 - Toric.chi m)

/-- [source] CLS2011 [locator] Definition 13.2.2.
[status] definition [scope] literal finite-set denominator certificate;
zero directions are excluded, and the numerator is a finite Laurent polynomial. -/
structure SummationWitness (f : FormalSeries n) where
  directions : Finset (Lattice n)
  nonzero : ∀ m ∈ directions, m ≠ 0
  numerator : LaurentRing n
  clears : denominator directions • f = polynomialSeries numerator

/-- [source] CLS2011 [locator] Definition 13.2.2.
[status] definition [scope] the existence of the source's denominator and numerator. -/
def IsSummable (f : FormalSeries n) : Prop := Nonempty (SummationWitness f)

/-- [source] CLS2011 [locator] §13.2, Q[M].
[status] definition [scope] finite Laurent sums with rational coefficients. -/
abbrev RationalLaurentRing (n : ℕ) := AddMonoidAlgebra ℚ (Lattice n)

/-- [source] CLS2011 [locator] §13.2, passage from Z[M] to Q[M].
[status] definition [scope] the canonical coefficient-extension homomorphism. -/
def rationalization : LaurentRing n →ₐ[ℤ] RationalLaurentRing n :=
  AddMonoidAlgebra.lift ℤ (RationalLaurentRing n) (Lattice n)
    (AddMonoidAlgebra.of ℚ (Lattice n))

/-- [source] CLS2011 [locator] §13.2, the multiplicative set S.
[status] definition [scope] products of 1-χ^m for nonzero lattice m. -/
def denominatorMonoid (n : ℕ) : Submonoid (RationalLaurentRing n) :=
  Submonoid.closure {g | ∃ m : Lattice n, m ≠ 0 ∧ g = 1 - Toric.chi m}

/-- [source] CLS2011 [locator] §13.2, Q[M]_S.
[status] definition [scope] the specific localization used by the book,
not an arbitrarily larger field of rational functions. -/
abbrev RationalFunctions (n : ℕ) := Localization (denominatorMonoid n)

/-- A literal denominator from a summability witness lies in S. -/
def denominatorElement (I : Finset (Lattice n)) (h : ∀ m ∈ I, m ≠ 0) :
    denominatorMonoid n :=
  ⟨∏ m ∈ I, (1 - Toric.chi m : RationalLaurentRing n), by
    apply Submonoid.prod_mem
    intro m hm
    exact Submonoid.subset_closure ⟨m, h m hm, rfl⟩⟩

/-- [source] CLS2011 [locator] §13.2, the rational value of a cleared sum.
[status] definition [scope] numerator divided by the actual denominator
in Q[M]_S; nonvanishing is separately stated below. -/
def witnessValue {f : FormalSeries n} (w : SummationWitness f) : RationalFunctions n :=
  Localization.mk (rationalization w.numerator) (denominatorElement w.directions w.nonzero)

/-- [source] CLS2011 [locator] §13.2, summation operator S.
[status] definition [scope] chooses an existing clearing witness. The
assertion that every witness gives the same value is an explicit target. -/
def sumValue (f : FormalSeries n) (h : IsSummable f) : RationalFunctions n :=
  witnessValue (Classical.choice h)

/-- [source] CLS2011 [locator] Definition 13.2.2, nonzero denominator.
[status] statement [scope] all directions in the finite set are nonzero. -/
def denominatorNonzeroStatement (I : Finset (Lattice n)) : Prop :=
  (∀ m ∈ I, m ≠ 0) → denominator I ≠ 0

/-- [source] CLS2011 [locator] §13.2, well-definedness of S.
[status] statement [scope] equality for every two actual clearing witnesses. -/
def witnessIndependenceStatement (f : FormalSeries n) : Prop :=
  ∀ w w' : SummationWitness f, witnessValue w = witnessValue w'

/-- [source] CLS2011 [locator] Exercise 13.2.1.
[status] statement [scope] the actual summable families form a Z[M]-submodule
of the constructed formal-series module. No such submodule is assumed as input. -/
def summableSubmoduleStatement : Prop :=
  ∃ S : Submodule (LaurentRing n) (FormalSeries n),
    ∀ f : FormalSeries n, f ∈ S ↔ IsSummable f

/-- [source] CLS2011 [locator] §13.2, character generating functions.
[status] definition [scope] coefficient one on the chosen lattice set, zero elsewhere. -/
def indicatorSeries (S : Set (Lattice n)) : FormalSeries n :=
  fun m => if m ∈ S then 1 else 0

/-- [source] CLS2011 [locator] Lemmas 13.2.4 and 13.2.5, affine cone sums.
[status] definition [scope] literal lattice points of the translated real cone. -/
def coneSeries (C : Cone n) (m₀ : Lattice n) : FormalSeries n :=
  indicatorSeries {m | realize (m - m₀) ∈ C}

/-- [source] CLS2011 [locator] Lemma 13.2.4(a), algebraic cone clause.
[status] statement [scope] a nonzero lattice line in a cone makes the
corresponding character difference annihilate its translated series.
Identification with a sheaf's equivariant Euler characteristic is separate. -/
def lineAnnihilationStatement (C : Cone n) (m₀ u : Lattice n) : Prop :=
  u ≠ 0 → realize u ∈ C → -realize u ∈ C →
    (1 - Toric.chi u : LaurentRing n) • coneSeries C m₀ = 0

/-- [source] CLS2011 [locator] Lemma 13.2.4(b), geometric-series identity.
[status] statement [scope] an actual integral basis generates the smooth
cone, and the translated sum clears to χ^m₀. This is the algebraic clause. -/
def basisConeIdentityStatement (b : Module.Basis (Fin n) ℤ (Lattice n))
    (m₀ : Lattice n) : Prop :=
  (∏ i, (1 - Toric.chi (b i) : LaurentRing n)) • coneSeries (coneOf b) m₀ =
    polynomialSeries (Toric.chi m₀)

/-- [source] CLS2011 [locator] Lemma 13.2.4, cone generating functions.
[status] statement [scope] rational polyhedral cone sums have clearing
witnesses; no geometric Euler-characteristic identification is asserted here. -/
def rationalConeSummableStatement (C : Cone n) (m₀ : Lattice n) : Prop :=
  RationalPolyhedral C → IsSummable (coneSeries C m₀)

end Toric.FullBook.FormalCharacters
