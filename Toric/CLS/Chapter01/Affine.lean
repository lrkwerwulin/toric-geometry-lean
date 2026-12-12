module
public import Toric.Parametrization
public import Toric.LatticeTorusStatements
public import Mathlib.RingTheory.KrullDimension.Basic

/-!
# Concrete affine geometry for the chapter-by-chapter CLS statements

The ground field is the complex numbers, as in the source. An affine variety
may be reducible in CLS; irreducibility is a separate predicate. The toric
definition below is the open dense torus/action definition, not the later
semigroup classification. All regularity predicates have explicit polynomial
or local quotient semantics. No theorem is assumed by declaring this data.

Source: Cox--Little--Schenck, Toric Varieties (2011), §§1.0--1.1.
PDF SHA256 b636f63835f372e9cadbc9f667f47882c43f0c87ed92c12e1f968620b0ad53de.
-/

@[expose] public noncomputable section

namespace Toric.CLS.Chapter01

variable {s t n : ℕ}

/-- [source] CLS2011 [locator] §1.0, pp.3--4.
[relation] concrete definition of the Zariski closure via vanishing polynomials.
[status] definition [scope] complex affine coordinate space, including the empty set. -/
def ZariskiClosure (V : Set (Fin s → ℂ)) : Set (Fin s → ℂ) :=
  MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ V)

/-- [source] CLS2011 [locator] §1.0, p.3, algebraic sets.
[relation] equivalent ideal/zero-locus formulation.
[status] definition [scope] not required to be irreducible. -/
def IsAlgebraicSet (V : Set (Fin s → ℂ)) : Prop := ZariskiClosure V = V

/-- [source] CLS2011 [locator] §1.0, pp.3--4, terminology before Lemma1.0.1.
[relation] source terminology: affine varieties are allowed to be reducible.
[status] definition [scope] closed subsets of a finite-dimensional complex affine space. -/
def IsAffineVariety (V : Set (Fin s → ℂ)) : Prop := IsAlgebraicSet V

/-- [source] CLS2011 [locator] §1.0, pp.3--4, irreducibility/prime ideal criterion.
[relation] ideal-theoretic realization of irreducibility; the equivalence with
the closed-set definition is a separate statement in Background.
[status] definition [scope] excludes the empty variety by the properness of a prime ideal. -/
def IsIrreducibleAffineVariety (V : Set (Fin s → ℂ)) : Prop :=
  IsAlgebraicSet V ∧ (MvPolynomial.vanishingIdeal ℂ V).IsPrime

/-- [source] CLS2011 [locator] §1.0, p.4, induced Zariski topology.
[relation] relative-open definition using a closed complement.
[status] definition [scope] includes the subset condition explicitly. -/
def ZariskiOpenIn (V U : Set (Fin s → ℂ)) : Prop :=
  ∃ I : Ideal (MvPolynomial (Fin s) ℂ),
    U = V \ MvPolynomial.zeroLocus ℂ I

/-- [source] CLS2011 [locator] §1.0, pp.3--4; Definition1.1.3, p.12.
[relation] explicit bridge justifying the dense-open form of the toric definition.
[status] statement; unproved [scope] a nonempty relatively open subset of an
irreducible closed affine variety is dense in that variety. -/
def nonemptyOpenDenseStatement (V U : Set (Fin s → ℂ)) : Prop :=
  IsIrreducibleAffineVariety V → ZariskiOpenIn V U → U.Nonempty →
    ZariskiClosure U = V

/-- [source] CLS2011 [locator] §1.0, pp.4--6, morphisms and local regular functions.
[relation] local quotient definition on principal neighbourhoods.
[status] definition [scope] U can be an open subvariety; q is required nonzero
throughout the chosen neighbourhood, and the equality means f=p/q. -/
def RegularScalarOn (U : Set (Fin s → ℂ)) (f : U → ℂ) : Prop :=
  ∀ x : U, ∃ p q g : MvPolynomial (Fin s) ℂ,
    MvPolynomial.aeval (x : Fin s → ℂ) g ≠ 0 ∧
    ∀ y : U, MvPolynomial.aeval (y : Fin s → ℂ) g ≠ 0 →
      MvPolynomial.aeval (y : Fin s → ℂ) q ≠ 0 ∧
      f y * MvPolynomial.aeval (y : Fin s → ℂ) q =
        MvPolynomial.aeval (y : Fin s → ℂ) p

/-- [source] CLS2011 [locator] §1.0, pp.4--5, polynomial maps.
[relation] exact coordinate definition.
[status] definition [scope] the function already takes its values in W. -/
def PolynomialMapOn (V : Set (Fin s → ℂ)) (W : Set (Fin t → ℂ))
    (f : V → W) : Prop :=
  ∀ j : Fin t, ∃ p : MvPolynomial (Fin s) ℂ,
    ∀ x : V, MvPolynomial.aeval (x : Fin s → ℂ) p = (f x : Fin t → ℂ) j

/-- [source] CLS2011 [locator] §1.0, p.5, affine isomorphisms.
[relation] explicit mutually inverse polynomial maps.
[status] structure definition [scope] polynomiality is required in both directions. -/
structure AffineIso (V : Set (Fin s → ℂ)) (W : Set (Fin t → ℂ)) where
  toEquiv : V ≃ W
  forward_polynomial : PolynomialMapOn V W toEquiv
  inverse_polynomial : PolynomialMapOn W V toEquiv.symm

/-- [source] CLS2011 [locator] §1.1, pp.10--11, Laurent coordinates of a torus.
[relation] actual closed affine embedding using each coordinate and its inverse.
[status] definition [scope] units ensure inverse coordinates are everywhere defined. -/
def torusAffineCoordinates (z : Torus ℂ n) : (Fin n ⊕ Fin n) → ℂ :=
  Sum.elim (fun j => (z j : ℂ)) (fun j => ((z j)⁻¹ : ℂˣ))

/-- [source] CLS2011 [locator] Definition1.1.3, p.12, algebraic action.
[relation] actual affine coordinates of T times V.
[status] definition [scope] the second factor is the original ambient affine space. -/
def torusProductCoordinates (z : Torus ℂ n) (x : Fin s → ℂ) :
    ((Fin n ⊕ Fin n) ⊕ Fin s) → ℂ :=
  Sum.elim (torusAffineCoordinates z) x

/-- [source] CLS2011 [locator] §1.1, p.11, regular maps out of a torus.
[relation] Laurent-coordinate realization of a morphism to affine space.
[status] definition [scope] the coordinate functions are specified, not abstract regularity tags. -/
def LaurentCoordinateMap (f : Torus ℂ n → (Fin s → ℂ)) : Prop :=
  ∀ j : Fin s, ∃ p : AddMonoidAlgebra ℂ (Lattice n),
    ∀ z : Torus ℂ n, evaluateLaurent z p = f z j

/-- [source] CLS2011 [locator] Definition1.1.3, p.12.
[relation] faithful coordinate realization of the geometric definition, with a
chosen isomorphism of the distinguished torus with (C*)^n.
[status] structure definition; none of its existence assertions is assumed.
[scope] irreducible affine V, an open dense torus with a regular inverse, and
a polynomial action extending translation. This does not define toric by
being a semigroup spectrum; that equivalence is Theorem1.1.17. -/
structure AffineToricStructure (V : Set (Fin s → ℂ)) (n : ℕ) where
  variety : IsIrreducibleAffineVariety V
  embedding : Torus ℂ n → (Fin s → ℂ)
  embedding_mem : ∀ z, embedding z ∈ V
  embedding_injective : Function.Injective embedding
  embedding_regular : LaurentCoordinateMap embedding
  torus_open : ZariskiOpenIn V (Set.range embedding)
  torus_dense : ZariskiClosure (Set.range embedding) = V
  inverse : Set.range embedding → Torus ℂ n
  inverse_left : ∀ z, inverse ⟨embedding z, ⟨z, rfl⟩⟩ = z
  inverse_right : ∀ x, embedding (inverse x) = x.val
  inverse_regular : ∀ j : Fin n,
    RegularScalarOn (Set.range embedding) (fun x => (inverse x j : ℂ))
  inverse_inverse_regular : ∀ j : Fin n,
    RegularScalarOn (Set.range embedding) (fun x => ((inverse x j)⁻¹ : ℂˣ))
  act : Torus ℂ n → V → V
  one_act : ∀ x, act 1 x = x
  mul_act : ∀ z w x, act (z * w) x = act z (act w x)
  extends_translation : ∀ z w,
    (act z ⟨embedding w, embedding_mem w⟩).val = embedding (z * w)
  act_regular : ∀ j : Fin s,
    ∃ p : MvPolynomial ((Fin n ⊕ Fin n) ⊕ Fin s) ℂ,
      ∀ z x, MvPolynomial.aeval (torusProductCoordinates z x.val) p = (act z x).val j

/-- [source] CLS2011 [locator] Definition1.1.3, p.12.
[relation] forget the chosen torus coordinates.
[status] definition [scope] existence of the concrete geometric structure above. -/
def IsAffineToricVariety (V : Set (Fin s → ℂ)) : Prop :=
  ∃ n : ℕ, Nonempty (AffineToricStructure V n)

/-- [source] CLS2011 [locator] Proposition1.1.14(b), p.17, and Theorem1.1.17, pp.18--19.
[relation] passage between a coordinate algebra and a concrete affine realization.
[status] definition [scope] R is not declared toric merely because it is called
a semigroup algebra; a geometric realization and an actual algebra isomorphism are required. -/
def HasAffineToricRealization (R : Type*) [CommRing R] [Algebra ℂ R] (n : ℕ) : Prop :=
  ∃ s : ℕ, ∃ V : Set (Fin s → ℂ),
    Nonempty (AffineToricStructure V n) ∧ Nonempty (R ≃ₐ[ℂ] CoordinateRing V)

/-- [source] CLS2011 [locator] §1.0, p.5; Definition1.1.3, p.12.
[relation] well-definedness obligation for the chosen global coordinate description.
[status] statement; target proposition, unproved.
[scope] regularity on a closed affine variety is equivalent to polynomial coordinates. -/
def regularMapPolynomialStatement (V : Set (Fin s → ℂ))
    (W : Set (Fin t → ℂ)) (f : V → W) : Prop :=
  IsAlgebraicSet V → IsAlgebraicSet W →
    (PolynomialMapOn V W f ↔
      ∀ j : Fin t, RegularScalarOn V (fun x => (f x : Fin t → ℂ) j))

/-- [source] CLS2011 [locator] §1.0, p.5, isomorphism and coordinate rings.
[relation] explicit bridge used by later algebraic classifications.
[status] statement; target proposition, unproved.
[scope] either direction requires closed affine sets; no bijective-map shortcut. -/
def affineIsoCoordinateRingStatement (V : Set (Fin s → ℂ))
    (W : Set (Fin t → ℂ)) : Prop :=
  IsAlgebraicSet V → IsAlgebraicSet W →
    (Nonempty (AffineIso V W) ↔ Nonempty (CoordinateRing V ≃ₐ[ℂ] CoordinateRing W))

/-- [source] CLS2011 [locator] Definition1.1.3 and Theorem1.1.17, pp.12,18--19.
[relation] invariance obligation under a specified affine isomorphism.
[status] statement; target proposition, unproved.
[scope] transports the torus, its inverse and action; it does not redefine them. -/
def toricStructureTransportStatement (V : Set (Fin s → ℂ))
    (W : Set (Fin t → ℂ)) (n : ℕ) : Prop :=
  Nonempty (AffineIso V W) →
    (Nonempty (AffineToricStructure V n) ↔ Nonempty (AffineToricStructure W n))

end Toric.CLS.Chapter01
