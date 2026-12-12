module
public import Toric.Localization
public import Toric.Action
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Lattice morphisms, torus points and regular torus maps

This is a statement-first continuation of the actual `Toric` objects.
Every `...Statement` is a proposition definition, not its proof. The point-map
classification explicitly includes Laurent-coordinate regularity; arbitrary
abstract group homomorphisms of complex points are not classified.

References used in per-declaration provenance:
* CLS: Cox--Little--Schenck, *Toric Varieties*, GSM 124, AMS, 2011,
  Section 1.1, character/one-parameter formulas (1.1.1)--(1.1.3).
* Mathlib: commit 401d9e68527fed51af2f621b4464319fb87137be.
  `RingTheory/Bialgebra/MonoidAlgebra.lean` supplies the already proved
  `AddMonoidAlgebra.mapDomainBialgHomEquiv`; we reuse that equivalence.

The detailed source ledger records statement-specific derivations, hypotheses
and the distinction between primary statements and implementation bridges.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace Toric.LatticeTorusStatements

variable {k : Type*} [CommRing k] {n m r : ℕ}

/-- The actual coordinate lattice vector, used to fix all transpose conventions.

[source] CLS2011
[locator] CLS Section 1.1, (1.1.3), coordinate dot pairing. Implementation uses the existing `Pi.single` function. CLS printed p. 12.
[relation] coordinate specialization of the displayed pairing.
[source] Mathlib401d
[locator] CLS Section 1.1, (1.1.3), coordinate dot pairing. Implementation uses the existing `Pi.single` function. CLS printed p. 12.
[relation] coordinate specialization of the displayed pairing.
[status] definition; actual constructed object, map, predicate or structure.
[scope] The actual coordinate lattice vector, used to fix all transpose conventions. coordinate specialization of the displayed pairing. definition; actual coordinate vector.
-/
def coordinateVector (j : Fin n) : Lattice n := Pi.single j 1

/-- The transpose on cocharacter coordinates of a map on character lattices.

[source] CLS2011
[locator] Section 1.1, (1.1.3) and the dual-lattice discussion following it. CLS printed p. 12.
[relation] explicit coordinate implementation; additivity is proved here.
[status] definition; actual constructed object, map, predicate or structure.
[scope] The transpose on cocharacter coordinates of a map on character lattices. explicit coordinate implementation; additivity is proved here. definition; actual additive map.
-/
def latticeTranspose (f : Lattice m →+ Lattice n) : Lattice n →+ Lattice m where
  toFun v j := pairing (f (coordinateVector j)) v
  map_zero' := by ext j; simp [pairing]
  map_add' v w := by ext j; simp [pairing, mul_add, Finset.sum_add_distrib]

/-- The actual torus homomorphism, contravariant in the character lattice.

[source] CLS2011
[locator] Section 1.1, character formula (1.1.1) and dual-lattice discussion. CLS printed p. 11.
[relation] coordinate implementation over an arbitrary commutative base ring.
[status] definition; actual constructed object, map, predicate or structure.
[scope] The actual torus homomorphism, contravariant in the character lattice. coordinate implementation over an arbitrary commutative base ring. definition; actual multiplicative map, including its group laws.
-/
def torusMap (f : Lattice m →+ Lattice n) : Torus k n →* Torus k m where
  toFun t j := character (f (coordinateVector j)) t
  map_one' := by funext j; exact (character (f (coordinateVector j))).map_one
  map_mul' t u := by funext j; exact (character (f (coordinateVector j))).map_mul t u

/-- A torus point recovered from a Laurent-algebra evaluation map.

[source] Mathlib401d
[locator] `AddMonoidAlgebra.lift`; file `Toric/Localization.lean`, declaration `Toric.isUnit_chi`; `Mathlib/Algebra/Group/Units/Defs.lean`, `IsUnit.unit`.
[relation] universal-property construction on the coordinate characters.
[source] ToricBaseline20261106
[locator] `AddMonoidAlgebra.lift`; file `Toric/Localization.lean`, declaration `Toric.isUnit_chi`; `Mathlib/Algebra/Group/Units/Defs.lean`, `IsUnit.unit`.
[relation] universal-property construction on the coordinate characters.
[status] definition; actual constructed object, map, predicate or structure.
[scope] A torus point recovered from a Laurent-algebra evaluation map. universal-property construction on the coordinate characters. definition; point constructed from actual invertible character images.
-/
def torusPointOfAlgHom (φ : AddMonoidAlgebra k (Lattice n) →ₐ[k] k) : Torus k n :=
  fun j => ((isUnit_chi (k := k) (coordinateVector j)).map φ).unit

/-- Algebraic regularity in concrete torus coordinates, imposed in addition
to the multiplicative law already carried by `g`.

[source] CLS2011
[locator] Section 1.1, the Laurent coordinate ring of a torus and (1.1.1). CLS printed p. 11.
[relation] coordinate-ring reformulation over the complex numbers.
[status] definition; actual constructed object, map, predicate or structure.
[scope] Algebraic regularity in concrete torus coordinates, imposed in addition to the multiplicative law already carried by `g`. coordinate-ring reformulation over the complex numbers. definition; explicit coordinate regularity predicate.
-/
def HasLaurentCoordinates (g : Torus ℂ n →* Torus ℂ m) : Prop :=
  ∀ j : Fin m, ∃ p : AddMonoidAlgebra ℂ (Lattice n),
    ∀ t : Torus ℂ n, evaluateLaurent t p = (g t j : ℂ)

/-- The already proved Mathlib equivalence, reused as actual data.

[source] Mathlib401d
[locator] `RingTheory/Bialgebra/MonoidAlgebra.lean`, `AddMonoidAlgebra.mapDomainBialgHomEquiv`.
[relation] exact specialization to the existing coordinate lattices.
[status] definition; actual constructed object, map, predicate or structure.
[scope] The already proved Mathlib equivalence, reused as actual data. exact specialization to the existing coordinate lattices. definition; equivalence reusing existing proved inverse laws.
-/
def latticeBialgebraEquiv [IsDomain k] :
    (Lattice m →+ Lattice n) ≃
      (AddMonoidAlgebra k (Lattice m) →ₐc[k] AddMonoidAlgebra k (Lattice n)) :=
  AddMonoidAlgebra.mapDomainBialgHomEquiv

/-- The defining adjointness equation for the specified transpose.

[source] CLS2011
[locator] Section 1.1, (1.1.3) and the dual-lattice discussion following it. CLS printed p. 12.
[relation] derived coordinate identity, using expansion in the standard basis.
[status] statement; target proposition defined, no proof supplied.
[scope] The defining adjointness equation for the specified transpose. derived coordinate identity, using expansion in the standard basis. statement; unproved target.
-/
def transposePairingStatement (f : Lattice m →+ Lattice n)
    (a : Lattice m) (v : Lattice n) : Prop :=
  pairing (f a) v = pairing a (latticeTranspose f v)

/-- Transposition reverses the actual composition of lattice maps.

[source] CLS2011
[locator] CLS (1.1.3); `AddMonoidHom.comp`. CLS printed p. 12.
[relation] auxiliary consequence of transposePairingStatement and the perfect coordinate pairing; not a separately numbered theorem in CLS.
[source] Mathlib401d
[locator] CLS (1.1.3); `AddMonoidHom.comp`. CLS printed p. 12.
[relation] auxiliary consequence of transposePairingStatement and the perfect coordinate pairing; not a separately numbered theorem in CLS.
[status] statement; target proposition defined, no proof supplied.
[scope] Transposition reverses the actual composition of lattice maps. auxiliary consequence of transposePairingStatement and the perfect coordinate pairing; not a separately numbered theorem in CLS. statement; unproved target.
-/
def transposeCompositionStatement (f : Lattice m →+ Lattice n)
    (g : Lattice r →+ Lattice m) : Prop :=
  latticeTranspose (f.comp g) = (latticeTranspose g).comp (latticeTranspose f)

/-- The transpose of the coordinate identity is the same identity.

[source] CLS2011
[locator] CLS (1.1.3); `AddMonoidHom.id`. CLS printed p. 12.
[relation] auxiliary consequence of coordinate pairing, not a numbered item.
[source] Mathlib401d
[locator] CLS (1.1.3); `AddMonoidHom.id`. CLS printed p. 12.
[relation] auxiliary consequence of coordinate pairing, not a numbered item.
[status] statement; target proposition defined, no proof supplied.
[scope] The transpose of the coordinate identity is the same identity. auxiliary consequence of coordinate pairing, not a numbered item. statement; unproved target.
-/
def transposeIdentityStatement : Prop :=
  latticeTranspose (AddMonoidHom.id (Lattice n)) = AddMonoidHom.id (Lattice n)

/-- Pulling back a character applies the original character-lattice map.

[source] CLS2011
[locator] Section 1.1, character formula (1.1.1). CLS printed p. 11.
[relation] derived naturality identity, generalized to commutative rings.
[status] statement; target proposition defined, no proof supplied.
[scope] Pulling back a character applies the original character-lattice map. derived naturality identity, generalized to commutative rings. statement; unproved target.
-/
def characterPullbackStatement (f : Lattice m →+ Lattice n)
    (a : Lattice m) (t : Torus k n) : Prop :=
  character a (torusMap f t) = character (f a) t

/-- One-parameter subgroups transform by the specified transpose.

[source] CLS2011
[locator] Section 1.1, character/one-parameter pairing (1.1.3). CLS printed p. 12.
[relation] derived coordinate identity, using the actual oneParameter map.
[status] statement; target proposition defined, no proof supplied.
[scope] One-parameter subgroups transform by the specified transpose. derived coordinate identity, using the actual oneParameter map. statement; unproved target.
-/
def oneParameterNaturalityStatement (f : Lattice m →+ Lattice n)
    (v : Lattice n) (z : kˣ) : Prop :=
  torusMap f (oneParameter v z) = oneParameter (latticeTranspose f v) z

/-- Contravariance on actual torus maps, not just on names of objects.

[source] CLS2011
[locator] CLS (1.1.1); `MonoidHom.comp`. CLS printed p. 11.
[relation] auxiliary consequence of characterPullbackStatement.
[source] Mathlib401d
[locator] CLS (1.1.1); `MonoidHom.comp`. CLS printed p. 11.
[relation] auxiliary consequence of characterPullbackStatement.
[status] statement; target proposition defined, no proof supplied.
[scope] Contravariance on actual torus maps, not just on names of objects. auxiliary consequence of characterPullbackStatement. statement; unproved target.
-/
def torusMapCompositionStatement (f : Lattice m →+ Lattice n)
    (g : Lattice r →+ Lattice m) : Prop :=
  torusMap (k := k) (f.comp g) = (torusMap g).comp (torusMap f)

/-- Identity compatibility for the specified contravariant construction.

[source] CLS2011
[locator] CLS (1.1.1); `MonoidHom.id`. CLS printed p. 11.
[relation] auxiliary coordinate identity.
[source] Mathlib401d
[locator] CLS (1.1.1); `MonoidHom.id`. CLS printed p. 11.
[relation] auxiliary coordinate identity.
[status] statement; target proposition defined, no proof supplied.
[scope] Identity compatibility for the specified contravariant construction. auxiliary coordinate identity. statement; unproved target.
-/
def torusMapIdentityStatement : Prop :=
  torusMap (k := k) (AddMonoidHom.id (Lattice n)) = MonoidHom.id (Torus k n)

/-- The point and coordinate-algebra constructions commute on every Laurent
polynomial, rather than only on its individual monomials.

[source] Mathlib401d
[locator] `AddMonoidAlgebra.lift`; file `Toric/Torus.lean`, declaration `Toric.evaluateLaurent`; file `Toric/Semigroup.lean`, declaration `Toric.algebraMapOf`.
[relation] universal-property consequence of characterPullbackStatement.
[source] ToricBaseline20261106
[locator] `AddMonoidAlgebra.lift`; file `Toric/Torus.lean`, declaration `Toric.evaluateLaurent`; file `Toric/Semigroup.lean`, declaration `Toric.algebraMapOf`.
[relation] universal-property consequence of characterPullbackStatement.
[status] statement; target proposition defined, no proof supplied.
[scope] The point and coordinate-algebra constructions commute on every Laurent polynomial, rather than only on its individual monomials. universal-property consequence of characterPullbackStatement. statement; unproved target.
-/
def evaluationNaturalityStatement (f : Lattice m →+ Lattice n)
    (t : Torus k n) : Prop :=
  evaluateLaurent (torusMap f t) = (evaluateLaurent t).comp (algebraMapOf f)

/-- Recovering coordinates after evaluation returns the identical torus point.

[source] Mathlib401d
[locator] `AddMonoidAlgebra.lift`; file `Toric/Torus.lean`, declaration `Toric.evaluateLaurent_chi`; `IsUnit.unit_spec`.
[relation] universal-property inverse identity, including arbitrary base rings.
[source] ToricBaseline20261106
[locator] `AddMonoidAlgebra.lift`; file `Toric/Torus.lean`, declaration `Toric.evaluateLaurent_chi`; `IsUnit.unit_spec`.
[relation] universal-property inverse identity, including arbitrary base rings.
[status] statement; target proposition defined, no proof supplied.
[scope] Recovering coordinates after evaluation returns the identical torus point. universal-property inverse identity, including arbitrary base rings. statement; unproved target.
-/
def pointOfEvaluationStatement (t : Torus k n) : Prop :=
  torusPointOfAlgHom (evaluateLaurent t) = t

/-- Evaluating at the recovered point returns the original algebra map.

[source] Mathlib401d
[locator] `AddMonoidAlgebra.lift`; `AddMonoidAlgebra.algHom_ext`; file `Toric/Torus.lean`, declaration `Toric.evaluateLaurent_chi`.
[relation] universal-property inverse identity using all character generators.
[source] ToricBaseline20261106
[locator] `AddMonoidAlgebra.lift`; `AddMonoidAlgebra.algHom_ext`; file `Toric/Torus.lean`, declaration `Toric.evaluateLaurent_chi`.
[relation] universal-property inverse identity using all character generators.
[status] statement; target proposition defined, no proof supplied.
[scope] Evaluating at the recovered point returns the original algebra map. universal-property inverse identity using all character generators. statement; unproved target.
-/
def evaluationOfPointStatement (φ : AddMonoidAlgebra k (Lattice n) →ₐ[k] k) : Prop :=
  evaluateLaurent (torusPointOfAlgHom φ) = φ

/-- Every regular multiplicative map of complex tori comes from exactly one
map of character lattices. Regularity is the actual Laurent-coordinate test.

[source] CLS2011
[locator] CLS Section 1.1, characters (1.1.1); `AddMonoidAlgebra.mapDomainBialgHomEquiv`. CLS printed p. 11.
[relation] coordinate reformulation; a comparison with the bialgebra model is needed, and arbitrary abstract homomorphisms of complex points are excluded.
[source] Mathlib401d
[locator] CLS Section 1.1, characters (1.1.1); `AddMonoidAlgebra.mapDomainBialgHomEquiv`. CLS printed p. 11.
[relation] coordinate reformulation; a comparison with the bialgebra model is needed, and arbitrary abstract homomorphisms of complex points are excluded.
[status] statement; target proposition defined, no proof supplied.
[scope] Every regular multiplicative map of complex tori comes from exactly one map of character lattices. Regularity is the actual Laurent-coordinate test. coordinate reformulation; a comparison with the bialgebra model is needed, and arbitrary abstract homomorphisms of complex points are excluded. statement; unproved target.
-/
def regularTorusHomClassificationStatement (g : Torus ℂ n →* Torus ℂ m) : Prop :=
  HasLaurentCoordinates g ↔
    ∃! f : Lattice m →+ Lattice n, torusMap f = g

/-- The original coaction and the already installed bialgebra comultiplication
are required to be the same actual algebra homomorphism.

[source] Mathlib401d
[locator] file `Mathlib/RingTheory/Coalgebra/MonoidAlgebra.lean`, declaration `AddMonoidAlgebra.comul_single`; file `Toric/Action.lean`, declaration `Toric.weightCoaction_chi`.
[relation] implementation bridge between two constructed coalgebra maps.
[source] ToricBaseline20261106
[locator] file `Mathlib/RingTheory/Coalgebra/MonoidAlgebra.lean`, declaration `AddMonoidAlgebra.comul_single`; file `Toric/Action.lean`, declaration `Toric.weightCoaction_chi`.
[relation] implementation bridge between two constructed coalgebra maps.
[status] statement; target proposition defined, no proof supplied.
[scope] The original coaction and the already installed bialgebra comultiplication are required to be the same actual algebra homomorphism. implementation bridge between two constructed coalgebra maps. statement; unproved target.
-/
def coactionComultiplicationStatement : Prop :=
  weightCoaction (k := k) (AddMonoidHom.id (Lattice n)) =
    Bialgebra.comulAlgHom k (AddMonoidAlgebra k (Lattice n))

/-- The original augmentation is the actual bialgebra counit.

[source] Mathlib401d
[locator] file `Mathlib/RingTheory/Coalgebra/MonoidAlgebra.lean`, declaration `AddMonoidAlgebra.counit_single`; file `Toric/Action.lean`, declaration `Toric.augmentation_chi`.
[relation] implementation bridge, not a new abstract counit assumption.
[source] ToricBaseline20261106
[locator] file `Mathlib/RingTheory/Coalgebra/MonoidAlgebra.lean`, declaration `AddMonoidAlgebra.counit_single`; file `Toric/Action.lean`, declaration `Toric.augmentation_chi`.
[relation] implementation bridge, not a new abstract counit assumption.
[status] statement; target proposition defined, no proof supplied.
[scope] The original augmentation is the actual bialgebra counit. implementation bridge, not a new abstract counit assumption. statement; unproved target.
-/
def augmentationCounitStatement : Prop :=
  augmentation (k := k) (M := Lattice n) =
    Bialgebra.counitAlgHom k (AddMonoidAlgebra k (Lattice n))

/-- Forgetting the reused bialgebra structure recovers the original mapDomain
algebra map used throughout the Toric scheme constructions.

[source] Mathlib401d
[locator] `AddMonoidAlgebra.mapDomainBialgHomEquiv`; file `Toric/Semigroup.lean`, declaration `Toric.algebraMapOf`.
[relation] implementation bridge retaining the specified underlying map.
[source] ToricBaseline20261106
[locator] `AddMonoidAlgebra.mapDomainBialgHomEquiv`; file `Toric/Semigroup.lean`, declaration `Toric.algebraMapOf`.
[relation] implementation bridge retaining the specified underlying map.
[status] statement; target proposition defined, no proof supplied.
[scope] Forgetting the reused bialgebra structure recovers the original mapDomain algebra map used throughout the Toric scheme constructions. implementation bridge retaining the specified underlying map. statement; unproved target.
-/
def bialgebraUnderlyingMapStatement [IsDomain k]
    (f : Lattice m →+ Lattice n) : Prop :=
  (latticeBialgebraEquiv (k := k) f).toAlgHom = algebraMapOf f

end Toric.LatticeTorusStatements
