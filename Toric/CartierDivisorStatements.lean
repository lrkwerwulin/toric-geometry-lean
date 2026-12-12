module
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Cartier divisors on an actual integral scheme: local rational germs

For an integral Mathlib scheme X, K is its existing function field and H_x is
the image of the units of its actual stalk O_(X,x) in K^*. We form K^*/H_x,
and then the group of families of such quotient germs that are locally
represented by one nonzero rational function. This is a concrete stalkwise
model of Cartier divisors, rather than a coefficient-vector replacement.

Sources: Stacks tags 02AR(6)-(8) (Cartier divisors as quotient-sheaf sections)
and 01X5 (meromorphic functions on an integral scheme). The equivalence of the
stalkwise model with a separately constructed quotient sheaf is not asserted
as a proved theorem. The objects, subgroup laws and principal map below are
constructed without axioms or placeholder proofs.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Toric.CartierDivisorStatements

universe u
variable (X : Scheme.{u}) [IsIntegral X]

/-- The actual units map from the local ring into the function field.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] auxiliary
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual constructed object, map, predicate or structure.
[scope] Uses Mathlib stalkFunctionFieldAlgebra; the domain is the existing local ring, not an arbitrary group.
-/
def stalkUnitMap (x : X) : (X.presheaf.stalk x)ˣ →* X.functionFieldˣ :=
  Units.map (algebraMap (X.presheaf.stalk x) X.functionField).toMonoidHom

/-- The subgroup of rational functions that are units in the specified local ring.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] auxiliary
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual constructed object, map, predicate or structure.
[scope] The subgroup is an actual image of local-ring units.
-/
def stalkUnitSubgroup (x : X) : Subgroup X.functionFieldˣ :=
  (stalkUnitMap X x).range

/-- The embedded local ring as a subring of the common function field.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] auxiliary
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual constructed object, map, predicate or structure.
[scope] Membership means an actual preimage in the local ring, not a valuation inequality.
-/
def regularGermRange (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

/-- The quotient group of nonzero rational functions modulo units at a point.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] specialization
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual constructed object, map, predicate or structure.
[scope] The use of the common function field requires the explicit integral-scheme assumption.
-/
abbrev CartierGerm (x : X) := X.functionFieldˣ ⧸ stalkUnitSubgroup X x

/-- The quotient morphism sending a rational equation to its Cartier germ.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] auxiliary
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual constructed object, map, predicate or structure.
[scope] This is an actual quotient-group map.
-/
def quotientGerm (x : X) : X.functionFieldˣ →* CartierGerm X x :=
  QuotientGroup.mk' (stalkUnitSubgroup X x)

/-- Local representability of a family of quotient germs by one rational equation.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual constructed object, map, predicate or structure.
[scope] The same nonzero rational function must represent all germs on a neighborhood; arbitrary unrelated pointwise assignments are excluded.
-/
def IsLocallyRational (d : ∀ x : X, CartierGerm X x) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ f : X.functionFieldˣ,
    ∀ y : X, y ∈ U → quotientGerm X y f = d y

/-- The actual subgroup of locally represented Cartier-germ sections.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual constructed object, map, predicate or structure.
[scope] Closure under multiplication and inverse is proved using intersection of representing neighborhoods.
-/
def locallyRationalSubgroup : Subgroup (∀ x : X, CartierGerm X x) where
  carrier := {d | IsLocallyRational X d}
  one_mem' := by
    intro x
    refine ⟨⊤, trivial, 1, ?_⟩
    intro y hy
    exact (quotientGerm X y).map_one
  mul_mem' := by
    intro d e hd he x
    obtain ⟨U, hxU, f, hf⟩ := hd x
    obtain ⟨V, hxV, g, hg⟩ := he x
    refine ⟨U ⊓ V, ⟨hxU, hxV⟩, f * g, ?_⟩
    intro y hy
    change quotientGerm X y (f * g) = d y * e y
    rw [map_mul, hf y hy.1, hg y hy.2]
  inv_mem' := by
    intro d hd x
    obtain ⟨U, hxU, f, hf⟩ := hd x
    refine ⟨U, hxU, f⁻¹, ?_⟩
    intro y hy
    change quotientGerm X y (f⁻¹) = (d y)⁻¹
    rw [map_inv, hf y hy]

/-- The constructed Cartier-divisor group, written additively.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual constructed object, map, predicate or structure.
[scope] A concrete stalkwise local-representability model; a literal quotient sheaf and comparison equivalence are not silently assumed.
-/
abbrev CartierDivisor := Additive (locallyRationalSubgroup X)

/-- The actual germ of a Cartier divisor in the chosen quotient model.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] auxiliary
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual constructed object, map, predicate or structure.
[scope] Retains the location x and the local-unit quotient.
-/
def cartierGerm (D : CartierDivisor X) (x : X) : CartierGerm X x :=
  (Additive.toMul D).val x

/-- A single rational function represents a Cartier divisor on the stated open set.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] auxiliary
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual constructed object, map, predicate or structure.
[scope] This is equality of all quotient germs on U, including the vacuous empty-open case.
-/
def RepresentsOn (D : CartierDivisor X) (U : X.Opens) (f : X.functionFieldˣ) : Prop :=
  ∀ x : X, x ∈ U → quotientGerm X x f = cartierGerm X D x

/-- A neighborhood and rational equation witnessing local representability at a point.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] auxiliary
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual constructed object, map, predicate or structure.
[scope] This structure stores witness data for the defining local condition, not effectivity or local-freeness conclusions.
-/
structure LocalEquationAt (D : CartierDivisor X) (x : X) where
  neighborhood : X.Opens
  mem : x ∈ neighborhood
  equation : X.functionFieldˣ
  represents : RepresentsOn X D neighborhood equation

/-- An actual local equation chosen from the Cartier-divisor local condition.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] auxiliary
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual constructed object, map, predicate or structure.
[scope] Choice is used only to extract an existing local witness; subsequent independence statements remain explicit.
-/
def localEquationAt (D : CartierDivisor X) (x : X) : LocalEquationAt X D x := by
  let h := (Additive.toMul D).property x
  let U := Classical.choose h
  have hxU : x ∈ U := (Classical.choose_spec h).1
  let hf := (Classical.choose_spec h).2
  exact ⟨U, hxU, Classical.choose hf, Classical.choose_spec hf⟩

/-- The constructed principal-Cartier map before conversion to additive notation.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] auxiliary
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual constructed object, map, predicate or structure.
[scope] All quotient germs are represented by the same global nonzero rational function.
-/
def principalCartierMulHom : X.functionFieldˣ →* locallyRationalSubgroup X where
  toFun f := ⟨fun x => quotientGerm X x f, by
    intro x
    exact ⟨⊤, trivial, f, fun _ _ => rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    funext x
    exact (quotientGerm X x).map_one
  map_mul' f g := by
    apply Subtype.ext
    funext x
    exact (quotientGerm X x).map_mul f g

/-- The actual additive homomorphism assigning the principal Cartier divisor.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] auxiliary
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual constructed object, map, predicate or structure.
[scope] Its domain is the multiplicative group of nonzero rational functions expressed additively.
-/
def principalCartierHom : Additive X.functionFieldˣ →+ CartierDivisor X :=
  (principalCartierMulHom X).toAdditive

/-- The principal Cartier divisor of a specified nonzero rational function.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] auxiliary
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual constructed object, map, predicate or structure.
[scope] The input is a unit of the function field, so the zero rational function is excluded.
-/
def principalCartier (f : X.functionFieldˣ) : CartierDivisor X :=
  principalCartierHom X (Additive.ofMul f)

/-- The principal subgroup is normal in the constructed abelian Cartier group.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] proved; supporting well-definedness law.
[scope] This supporting proof supplies the normality needed by the actual additive quotient construction.
-/
instance principalSubgroupNormal : (principalCartierHom X).range.Normal where
  conj_mem a ha b := by
    simpa only [add_comm b a, add_assoc, add_neg_cancel, add_zero] using ha

/-- Cartier divisors modulo the actual subgroup of principal Cartier divisors.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual constructed object, map, predicate or structure.
[scope] This defines the Cartier divisor class group; no identification with a sheaf Picard group is built into its name.
-/
abbrev CartierClassGroup := CartierDivisor X ⧸ (principalCartierHom X).range

/-- The actual quotient map to Cartier divisor classes.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] auxiliary
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual constructed object, map, predicate or structure.
[scope] The quotient uses the constructed principal homomorphism.
-/
def cartierClassMap : CartierDivisor X →+ CartierClassGroup X :=
  QuotientAddGroup.mk' (principalCartierHom X).range

/-- A rational function belongs to every actual local ring on an open set.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] auxiliary
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual constructed object, map, predicate or structure.
[scope] Defined by ring membership rather than nonnegative vanishing orders; no normality or DVR assumption is hidden.
-/
def RegularOn (U : X.Opens) (f : X.functionField) : Prop :=
  ∀ x : X, x ∈ U → f ∈ regularGermRange X x

/-- A nonzero rational function is a local unit at every point of an open set.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] auxiliary
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual constructed object, map, predicate or structure.
[scope] The empty-open condition is vacuous; comparisons with global units explicitly require a nonempty open set.
-/
def UnitOn (U : X.Opens) (f : X.functionFieldˣ) : Prop :=
  ∀ x : X, x ∈ U → f ∈ stalkUnitSubgroup X x

/-- Effectivity expressed by regularity of the specified local equations.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual constructed object, map, predicate or structure.
[scope] Independence of the chosen equations is stated below; integral local rings make nonzero equations nonzerodivisors.
-/
def IsEffectiveCartier (D : CartierDivisor X) : Prop :=
  ∀ x : X, ((localEquationAt X D x).equation : X.functionField) ∈ regularGermRange X x

/-- Two local equations give the same Cartier germ exactly when their ratio is a local unit.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] statement; target proposition defined, no proof supplied.
[scope] An actual quotient-group equality with the local-ring unit image.
-/
def quotientGermEqIffLocalUnitStatement (x : X) (f g : X.functionFieldˣ) : Prop :=
  quotientGerm X x f = quotientGerm X x g ↔ f / g ∈ stalkUnitSubgroup X x

/-- A rational function is a local unit exactly when it and its inverse belong to the local ring.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] statement; target proposition defined, no proof supplied.
[scope] Uses the actual integral stalk embedding; it does not use a divisorial-valuation criterion.
-/
def localUnitRegularityStatement (x : X) (f : X.functionFieldˣ) : Prop :=
  f ∈ stalkUnitSubgroup X x ↔
    (f : X.functionField) ∈ regularGermRange X x ∧
    ((f⁻¹ : X.functionFieldˣ) : X.functionField) ∈ regularGermRange X x

/-- Any two equations for the same Cartier divisor differ by a unit on their common open set.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] statement; target proposition defined, no proof supplied.
[scope] States compatibility in the actual local units, before any global section comparison.
-/
def representativesUnitRatioStatement (D : CartierDivisor X) (U : X.Opens)
    (f g : X.functionFieldˣ) : Prop :=
  RepresentsOn X D U f → RepresentsOn X D U g → UnitOn X U (f / g)

/-- A locally regular rational function on a nonempty open set is an actual regular section there.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] statement; target proposition defined, no proof supplied.
[scope] Nonempty is explicit because the function-field map from sections on the empty open set is unavailable.
-/
def regularOnSectionComparisonStatement (U : X.Opens) [Nonempty U]
    (f : X.functionField) : Prop :=
  RegularOn X U f ↔ ∃ s : Γ(X, U), X.germToFunctionField U s = f

/-- Being a local unit everywhere agrees with an actual unit of the section ring.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] statement; target proposition defined, no proof supplied.
[scope] This comparison also retains the nonempty-open hypothesis.
-/
def unitOnSectionComparisonStatement (U : X.Opens) [Nonempty U]
    (f : X.functionFieldˣ) : Prop :=
  UnitOn X U f ↔ ∃ s : Γ(X, U)ˣ,
    Units.map (X.germToFunctionField U).hom.toMonoidHom s = f

/-- The actual map from global regular units to nonzero rational functions.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] auxiliary
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual constructed object, map, predicate or structure.
[scope] The nonempty-top witness is derived from integrality, and no empty-open function-field map is used.
-/
def globalUnitMap : Γ(X, ⊤)ˣ →* X.functionFieldˣ :=
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice (inferInstance : Nonempty X), trivial⟩⟩
  Units.map (X.germToFunctionField ⊤).hom.toMonoidHom

/-- A principal Cartier divisor vanishes exactly for a global regular unit.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] statement; target proposition defined, no proof supplied.
[scope] An integral scheme is nonempty, so the map from global sections is defined.
-/
def principalCartierKernelStatement (f : X.functionFieldˣ) : Prop :=
  principalCartier X f = 0 ↔ ∃ s : Γ(X, ⊤)ˣ,
    globalUnitMap X s = f

/-- Two Cartier divisors have the same class exactly when their difference is principal.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] statement; target proposition defined, no proof supplied.
[scope] The criterion concerns the defined quotient group, with a genuine nonzero rational function witness.
-/
def cartierClassEqualityStatement (D E : CartierDivisor X) : Prop :=
  cartierClassMap X D = cartierClassMap X E ↔
    ∃ f : X.functionFieldˣ, D - E = principalCartier X f

/-- Effectivity is independent of the chosen local equations.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] statement; target proposition defined, no proof supplied.
[scope] The universal formulation uses every local representative; this is not assumed by the chosen-equation definition.
-/
def effectiveRepresentativeIndependenceStatement (D : CartierDivisor X) : Prop :=
  IsEffectiveCartier X D ↔
    ∀ (U : X.Opens) (f : X.functionFieldˣ), RepresentsOn X D U f →
      RegularOn X U (f : X.functionField)

/-- A principal Cartier divisor is effective exactly when its rational equation is globally regular.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] statement; target proposition defined, no proof supplied.
[scope] The right side is actual local-ring membership on all points, not just codimension-one valuation inequalities.
-/
def principalEffectivityStatement (f : X.functionFieldˣ) : Prop :=
  IsEffectiveCartier X (principalCartier X f) ↔ RegularOn X ⊤ (f : X.functionField)

end Toric.CartierDivisorStatements
