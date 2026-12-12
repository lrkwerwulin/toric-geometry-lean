module

public import Toric.FullBook.AbstractVarieties
public import Mathlib.CategoryTheory.Endomorphism

/-!
# CLS 5.0: quotients on the actual classical variety point spaces

The varieties and their regular-function sheaves are those built from finite
complex affine atlases. In particular, an orbit here consists of classical
points, not generic scheme points. An action is by scalar-compatible ringed-space
automorphisms. Joint algebraicity in the group variable is not part of this
definition, and no reductive invariant-ring theorem or closed-orbit existence
theorem is claimed from this action data alone.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace Toric.FullBook.ClassicalQuotients

open AbstractVarieties

universe u
variable {G : Type u} [Group G] {X Y Z : Variety}

/-- [source] CLS2011 [locator] group actions in section 5.0.
[relation] automorphisms of the actual classical variety, with the group laws and complex-scalar compatibility.
[status] structure definition [scope] an action by individual variety automorphisms; joint algebraicity requires the separate group-variety/product construction. -/
structure Action (G : Type u) [Group G] (X : Variety) where
  hom : G →* Aut X.ringed
  scalars : ∀ (g : G) (U : Opens X.ringed) (c : ℂ),
    (hom g).asIso.hom.hom.c.app (op U) (X.scalars U c) =
      X.scalars ((Opens.map (hom g).asIso.hom.hom.base).obj U) c

/-- [source] CLS2011 [locator] section 5.0, action on points.
[relation] point map of the actual specified automorphism.
[status] construction [scope] the Zariski point space of the variety is retained. -/
def act (ρ : Action G X) (g : G) : X.ringed → X.ringed :=
  (ρ.hom g).asIso.hom.hom.base

/-- [source] CLS2011 [locator] group-action identities used in section 5.0.
[relation] the identity group element fixes each actual variety point.
[status] proved [scope] derived from the monoid homomorphism into automorphisms. -/
theorem act_one (ρ : Action G X) (x : X.ringed) : act ρ 1 x = x := by
  unfold act
  rw [map_one]
  rfl

/-- [source] CLS2011 [locator] group-action identities used in section 5.0.
[relation] multiplication acts by the composite of the two point maps.
[status] proved [scope] the multiplication convention agrees with a left group action. -/
theorem act_mul (ρ : Action G X) (g h : G) (x : X.ringed) :
    act ρ (g * h) x = act ρ g (act ρ h x) := by
  unfold act
  rw [map_mul]
  rfl

/-- [source] CLS2011 [locator] group-action identities used in section 5.0.
[relation] inverse action undoes the original point map.
[status] proved [scope] supports the literal equivalence relation of belonging to one orbit. -/
theorem act_inv_act (ρ : Action G X) (g : G) (x : X.ringed) :
    act ρ g⁻¹ (act ρ g x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

/-- [source] CLS2011 [locator] section 5.0, morphisms of varieties.
[relation] underlying continuous point map of the scalar-compatible ringed-space morphism.
[status] construction [scope] regularity remains in the supplied morphism. -/
def pointMap (q : Morphism X Y) : X.ringed → Y.ringed := q.map.hom.base

/-- [source] CLS2011 [locator] Definition 5.0.5, invariance of the quotient morphism.
[relation] the actual variety morphism is constant on point orbits.
[status] definition [scope] exactly the pointwise source condition; q is already a scalar-compatible regular morphism. -/
def IsInvariantMorphism (ρ : Action G X) (q : Morphism X Y) : Prop :=
  ∀ (g : G) (x : X.ringed), pointMap q (act ρ g x) = pointMap q x

/-- [source] CLS2011 [locator] morphism interpretation of invariance in section 5.0.
[relation] equality of the composed scalar-compatible ringed-space maps.
[status] definition [scope] comparison with the literal pointwise condition is stated separately. -/
def IsInvariantRingedMorphism (ρ : Action G X) (q : Morphism X Y) : Prop :=
  ∀ g : G, (ρ.hom g).asIso.hom ≫ q.map = q.map

/-- [source] CLS2011 [locator] pointwise formulation in Theorem 5.0.6(a).
[relation] equality of the composed ringed maps implies invariance on all actual points.
[status] proved [scope] uses the given maps, without changing the point model. -/
theorem ringedInvariant_implies_pointwise (ρ : Action G X) (q : Morphism X Y)
    (hi : IsInvariantRingedMorphism ρ q) : IsInvariantMorphism ρ q := by
  intro g x
  exact congrArg (fun f : X.ringed ⟶ Y.ringed => f.hom.base x) (hi g)

/-- [source] CLS2011 [locator] morphisms of varieties and Theorem 5.0.6(a).
[relation] the literal pointwise condition agrees with equality of the actual composed ringed-space morphisms.
[status] statement; unproved [scope] the converse depends on pointwise determination of regular morphisms in the constructed affine-atlas model. -/
def invarianceComparisonStatement (ρ : Action G X) (q : Morphism X Y) : Prop :=
  IsInvariantMorphism ρ q ↔ IsInvariantRingedMorphism ρ q

/-- [source] CLS2011 [locator] Definition 5.0.5(b),(c), invariant subsets.
[relation] each actual automorphism carries the given subset onto itself.
[status] definition [scope] defined for all subsets of the classical Zariski point space. -/
def IsInvariantSet (ρ : Action G X) (S : Set X.ringed) : Prop :=
  ∀ g : G, act ρ g '' S = S

/-- [source] CLS2011 [locator] Definition 5.0.5(a), invariant regular functions.
[relation] equality of the actual pullback and restriction on the common domain.
[status] definition [scope] on an invariant open W, this is exactly invariance of a section of O(W). -/
def IsInvariantSection (ρ : Action G X) (W : Opens X.ringed)
    (s : X.ringed.presheaf.obj (op W)) : Prop :=
  ∀ g : G,
    X.ringed.presheaf.map (homOfLE (show
      W ⊓ (Opens.map (ρ.hom g).asIso.hom.hom.base).obj W ≤
        (Opens.map (ρ.hom g).asIso.hom.hom.base).obj W from inf_le_right)).op
        ((ρ.hom g).asIso.hom.hom.c.app (op W) s) =
      X.ringed.presheaf.map (homOfLE (show
        W ⊓ (Opens.map (ρ.hom g).asIso.hom.hom.base).obj W ≤ W from inf_le_left)).op s

/-- [source] CLS2011 [locator] Definition 5.0.5(a)--(c).
[relation] all three good-quotient clauses for actual classical varieties and their regular-function sheaves.
[status] definition [scope] includes separatedness of X and Y, as required explicitly after Example 5.0.15; the three section and closed-image conditions use their actual sheaves and topologies. -/
def IsGoodQuotient (ρ : Action G X) (q : Morphism X Y) : Prop :=
  IsInvariantMorphism ρ q ∧ IsSeparated X ∧ IsSeparated Y ∧
    (∀ U : Opens Y.ringed,
      Function.Injective (q.map.hom.c.app (op U)) ∧
      Set.range (q.map.hom.c.app (op U)) =
        {s | IsInvariantSection ρ ((Opens.map q.map.hom.base).obj U) s}) ∧
    (∀ S : Set X.ringed, IsClosed S → IsInvariantSet ρ S → IsClosed (pointMap q '' S)) ∧
    (∀ S T : Set X.ringed, IsClosed S → IsClosed T →
      IsInvariantSet ρ S → IsInvariantSet ρ T →
        Disjoint S T → Disjoint (pointMap q '' S) (pointMap q '' T))

/-- [source] CLS2011 [locator] separatedness convention after Example 5.0.15.
[relation] every good quotient in the source convention has separated target.
[status] proved [scope] the convention is enforced by the actual predicate. -/
theorem good_target_separated (ρ : Action G X) (q : Morphism X Y)
    (hq : IsGoodQuotient ρ q) : IsSeparated Y := hq.2.2.1

/-- [source] CLS2011 [locator] conclusion after Example 5.0.15.
[relation] a morphism to a nonseparated variety cannot be a good quotient in the book's convention.
[status] proved [scope] applies independently of local invariant-ring computations. -/
theorem not_good_of_target_not_separated (ρ : Action G X) (q : Morphism X Y)
    (hY : ¬ IsSeparated Y) : ¬ IsGoodQuotient ρ q :=
  fun hq => hY (good_target_separated ρ q hq)

/-- [source] CLS2011; StacksProject [locator] Theorem 5.0.6(a); groupoids-quotients.tex, definition-categorical.
[relation] every invariant actual morphism of varieties descends uniquely through q.
[status] definition [scope] all objects in this universal property are separated varieties, and both maps respect the specified complex scalars. -/
def IsCategoricalQuotient (ρ : Action G X) (q : Morphism X Y) : Prop :=
  IsInvariantMorphism ρ q ∧ IsSeparated X ∧ IsSeparated Y ∧
    ∀ (Z : Variety), IsSeparated Z → ∀ f : Morphism X Z,
    IsInvariantMorphism ρ f → ∃! h : Morphism Y Z, q.map ≫ h.map = f.map

/-- [source] CLS2011 [locator] Theorem 5.0.6(a).
[relation] the actual good quotient has the categorical universal property in classical varieties.
[status] statement; unproved [scope] uses the original scalar-compatible variety morphisms. -/
def categoricalStatement (ρ : Action G X) (q : Morphism X Y) : Prop :=
  IsGoodQuotient ρ q → IsCategoricalQuotient ρ q

/-- [source] CLS2011 [locator] Theorem 5.0.6(b).
[relation] surjectivity on the actual variety point sets.
[status] statement; unproved [scope] generic scheme points do not occur in this model. -/
def surjectiveStatement (ρ : Action G X) (q : Morphism X Y) : Prop :=
  IsGoodQuotient ρ q → Function.Surjective (pointMap q)

/-- [source] CLS2011 [locator] Theorem 5.0.6(c).
[relation] quotient topology for the given classical Zariski spaces.
[status] statement; unproved [scope] every subset of Y is tested. -/
def quotientTopologyStatement (ρ : Action G X) (q : Morphism X Y) : Prop :=
  IsGoodQuotient ρ q → ∀ U : Set Y.ringed,
    IsOpen U ↔ IsOpen (pointMap q ⁻¹' U)

/-- [source] CLS2011 [locator] section 5.0, orbits.
[relation] actual point orbit of the specified automorphism action.
[status] definition [scope] orbit closedness below uses this same classical point space. -/
def orbit (ρ : Action G X) (x : X.ringed) : Set X.ringed :=
  {y | ∃ g : G, act ρ g x = y}

/-- [source] CLS2011 [locator] Theorem 5.0.6(e).
[relation] equality of quotient values iff the two classical orbit closures meet.
[status] statement; unproved [scope] closures are in X's classical Zariski topology. -/
def orbitClosureStatement (ρ : Action G X) (q : Morphism X Y) : Prop :=
  IsGoodQuotient ρ q → ∀ x y : X.ringed,
    pointMap q x = pointMap q y ↔ (closure (orbit ρ x) ∩ closure (orbit ρ y)).Nonempty

/-- [source] CLS2011 [locator] Proposition 5.0.8(a).
[relation] every classical point orbit is Zariski closed.
[status] definition [scope] not closedness of a complex-point subset in a larger scheme space. -/
def AllOrbitsClosed (ρ : Action G X) : Prop := ∀ x : X.ringed, IsClosed (orbit ρ x)

/-- [source] CLS2011 [locator] Proposition 5.0.8(b).
[relation] each point fiber is precisely an orbit of the original action.
[status] definition [scope] includes both implications, for every pair of points. -/
def FibersAreOrbits (ρ : Action G X) (q : Morphism X Y) : Prop :=
  ∀ x y : X.ringed, pointMap q x = pointMap q y ↔ ∃ g : G, act ρ g x = y

/-- [source] CLS2011 [locator] Proposition 5.0.8(c), orbit equivalence relation.
[relation] equality of orbits with its equivalence laws proved from the actual action.
[status] proved construction [scope] no larger equivalence closure is substituted. -/
def orbitSetoid (ρ : Action G X) : Setoid X.ringed where
  r x y := ∃ g : G, act ρ g x = y
  iseqv := ⟨fun x => ⟨1, act_one ρ x⟩,
    fun {x y} h => by
      obtain ⟨g, rfl⟩ := h
      exact ⟨g⁻¹, act_inv_act ρ g x⟩,
    fun {x y z} hxy hyz => by
      obtain ⟨g, hg⟩ := hxy
      obtain ⟨h, hh⟩ := hyz
      exact ⟨h * g, by rw [act_mul, hg, hh]⟩⟩

/-- [source] CLS2011 [locator] Proposition 5.0.8(c).
[relation] quotient by the proved same-orbit equivalence relation.
[status] construction [scope] the actual quotient of the original point set. -/
def OrbitSpace (ρ : Action G X) : Type := Quotient (orbitSetoid ρ)

/-- [source] CLS2011 [locator] Proposition 5.0.8(c), projection onto orbits.
[relation] canonical quotient map, not a chosen enumeration of orbits.
[status] construction [scope] defined on every classical point. -/
def orbitProjection (ρ : Action G X) : X.ringed → OrbitSpace ρ := Quotient.mk _

/-- [source] CLS2011 [locator] Proposition 5.0.8(c).
[relation] two canonical quotient values agree exactly when the original points share an orbit.
[status] proved [scope] no geometric quotient or good-quotient hypothesis is needed. -/
theorem orbitProjection_eq_iff (ρ : Action G X) (x y : X.ringed) :
    orbitProjection ρ x = orbitProjection ρ y ↔ ∃ g : G, act ρ g x = y :=
  Quotient.eq_iff_equiv

/-- [source] CLS2011 [locator] Proposition 5.0.8(c), induced quotient map.
[relation] an invariant morphism factors through the actual orbit quotient.
[status] construction [scope] well-definedness is proved from invariance of the original morphism. -/
def orbitQuotientMap (ρ : Action G X) (q : Morphism X Y)
    (hi : IsInvariantMorphism ρ q) : OrbitSpace ρ → Y.ringed :=
  Quotient.lift (pointMap q) (by
    intro x y hxy
    obtain ⟨g, rfl⟩ := hxy
    exact (hi g x).symm)

/-- [source] CLS2011 [locator] Proposition 5.0.8(c).
[relation] the induced quotient map agrees with q on every representative.
[status] proved [scope] verifies the specified map, rather than existence of an unrelated bijection. -/
theorem orbitQuotientMap_projection (ρ : Action G X) (q : Morphism X Y)
    (hi : IsInvariantMorphism ρ q) (x : X.ringed) :
    orbitQuotientMap ρ q hi (orbitProjection ρ x) = pointMap q x := rfl

/-- [source] CLS2011 [locator] Proposition 5.0.8(d).
[relation] actual orbit-pair map (g,x) maps to (g*x,x).
[status] construction [scope] this is a map of point sets; the variety product construction is separate. -/
def orbitPairMap (ρ : Action G X) : G × X.ringed → X.ringed × X.ringed :=
  fun p => (act ρ p.1 p.2, p.2)

/-- [source] CLS2011 [locator] Proposition 5.0.8(d).
[relation] actual fiber-product point relation for q with itself.
[status] definition [scope] equality of the two prescribed quotient values. -/
def fiberRelation (q : Morphism X Y) : Set (X.ringed × X.ringed) :=
  {p | pointMap q p.1 = pointMap q p.2}

/-- [source] CLS2011 [locator] Proposition 5.0.8(a)--(d).
[relation] the four source conditions, with the canonical quotient map in the bijection clause.
[status] statement; unproved [scope] (d) is the literal point-set image equality; no unconstructed variety fiber product is substituted. -/
def orbitCriteriaStatement (ρ : Action G X) (q : Morphism X Y) : Prop :=
  ∀ hq : IsGoodQuotient ρ q,
    (AllOrbitsClosed ρ ↔ FibersAreOrbits ρ q) ∧
    (AllOrbitsClosed ρ ↔ Function.Bijective (orbitQuotientMap ρ q hq.1)) ∧
    (AllOrbitsClosed ρ ↔ Set.range (orbitPairMap ρ) = fiberRelation q)

/-- [source] CLS2011 [locator] definition after Proposition 5.0.8.
[relation] good quotient with its actual classical fibers equal to orbits.
[status] definition [scope] the orbit and fiber are tested in the same point model. -/
def IsGeometricQuotient (ρ : Action G X) (q : Morphism X Y) : Prop :=
  IsGoodQuotient ρ q ∧ FibersAreOrbits ρ q

/-- [source] CLS2011 [locator] open subvarieties in Theorem 5.0.6(d) and Proposition 5.0.11.
[relation] an actual variety and open immersion representing the specified open subset.
[status] structure definition [scope] does not assume the existence of a finite affine atlas for every open subset. -/
structure OpenSubvariety (X : Variety) (U : Opens X.ringed) where
  variety : Variety
  inclusion : Morphism variety X
  open_immersion : SheafedSpace.IsOpenImmersion inclusion.map
  image : Set.range (pointMap inclusion) = U

/-- [source] CLS2011 [locator] open subvarieties, used in section 5.0.
[relation] every Zariski open subset has the required actual finite-affine-atlas variety structure.
[status] statement; unproved [scope] the finite atlas is part of the existential conclusion. -/
def openSubvarietyExistsStatement (X : Variety) : Prop :=
  ∀ U : Opens X.ringed, Nonempty (OpenSubvariety X U)

/-- [source] CLS2011 [locator] Theorem 5.0.6(d), restricting the group action.
[relation] inclusion intertwines each actual automorphism with the original action.
[status] definition [scope] unrelated actions on the open subvariety are excluded. -/
def IsRestrictedAction (ρ : Action G X) {U : Opens X.ringed}
    (S : OpenSubvariety X U) (τ : Action G S.variety) : Prop :=
  ∀ g : G, (τ.hom g).asIso.hom ≫ S.inclusion.map =
    S.inclusion.map ≫ (ρ.hom g).asIso.hom

/-- [source] CLS2011 [locator] Theorem 5.0.6(d).
[relation] a good quotient on the actual inverse-image open, commuting with the original map and inclusions.
[status] definition [scope] the source is exactly q inverse U and the target exactly U, up to their displayed open immersions. -/
def HasGoodRestriction (ρ : Action G X) (q : Morphism X Y) (U : Opens Y.ringed) : Prop :=
  ∃ (S : OpenSubvariety X ((Opens.map q.map.hom.base).obj U))
    (T : OpenSubvariety Y U) (τ : Action G S.variety) (r : Morphism S.variety T.variety),
      IsRestrictedAction ρ S τ ∧ S.inclusion.map ≫ q.map = r.map ≫ T.inclusion.map ∧
        IsGoodQuotient τ r

/-- [source] CLS2011 [locator] Theorem 5.0.6(d).
[relation] every target-open restriction of the original good quotient is good.
[status] statement; unproved [scope] existence of the restricted varieties, action and morphism is included in the conclusion. -/
def restrictionStatement (ρ : Action G X) (q : Morphism X Y) : Prop :=
  IsGoodQuotient ρ q → ∀ U : Opens Y.ringed, HasGoodRestriction ρ q U

/-- [source] CLS2011 [locator] Proposition 5.0.11(b).
[relation] a geometric quotient on the actual inverse-image open with the prescribed inclusions.
[status] definition [scope] the map and action must restrict the original map and action. -/
def HasGeometricRestriction (ρ : Action G X) (q : Morphism X Y)
    (U : Opens Y.ringed) : Prop :=
  ∃ (S : OpenSubvariety X ((Opens.map q.map.hom.base).obj U))
    (T : OpenSubvariety Y U) (τ : Action G S.variety) (r : Morphism S.variety T.variety),
      IsRestrictedAction ρ S τ ∧ S.inclusion.map ≫ q.map = r.map ≫ T.inclusion.map ∧
        IsGeometricQuotient τ r

/-- [source] CLS2011 [locator] Proposition 5.0.11(a).
[relation] closed orbits on a Zariski dense invariant open subset of the original variety.
[status] definition [scope] orbit closedness is in all of X, not only in the chosen open. -/
def DenseClosedOrbitOpen (ρ : Action G X) : Prop :=
  ∃ U : Opens X.ringed, Dense (U : Set X.ringed) ∧
    IsInvariantSet ρ U ∧ ∀ x : X.ringed, x ∈ U → IsClosed (orbit ρ x)

/-- [source] CLS2011 [locator] Proposition 5.0.11(a),(b).
[relation] literal source record of the dense invariant closed-orbit criterion.
[status] source record; not an accepted theorem target [scope] the source permits reducible varieties. The implication from a dense target open to a dense inverse image needs an additional hypothesis; see the separate irreducible formulation. -/
def almostGeometricCriterionLiteral (ρ : Action G X) (q : Morphism X Y) : Prop :=
  IsGoodQuotient ρ q →
    (DenseClosedOrbitOpen ρ ↔ ∃ U : Opens Y.ringed,
      Dense (U : Set Y.ringed) ∧ HasGeometricRestriction ρ q U)

/-- [source] CLS2011 [locator] Proposition 5.0.11, explicit dense-preimage formulation.
[relation] the closed-orbit locus is dense exactly when a geometric target restriction has dense inverse image as well.
[status] corrected-scope statement; unproved [scope] keeps reducible varieties and states the missing density condition explicitly; it is not attributed to the author's errata. -/
def almostGeometricDensePreimageStatement (ρ : Action G X) (q : Morphism X Y) : Prop :=
  IsGoodQuotient ρ q →
    (DenseClosedOrbitOpen ρ ↔ ∃ U : Opens Y.ringed,
      Dense (U : Set Y.ringed) ∧ Dense (pointMap q ⁻¹' (U : Set Y.ringed)) ∧
        HasGeometricRestriction ρ q U)

/-- [source] CLS2011 [locator] Proposition 5.0.11, irreducible-source formulation.
[relation] the source equivalence with an explicit irreducibility hypothesis ensuring dense inverse images of nonempty opens.
[status] corrected-scope statement; unproved [scope] this extra hypothesis is not presented as part of the printed statement or as an author erratum. The unrestricted literal is retained separately. -/
def almostGeometricCriterionStatement (ρ : Action G X) (q : Morphism X Y) : Prop :=
  AbstractVarieties.IsIrreducible X → almostGeometricCriterionLiteral ρ q

/-- [source] CLS2011 [locator] definition after Proposition 5.0.11.
[relation] good quotient with a dense open geometric restriction.
[status] definition [scope] density is retained even when X and Y are reducible. -/
def IsAlmostGeometricQuotient (ρ : Action G X) (q : Morphism X Y) : Prop :=
  IsGoodQuotient ρ q ∧ ∃ U : Opens Y.ringed,
    Dense (U : Set Y.ringed) ∧ HasGeometricRestriction ρ q U

/-- [source] CLS2011 [locator] Proposition 5.0.12.
[relation] a quotient is good if its canonical restrictions over an arbitrary target-open cover are good.
[status] statement; unproved [scope] X and Y are separated, as required by the book; separatedness is not inferred from the open cover. -/
def localCriterionStatement {ι : Type*} (ρ : Action G X) (q : Morphism X Y)
    (U : ι → Opens Y.ringed) : Prop :=
  IsSeparated X → IsSeparated Y → IsInvariantMorphism ρ q →
    (∀ y : Y.ringed, ∃ i : ι, y ∈ U i) →
    (∀ i : ι, HasGoodRestriction ρ q (U i)) → IsGoodQuotient ρ q

end Toric.FullBook.ClassicalQuotients
