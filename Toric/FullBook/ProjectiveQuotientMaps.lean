module

public import Toric.FullBook.ProjectiveUniversalQuotients

/-! # The map of projectivizations determined by an actual sheaf surjection -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry

namespace Toric.FullBook.ProjectiveQuotientMaps

variable {X : Scheme} {b : X ⟶ Spec (CommRingCat.of ℂ)}
  {E F G : X.Modules} {n m k : ℕ}
  {P : SheafProjectivization.Data X b E n}
  {Q : SheafProjectivization.Data X b F m}
  {R : SheafProjectivization.Data X b G k}

/-- [source] CLS2011 [locator] the induced map P(F) to P(E) in Lemma 7.0.8(c).
[relation] the actual E-line-quotient on P(F) is pi_F-star alpha followed by the universal F quotient.
[status] construction [scope] its line and arrow are fixed by alpha and Q, not chosen to fit an embedding. -/
def inducedQuotient (α : E ⟶ F) [Epi α] (V : ProjectiveUniversalQuotients.Data Q) :
    LineQuotients.Data E Q.projectiveBundle.projection :=
  LineQuotients.precompose E α V.universal

/-- [source] CLS2011 [locator] the natural induced map of Lemma 7.0.8(c), via the Stacks quotient universal property.
[relation] the unique classifying morphism of the original composed quotient gives the contravariant map over X.
[status] construction conditional on supplied universal-quotient realizations [scope] no closed immersion or injectivity is assumed in this definition. -/
def inducedOver (α : E ⟶ F) [Epi α]
    (U : ProjectiveUniversalQuotients.Data P) (V : ProjectiveUniversalQuotients.Data Q) :
    Over.mk Q.projectiveBundle.projection ⟶ Over.mk P.projectiveBundle.projection :=
  ProjectiveUniversalQuotients.classify U (inducedQuotient α V)

/-- [source] CLS2011 [locator] the induced map P(F) to P(E) in Lemma 7.0.8(c).
[relation] the actual underlying scheme morphism is obtained from the uniquely classified original quotient.
[status] construction conditional on supplied representability [scope] direction is P(F) to P(E). -/
def induced (α : E ⟶ F) [Epi α]
    (U : ProjectiveUniversalQuotients.Data P) (V : ProjectiveUniversalQuotients.Data Q) :
    Q.projectiveBundle.total ⟶ P.projectiveBundle.total := (inducedOver α U V).left

/-- [source] CLS2011 [locator] base compatibility of the induced map in Lemma 7.0.8(c).
[relation] the actual induced morphism preserves the original projection to X.
[status] proved [scope] no abstract replacement of either projectivization occurs. -/
theorem induced_over (α : E ⟶ F) [Epi α]
    (U : ProjectiveUniversalQuotients.Data P) (V : ProjectiveUniversalQuotients.Data Q) :
    induced α U V ≫ P.projectiveBundle.projection = Q.projectiveBundle.projection :=
  (inducedOver α U V).w

/-- [source] CLS2011 [locator] naturality of the map in Lemma 7.0.8(c); Stacks canonical quotient description.
[relation] pullback along the constructed map recovers precisely pi_F-star alpha followed by the universal F quotient.
[status] proved [scope] the equation includes the actual quotient arrow and canonical pullback composition isomorphism. -/
theorem induced_realizes (α : E ⟶ F) [Epi α]
    (U : ProjectiveUniversalQuotients.Data P) (V : ProjectiveUniversalQuotients.Data Q) :
    LineQuotients.Realizes E (inducedQuotient α V) U.universal
      (induced α U V) (induced_over α U V) := ProjectiveUniversalQuotients.classify_realizes U _

/-- [source] CLS2011 [locator] the injectivity assertion of Lemma 7.0.8(c).
[relation] the canonical map associated to the original surjection is injective on scheme points.
[status] statement; unproved [scope] unlike an arbitrary embedding-existence assertion, the map is fixed by the quotient universal property. -/
def injectiveStatement (α : E ⟶ F) [Epi α]
    (U : ProjectiveUniversalQuotients.Data P) (V : ProjectiveUniversalQuotients.Data Q) : Prop :=
  Function.Injective (induced α U V)

/-- [source] Stacks constructions [locator] projective bundle functoriality for a quotient; CLS 7.0.8(c).
[relation] the same canonical morphism is a closed immersion.
[status] statement; unproved [scope] this stronger scheme-theoretic conclusion is distinguished from the printed injectivity assertion. -/
def closedImmersionStatement (α : E ⟶ F) [Epi α]
    (U : ProjectiveUniversalQuotients.Data P) (V : ProjectiveUniversalQuotients.Data Q) : Prop :=
  IsClosedImmersion (induced α U V)

/-- [source] Stacks constructions [locator] identity on the functor of invertible quotient pairs.
[relation] the map induced by the identity sheaf epimorphism is the identity on the original projectivization.
[status] statement; unproved [scope] concerns the constructed map, not a freely chosen morphism. -/
def identityStatement (U : ProjectiveUniversalQuotients.Data P) : Prop :=
  induced (𝟙 E) U U = 𝟙 P.projectiveBundle.total

/-- [source] Stacks constructions [locator] composition on the functor of invertible quotient pairs; CLS contravariance in (7.0.3).
[relation] composition of sheaf surjections gives the reverse composite of the constructed projectivization morphisms.
[status] statement; unproved [scope] all three original total spaces, quotient arrows and over-X structures are fixed. -/
def compositionStatement (α : E ⟶ F) (β : F ⟶ G) [Epi α] [Epi β]
    (U : ProjectiveUniversalQuotients.Data P) (V : ProjectiveUniversalQuotients.Data Q)
    (W : ProjectiveUniversalQuotients.Data R) : Prop :=
  induced (α ≫ β) U W = induced β V W ≫ induced α U V

/-- [source] CLS2011 [locator] Lemma 7.0.8(c), original inputs and canonical induced map.
[relation] every sheaf epimorphism has original dual-bundle projectivizations with universal quotients, and their canonical induced map is injective.
[status] statement; unproved [scope] only the original locally free sheaves and epimorphism are inputs; existence of universal realizations is part of the conclusion. -/
def fullStatement (α : E ⟶ F) (n m : ℕ) : Prop :=
  SheafFoundations.LocallyFreeRank X E (n + 1) →
  SheafFoundations.LocallyFreeRank X F (m + 1) →
  ∀ (_hα : Epi α), ∃ (P : SheafProjectivization.Data X b E n)
    (Q : SheafProjectivization.Data X b F m)
    (U : ProjectiveUniversalQuotients.Data P) (V : ProjectiveUniversalQuotients.Data Q),
      injectiveStatement α U V

end Toric.FullBook.ProjectiveQuotientMaps
