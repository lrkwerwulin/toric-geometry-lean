module
public import Toric.CartierSheafStatements
public import Toric.DivisorClassStatements

/-!
# Actual line bundles, their isomorphism classes and Cartier comparison

The class set is the quotient of actual locally rank-one module sheaves by
actual sheaf isomorphisms. No Cartier/Picard identification is built into that
quotient. The comparison map descends only after its exact respectfulness
theorem is supplied; existence and injectivity/surjectivity remain explicit
statement targets. On an integral locally Noetherian scheme the associated
Weil class gives the codimension-one first Chern class. Its equality with a
Chow class and the higher intersection operations are additional comparisons.
-/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Toric.PrzyjalkowskiLineBundleStatements
open CartierDivisorStatements CartierSheafStatements DivisorClassStatements
open PrincipalDivisorStatements
universe u

/-- Local rank one in the actual category of module sheaves.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Stacks 01CR, invertible sheaves; local CartierSheafStatements
[relation] actual_sheaf_construction
[status] definition
[scope] Actual module sheaves and actual isomorphisms; no group structure is postulated on the class set.
-/
def IsLocallyRankOne (X : Scheme.{u}) (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (L.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)

/-- An actual line bundle on a scheme.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Stacks 01CR, invertible sheaves; local CartierSheafStatements
[relation] actual_sheaf_construction
[status] definition
[scope] Actual module sheaves and actual isomorphisms; no group structure is postulated on the class set.
-/
structure LineBundle (X : Scheme.{u}) where
  sheaf : X.Modules
  locally_rank_one : IsLocallyRankOne X sheaf

/-- The actual equivalence relation given by sheaf isomorphisms.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Stacks 01CR, invertible sheaves; local CartierSheafStatements
[relation] actual_sheaf_construction
[status] definition
[scope] Actual module sheaves and actual isomorphisms; no group structure is postulated on the class set.
-/
def lineBundleSetoid (X : Scheme.{u}) : Setoid (LineBundle X) where
  r L M := Nonempty (L.sheaf ≅ M.sheaf)
  iseqv := ⟨fun L => ⟨Iso.refl _⟩,
    fun h => h.map Iso.symm,
    fun h₁ h₂ => h₁.elim fun e₁ => h₂.elim fun e₂ => ⟨e₁ ≪≫ e₂⟩⟩

/-- The isomorphism class set of actual line bundles.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Stacks 01CR, invertible sheaves; local CartierSheafStatements
[relation] actual_sheaf_construction
[status] definition
[scope] This is the underlying Picard class set. Tensor product and its group laws have not been silently assumed.
-/
abbrev LineBundleClasses (X : Scheme.{u}) := Quotient (lineBundleSetoid X)

/-- The actual line-bundle quotient map.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Stacks 01CR, invertible sheaves; local CartierSheafStatements
[relation] actual_sheaf_construction
[status] definition
[scope] Actual module sheaves and actual isomorphisms; no group structure is postulated on the class set.
-/
def lineBundleClass (X : Scheme.{u}) (L : LineBundle X) : LineBundleClasses X :=
  Quotient.mk (lineBundleSetoid X) L

/-- Equality of line-bundle classes is exactly actual sheaf isomorphism.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Stacks 01CR, invertible sheaves; local CartierSheafStatements
[relation] quotient_well_definedness
[status] statement; proposition defined, no proof supplied.
[scope] Actual module sheaves and actual isomorphisms; no group structure is postulated on the class set.
-/
def lineBundleClassEqualityStatement (X : Scheme.{u}) (L M : LineBundle X) : Prop :=
  lineBundleClass X L = lineBundleClass X M ↔ Nonempty (L.sheaf ≅ M.sheaf)

/-- The trivial line bundle as an actual module sheaf.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Stacks 01CR, invertible sheaves; local CartierSheafStatements
[relation] actual_sheaf_construction
[status] definition
[scope] Actual module sheaves and actual isomorphisms; no group structure is postulated on the class set.
-/
def trivialLineBundle (X : Scheme.{u}) : LineBundle X where
  sheaf := SheafOfModules.unit X.ringCatSheaf
  locally_rank_one x := ⟨⊤, by trivial, ⟨Scheme.Modules.restrictUnitIso (⊤ : X.Opens).ι⟩⟩

/-- The actual pullback sheaf of a line bundle.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Stacks 01CR, invertible sheaves; local CartierSheafStatements
[relation] actual_sheaf_construction
[status] definition
[scope] Actual module sheaves and actual isomorphisms; no group structure is postulated on the class set.
-/
def lineBundlePullbackSheaf {X Y : Scheme.{u}} (f : X ⟶ Y) (L : LineBundle Y) : X.Modules :=
  (Scheme.Modules.pullback f).obj L.sheaf

/-- Pullback preserves actual local rank one.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Stacks 01CR, invertible sheaves; local CartierSheafStatements
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Actual module sheaves and actual isomorphisms; no group structure is postulated on the class set.
-/
def lineBundlePullbackRankOneStatement {X Y : Scheme.{u}} (f : X ⟶ Y) (L : LineBundle Y) : Prop :=
  IsLocallyRankOne X (lineBundlePullbackSheaf f L)

/-- The bundled pullback requires precisely its stated local-rank theorem.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Stacks 01CR, invertible sheaves; local CartierSheafStatements
[relation] actual_sheaf_construction
[status] definition
[scope] The proof input certifies local rank of the prescribed actual pullback sheaf. It supplies no substitute sheaf or numerical invariant.
-/
def lineBundlePullback {X Y : Scheme.{u}} (f : X ⟶ Y) (L : LineBundle Y)
    (h : lineBundlePullbackRankOneStatement f L) : LineBundle X :=
  ⟨lineBundlePullbackSheaf f L, h⟩

variable (X : Scheme.{u}) [IsIntegral X]

/-- Every Cartier divisor produces a genuine line bundle by the proved local frames.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Local CartierSheafStatements.cartierSheafLocallyRankOne, already proved
[relation] actual_sheaf_construction
[status] proved construction
[scope] Actual module sheaves and actual isomorphisms; no group structure is postulated on the class set.
-/
def cartierLineBundle (D : CartierDivisor X) : LineBundle X :=
  ⟨cartierSheaf X D, cartierSheafLocallyRankOne X D⟩

/-- The exact respectfulness statement needed to descend Cartier sheaves to classes.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Stacks 01CR, invertible sheaves; local CartierSheafStatements
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Actual module sheaves and actual isomorphisms; no group structure is postulated on the class set.
-/
def cartierPicardDescentStatement : Prop :=
  ∀ D E : CartierDivisor X, cartierClassMap X D = cartierClassMap X E →
    Nonempty (cartierSheaf X D ≅ cartierSheaf X E)

/-- The actual map from Cartier classes to line-bundle isomorphism classes.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Stacks Cartier divisors and invertible sheaves; quotient descent
[relation] actual_sheaf_construction
[status] definition
[scope] The input is only the exact respectfulness proof for the specified O(D) construction; no arbitrary comparison function is supplied.
-/
def cartierClassToLineBundleClass (h : cartierPicardDescentStatement X) :
    CartierClassGroup X → LineBundleClasses X :=
  Quotient.lift (fun D => lineBundleClass X (cartierLineBundle X D)) (by
    intro D E hDE
    apply Quotient.sound
    exact h D E (Quotient.sound hDE))

/-- The descended comparison has its required value on each divisor.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Stacks 01CR, invertible sheaves; local CartierSheafStatements
[relation] quotient_well_definedness
[status] statement; proposition defined, no proof supplied.
[scope] Actual module sheaves and actual isomorphisms; no group structure is postulated on the class set.
-/
def cartierClassToLineBundleClassEvaluationStatement (h : cartierPicardDescentStatement X)
    (D : CartierDivisor X) : Prop :=
  cartierClassToLineBundleClass X h (cartierClassMap X D) =
    lineBundleClass X (cartierLineBundle X D)

/-- An actual line bundle on an integral scheme has a Cartier representative.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Stacks 01X5, 02OZ and Cartier-divisor/invertible-sheaf comparison via a nonzero rational section
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Integrality supplies a genuine generic point and function field; the conclusion constructs a divisor representing the specified actual sheaf.
-/
def lineBundleCartierRepresentationStatement (L : LineBundle X) : Prop :=
  ∃ D : CartierDivisor X, Nonempty (cartierSheaf X D ≅ L.sheaf)

/-- Isomorphic Cartier sheaves have the same actual Cartier class.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Stacks 01CR, invertible sheaves; local CartierSheafStatements
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Actual module sheaves and actual isomorphisms; no group structure is postulated on the class set.
-/
def cartierPicardInjectivityStatement (D E : CartierDivisor X) : Prop :=
  Nonempty (cartierSheaf X D ≅ cartierSheaf X E) → cartierClassMap X D = cartierClassMap X E

/-- The Cartier/Picard class comparison is a bijection under its descent theorem.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Stacks 01CR, invertible sheaves; local CartierSheafStatements
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Actual module sheaves and actual isomorphisms; no group structure is postulated on the class set.
-/
def cartierPicardBijectionStatement (h : cartierPicardDescentStatement X) : Prop :=
  Function.Bijective (cartierClassToLineBundleClass X h)

/-- The actual comparison equivalence after the stated bijection theorem.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Stacks 01CR, invertible sheaves; local CartierSheafStatements
[relation] actual_sheaf_construction
[status] definition
[scope] Constructed from the specified quotient map and its precise bijection theorem; it is not an arbitrary equivalence assumed in a model structure.
-/
def cartierPicardEquiv (h : cartierPicardDescentStatement X)
    (hb : cartierPicardBijectionStatement X h) : CartierClassGroup X ≃ LineBundleClasses X :=
  Equiv.ofBijective (cartierClassToLineBundleClass X h) hb

/-- Choose a genuine Cartier divisor for the prescribed actual line bundle.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Stacks 01CR, invertible sheaves; local CartierSheafStatements
[relation] actual_sheaf_construction
[status] definition
[scope] The existence theorem is explicit and its witness is a Cartier divisor whose actual O(D) sheaf is isomorphic to the prescribed line bundle.
-/
def lineBundleCartierRepresentative (L : LineBundle X)
    (h : lineBundleCartierRepresentationStatement X L) : CartierDivisor X :=
  Classical.choose h

/-- The chosen representative comes with an actual sheaf isomorphism target.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Stacks 01CR, invertible sheaves; local CartierSheafStatements
[relation] choice_well_definedness
[status] statement; proposition defined, no proof supplied.
[scope] Actual module sheaves and actual isomorphisms; no group structure is postulated on the class set.
-/
def lineBundleCartierRepresentativeCorrectStatement (L : LineBundle X)
    (h : lineBundleCartierRepresentationStatement X L) : Prop :=
  Nonempty (cartierSheaf X (lineBundleCartierRepresentative X L h) ≅ L.sheaf)

/-- The actual codimension-one Chern class in the Weil divisor class group.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Stacks Cartier-to-Weil class map; first Chern class in codimension one
[relation] actual_sheaf_construction
[status] definition
[scope] An actual quotient of Weil cycles by principal cycles. This is not yet the full operational Chow ring or a Chern class on a Deligne--Mumford stack.
-/
def firstChernWeilClass [IsLocallyNoetherian X]
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (L : LineBundle X) (h : lineBundleCartierRepresentationStatement X L) :
    WeilClassGroup X hLF :=
  cartierToWeilClass X hLF (lineBundleCartierRepresentative X L h)

/-- The Chern class is independent of the representation proof and chosen divisor.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Stacks 01CR, invertible sheaves; local CartierSheafStatements
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Actual module sheaves and actual isomorphisms; no group structure is postulated on the class set.
-/
def firstChernWeilClassIndependentStatement [IsLocallyNoetherian X]
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (L : LineBundle X) (h₁ h₂ : lineBundleCartierRepresentationStatement X L) : Prop :=
  firstChernWeilClass X hLF L h₁ = firstChernWeilClass X hLF L h₂

/-- The intrinsic formula of the Chern class at every actual Cartier representative.
[source] Stacks01CR; Stacks02AR; Mathlib401d
[locator] Stacks 01CR, invertible sheaves; local CartierSheafStatements
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Actual module sheaves and actual isomorphisms; no group structure is postulated on the class set.
-/
def firstChernWeilClassFormulaStatement [IsLocallyNoetherian X]
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (L : LineBundle X) (h : lineBundleCartierRepresentationStatement X L)
    (D : CartierDivisor X) (_e : Nonempty (cartierSheaf X D ≅ L.sheaf)) : Prop :=
  firstChernWeilClass X hLF L h = cartierToWeilClass X hLF D

end Toric.PrzyjalkowskiLineBundleStatements
