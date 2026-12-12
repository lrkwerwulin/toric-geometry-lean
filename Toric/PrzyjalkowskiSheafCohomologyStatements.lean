module
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Actual sheaf cohomology retaining the scalar module structure

The core construction is adapted from AxiomMath/Stacks, commit
f56a316ddf7a930906d88b78d6f9a2668cffd0cf,
StacksFrontier/AlgebraicGeometry/Curves/GenusCurve/Basic.lean,
`AlgebraicGeometry.structureSheafCohomology` (Apache-2.0).
We generalize its structure-sheaf argument to an arbitrary sheaf of modules.
The imported mathematical operations are Mathlib's actual right-derived
functor, actual scheme-module pushforward, and actual global sections on
Spec R. This local adaptation is compiled with the project's existing pinned
Lean/mathlib; it does not claim that the whole external Stacks repository was
built or that its Frontier tier received human review.
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Toric.PrzyjalkowskiSheafCohomologyStatements
universe u

/-- Global sections on a scheme over Spec R, with scalars retained over R.
[source] AxiomStacksF56a316; Mathlib401d
[locator] StacksFrontier/AlgebraicGeometry/Curves/GenusCurve/Basic.lean, structureSheafCohomology; Mathlib AlgebraicGeometry.Modules.Tilde.moduleSpecΓFunctor.
[relation] external_formal_definition_adaptation
[status] definition
[scope] Actual functor from O_X-module sheaves to R-modules; no numerical cohomology input.
-/
def moduleGlobalSectionsFunctor {R : Type u} [CommRing R] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of R)) : X.Modules ⥤ ModuleCat.{u} R :=
  (Scheme.Modules.pushforward s) ⋙ moduleSpecΓFunctor

/-- The actual right-derived global section functor, evaluated on a module sheaf.
[source] AxiomStacksF56a316; Mathlib401d
[locator] StacksFrontier/AlgebraicGeometry/Curves/GenusCurve/Basic.lean, structureSheafCohomology; Mathlib CategoryTheory.Abelian.RightDerived.
[relation] external_formal_definition_generalization
[status] definition
[scope] An R-module in every degree. The construction uses the actual sheaf and actual structural morphism, not a supplied vector space.
-/
abbrev sheafCohomology {R : Type u} [CommRing R] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of R)) (F : X.Modules) (i : ℕ) : ModuleCat.{u} R :=
  letI : (moduleSpecΓFunctor (R := .of R)).Additive := ⟨by intro M N φ ψ; ext x; rfl⟩
  ((((Scheme.Modules.pushforward s) ⋙ moduleSpecΓFunctor).rightDerived i).obj F)

/-- The actual structure-sheaf cohomology, specialized from the preceding functor.
[source] AxiomStacksF56a316
[locator] StacksFrontier/AlgebraicGeometry/Curves/GenusCurve/Basic.lean, structureSheafCohomology.
[relation] external_formal_definition_adaptation
[status] definition
[scope] H^i(X,O_X) as a genuine R-module for the given map to Spec R.
-/
abbrev structureModuleCohomology {R : Type u} [CommRing R] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of R)) (i : ℕ) : ModuleCat.{u} R :=
  sheafCohomology s (SheafOfModules.unit X.ringCatSheaf) i

/-- The arithmetic-genus formula as the dimension of actual H^1(O_X).
[source] AxiomStacksF56a316; Stacks0BY6
[locator] StacksFrontier/AlgebraicGeometry/Curves/GenusCurve/Basic.lean, genus; Stacks Definition 53.8.1 (0BY7 within section 0BY6).
[relation] external_formal_definition_adaptation
[status] definition
[scope] The number can be formed for every scheme over a field. Properness, dimension one and H^0(O)=k are needed for its conventional interpretation as curve genus.
-/
def curveGenus {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) : ℕ :=
  Module.finrank k (structureModuleCohomology s 1)

/-- Proper structure-sheaf cohomology is finite dimensional over the base field.
[source] Stacks02O3; AxiomStacksF56a316
[locator] Stacks Lemma 30.19.2; StacksFrontier/AlgebraicGeometry/Curves/GenusCurve/Basic.lean.
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] The properness hypothesis is retained explicitly; the field base is noetherian.
-/
def properStructureCohomologyFiniteStatement {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (_hs : IsProper s) (i : ℕ) : Prop :=
  Module.Finite k (structureModuleCohomology s i)

/-- Genus zero is equivalent to actual H^1(O_X) vanishing under properness.
[source] Stacks0BY6; Stacks02O3
[locator] Stacks Definition 53.8.1 and Lemma 30.19.2.
[relation] finite_dimension_zero_comparison
[status] statement; proposition defined, no proof supplied.
[scope] Properness supplies the finite-dimensionality prerequisite, preventing finrank of an infinite-dimensional space from being used as a false zero criterion.
-/
def curveGenusZeroIffStatement {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (_hs : IsProper s) : Prop :=
  curveGenus s = 0 ↔ Subsingleton (structureModuleCohomology s 1)

/-- Isomorphic sheaves have isomorphic actual cohomology modules.
[source] Mathlib401d; AxiomStacksF56a316
[locator] CategoryTheory.Functor.mapIso applied to the right-derived global section functor.
[relation] derived_functoriality
[status] statement; proposition defined, no proof supplied.
[scope] Isomorphism of actual sheaves, not equality of separately supplied dimensions.
-/
def cohomologySheafIsoStatement {R : Type u} [CommRing R] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of R)) (F G : X.Modules) (_e : F ≅ G) (i : ℕ) : Prop :=
  Nonempty (sheafCohomology s F i ≅ sheafCohomology s G i)

end Toric.PrzyjalkowskiSheafCohomologyStatements
