module
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Actual affine two-term cotangent models and obstruction data

The target of each map is Mathlib's actual polynomial-presentation complex
I/I² -> S tensor_P Omega_(P/R), with actual kernel and cokernel. Perfectness
means both displayed terms are finite projective S-modules. The obstruction
condition is bijectivity on the actual degree-zero cokernel and surjectivity
on the actual degree-minus-one kernel, as in Behrend--Fantechi Definition 4.4.

This module is local affine algebra. It does not claim an algebraic stable-map
stack, the full global cotangent complex, etale descent of this datum, the
stable-map complex (R pi_* f^* T_X)^dual, or a virtual fundamental cycle.
The polynomial-presentation model is the truncation in degrees [-1,0]; it
is not substituted for all lower degrees of the cotangent complex.
-/
@[expose] public noncomputable section
open CategoryTheory
namespace Toric.PrzyjalkowskiAffineObstructionStatements
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- An actual two-term module complex concentrated in degrees -1 and 0.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Definitions 4.4 and 5.1; Mathlib Extension/Cotangent/Basic
[relation] actual_affine_obstruction_construction
[status] definition
[scope] Local affine algebra from actual modules and maps; no global stable-map obstruction theory or virtual cycle is assumed.
-/
structure TwoTermModuleComplex (S : Type u) [CommRing S] where
  minusOne : ModuleCat.{u} S
  zero : ModuleCat.{u} S
  differential : minusOne →ₗ[S] zero

/-- An actual chain map, with its differential square required to commute.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Definitions 4.4 and 5.1; Mathlib Extension/Cotangent/Basic
[relation] actual_affine_obstruction_construction
[status] definition
[scope] Local affine algebra from actual modules and maps; no global stable-map obstruction theory or virtual cycle is assumed.
-/
structure TwoTermMap (E F : TwoTermModuleComplex S) where
  minusOne : E.minusOne →ₗ[S] F.minusOne
  zero : E.zero →ₗ[S] F.zero
  commutes : F.differential.comp minusOne = zero.comp E.differential

/-- The actual degree-minus-one cohomology module is a kernel.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Definitions 4.4 and 5.1; Mathlib Extension/Cotangent/Basic
[relation] actual_affine_obstruction_construction
[status] definition
[scope] Local affine algebra from actual modules and maps; no global stable-map obstruction theory or virtual cycle is assumed.
-/
abbrev minusOneCohomology (E : TwoTermModuleComplex S) := E.differential.ker

/-- The actual degree-zero cohomology module is a cokernel.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Definitions 4.4 and 5.1; Mathlib Extension/Cotangent/Basic
[relation] actual_affine_obstruction_construction
[status] definition
[scope] Local affine algebra from actual modules and maps; no global stable-map obstruction theory or virtual cycle is assumed.
-/
abbrev zeroCohomology (E : TwoTermModuleComplex S) := E.zero ⧸ E.differential.range

/-- The actual map on degree-minus-one cohomology.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Definitions 4.4 and 5.1; Mathlib Extension/Cotangent/Basic
[relation] actual_affine_obstruction_construction
[status] proved construction
[scope] Local affine algebra from actual modules and maps; no global stable-map obstruction theory or virtual cycle is assumed.
-/
def minusOneCohomologyMap {E F : TwoTermModuleComplex S} (f : TwoTermMap E F) :
    minusOneCohomology E →ₗ[S] minusOneCohomology F where
  toFun x := ⟨f.minusOne x, by
    have h := congrArg (fun g : E.minusOne →ₗ[S] F.zero => g x.val) f.commutes
    change F.differential (f.minusOne x.val) = 0
    have hx : E.differential x.val = 0 := x.property
    simpa only [LinearMap.comp_apply, hx, map_zero] using h⟩
  map_add' x y := Subtype.ext (f.minusOne.map_add x.val y.val)
  map_smul' a x := Subtype.ext (f.minusOne.map_smul a x.val)

/-- The actual induced map on the degree-zero quotient.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Definitions 4.4 and 5.1; Mathlib Extension/Cotangent/Basic
[relation] actual_affine_obstruction_construction
[status] proved construction
[scope] Local affine algebra from actual modules and maps; no global stable-map obstruction theory or virtual cycle is assumed.
-/
def zeroCohomologyMap {E F : TwoTermModuleComplex S} (f : TwoTermMap E F) :
    zeroCohomology E →ₗ[S] zeroCohomology F :=
  E.differential.range.mapQ F.differential.range f.zero (by
    rintro x ⟨y, rfl⟩
    exact ⟨f.minusOne y, congrArg (fun g : E.minusOne →ₗ[S] F.zero => g y) f.commutes⟩)

/-- Perfect amplitude [-1,0] for this displayed two-term model.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Definitions 4.4 and 5.1; Mathlib Extension/Cotangent/Basic
[relation] actual_affine_obstruction_construction
[status] definition
[scope] Local affine algebra from actual modules and maps; no global stable-map obstruction theory or virtual cycle is assumed.
-/
def IsTwoTermPerfect (E : TwoTermModuleComplex S) : Prop :=
  Module.Finite S E.minusOne ∧ Module.Projective S E.minusOne ∧
  Module.Finite S E.zero ∧ Module.Projective S E.zero

/-- The exact obstruction-theory cohomology condition for an actual map.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Definitions 4.4 and 5.1; Mathlib Extension/Cotangent/Basic
[relation] actual_affine_obstruction_construction
[status] definition
[scope] Local affine algebra from actual modules and maps; no global stable-map obstruction theory or virtual cycle is assumed.
-/
def IsObstructionMap {E F : TwoTermModuleComplex S} (f : TwoTermMap E F) : Prop :=
  Function.Bijective (zeroCohomologyMap f) ∧
  Function.Surjective (minusOneCohomologyMap f)

/-- The actual naive cotangent complex of a finite polynomial presentation.
[source] BehrendFantechi1997; Mathlib401d
[locator] Mathlib Algebra.Extension.cotangentComplex; Behrend--Fantechi 1997 Section 3
[relation] actual_affine_obstruction_construction
[status] definition
[scope] Local affine algebra from actual modules and maps; no global stable-map obstruction theory or virtual cycle is assumed.
-/
def polynomialCotangentModel {n : ℕ} (P : Algebra.Generators R S (Fin n)) :
    TwoTermModuleComplex S where
  minusOne := ModuleCat.of S P.toExtension.Cotangent
  zero := ModuleCat.of S P.toExtension.CotangentSpace
  differential := P.toExtension.cotangentComplex

/-- The exact sequence already constructed and proved in the pinned Mathlib.
[source] BehrendFantechi1997; Mathlib401d
[locator] Mathlib exact_cotangentComplex_toKaehler and toKaehler_surjective
[relation] actual_affine_obstruction_construction
[status] statement; proposition defined, no proof supplied.
[scope] Local affine algebra from actual modules and maps; no global stable-map obstruction theory or virtual cycle is assumed.
-/
def polynomialCotangentExactStatement {n : ℕ}
    (P : Algebra.Generators R S (Fin n)) : Prop :=
  Function.Exact P.toExtension.cotangentComplex P.toExtension.toKaehler ∧
  Function.Surjective P.toExtension.toKaehler

/-- The actual map from the cotangent-model cokernel to Kahler differentials.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Definitions 4.4 and 5.1; Mathlib Extension/Cotangent/Basic
[relation] actual_affine_obstruction_construction
[status] proved construction
[scope] Local affine algebra from actual modules and maps; no global stable-map obstruction theory or virtual cycle is assumed.
-/
def cotangentZeroToDifferentials {n : ℕ} (P : Algebra.Generators R S (Fin n)) :
    zeroCohomology (polynomialCotangentModel P) →ₗ[S] Ω[S⁄R] :=
  P.toExtension.cotangentComplex.range.liftQ P.toExtension.toKaehler (by
    rintro x ⟨y, rfl⟩
    exact (P.toExtension.exact_cotangentComplex_toKaehler _).mpr ⟨y, rfl⟩)

/-- The comparison map is an isomorphism, not an arbitrary chosen identification.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Definitions 4.4 and 5.1; Mathlib Extension/Cotangent/Basic
[relation] actual_affine_obstruction_construction
[status] statement; proposition defined, no proof supplied.
[scope] Local affine algebra from actual modules and maps; no global stable-map obstruction theory or virtual cycle is assumed.
-/
def cotangentZeroComparisonStatement {n : ℕ} (P : Algebra.Generators R S (Fin n)) : Prop :=
  Function.Bijective (cotangentZeroToDifferentials P)

/-- The actual comparison isomorphism after the precise bijectivity theorem.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Definitions 4.4 and 5.1; Mathlib Extension/Cotangent/Basic
[relation] actual_affine_obstruction_construction
[status] definition
[scope] Local affine algebra from actual modules and maps; no global stable-map obstruction theory or virtual cycle is assumed.
-/
def cotangentZeroEquiv {n : ℕ} (P : Algebra.Generators R S (Fin n))
    (h : cotangentZeroComparisonStatement P) :
    zeroCohomology (polynomialCotangentModel P) ≃ₗ[S] Ω[S⁄R] :=
  LinearEquiv.ofBijective (cotangentZeroToDifferentials P) h

/-- A local perfect obstruction datum targeting the actual presentation complex.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Definitions 4.4 and 5.1; Mathlib Extension/Cotangent/Basic
[relation] actual_affine_obstruction_construction
[status] definition
[scope] This supplies an actual finite-projective complex and actual chain map, not a numerical invariant or an abstract truth certificate. Global derived and descent comparisons remain explicit omissions.
-/
structure AffineObstructionDatum {n : ℕ} (P : Algebra.Generators R S (Fin n)) where
  complex : TwoTermModuleComplex S
  toCotangent : TwoTermMap complex (polynomialCotangentModel P)
  perfect : IsTwoTermPerfect complex
  obstruction_condition : IsObstructionMap toCotangent

/-- The identity chain map of an actual two-term complex.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Definitions 4.4 and 5.1; Mathlib Extension/Cotangent/Basic
[relation] actual_affine_obstruction_construction
[status] proved construction
[scope] Local affine algebra from actual modules and maps; no global stable-map obstruction theory or virtual cycle is assumed.
-/
def twoTermIdentity (E : TwoTermModuleComplex S) : TwoTermMap E E where
  minusOne := LinearMap.id
  zero := LinearMap.id
  commutes := by simp

/-- The actual dual differential whose cokernel is the local obstruction module.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Definitions 4.4 and 5.1; Mathlib Extension/Cotangent/Basic
[relation] actual_affine_obstruction_construction
[status] definition
[scope] Local affine algebra from actual modules and maps; no global stable-map obstruction theory or virtual cycle is assumed.
-/
def dualDifferential (E : TwoTermModuleComplex S) :
    Module.Dual S E.zero →ₗ[S] Module.Dual S E.minusOne := E.differential.dualMap

/-- The actual degree-zero cohomology kernel of the dual two-term model.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Definitions 4.4 and 5.1; Mathlib Extension/Cotangent/Basic
[relation] actual_affine_obstruction_construction
[status] definition
[scope] Local affine algebra from actual modules and maps; no global stable-map obstruction theory or virtual cycle is assumed.
-/
abbrev dualDegreeZeroCohomology (E : TwoTermModuleComplex S) :=
  (dualDifferential E).ker

/-- The actual obstruction module of the dual two-term model.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Definitions 4.4 and 5.1; Mathlib Extension/Cotangent/Basic
[relation] actual_affine_obstruction_construction
[status] definition
[scope] Local affine algebra from actual modules and maps; no global stable-map obstruction theory or virtual cycle is assumed.
-/
abbrev dualDegreeOneCohomology (E : TwoTermModuleComplex S) :=
  Module.Dual S E.minusOne ⧸ (dualDifferential E).range

/-- The degree-one obstruction module for the specified local datum.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Definitions 4.4 and 5.1; Mathlib Extension/Cotangent/Basic
[relation] actual_affine_obstruction_construction
[status] definition
[scope] Local affine algebra from actual modules and maps; no global stable-map obstruction theory or virtual cycle is assumed.
-/
abbrev affineObstructionModule {n : ℕ} {P : Algebra.Generators R S (Fin n)}
    (D : AffineObstructionDatum P) := dualDegreeOneCohomology D.complex

/-- The precise identity-map obstruction condition, with no auxiliary oracle.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Definitions 4.4 and 5.1; Mathlib Extension/Cotangent/Basic
[relation] actual_affine_obstruction_construction
[status] statement; proposition defined, no proof supplied.
[scope] Local affine algebra from actual modules and maps; no global stable-map obstruction theory or virtual cycle is assumed.
-/
def identityObstructionMapStatement (E : TwoTermModuleComplex S) : Prop :=
  IsObstructionMap (twoTermIdentity E)

/-- On a polynomial presentation with projective conormal, the actual cotangent model is perfect.
[source] BehrendFantechi1997; Mathlib401d
[locator] Mathlib Algebra.Generators.cotangentSpaceBasis; Behrend--Fantechi 1997 Definition 5.1
[relation] actual_affine_obstruction_construction
[status] statement; proposition defined, no proof supplied.
[scope] Local affine algebra from actual modules and maps; no global stable-map obstruction theory or virtual cycle is assumed.
-/
def projectiveConormalPerfectStatement {n : ℕ} (P : Algebra.Generators R S (Fin n))
    [Module.Finite S P.toExtension.Cotangent]
    [Module.Projective S P.toExtension.Cotangent] : Prop :=
  IsTwoTermPerfect (polynomialCotangentModel P)

/-- The actual presentation-independent first cotangent homology comparison.
[source] BehrendFantechi1997; Mathlib401d
[locator] Mathlib Algebra.Generators.equivH1Cotangent
[relation] actual_affine_obstruction_construction
[status] proved construction reused from pinned Mathlib
[scope] The actual kernel is identified with Mathlib's canonical first cotangent homology. No full cotangent complex or global stack is asserted.
-/
def cotangentMinusOneEquiv {n : ℕ} (P : Algebra.Generators R S (Fin n)) :
    minusOneCohomology (polynomialCotangentModel P) ≃ₗ[S] Algebra.H1Cotangent R S :=
  P.equivH1Cotangent

/-- The displayed obstruction map induces the actual required isomorphism on H^0.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Definition 4.4
[relation] actual_affine_obstruction_construction
[status] definition
[scope] Constructed from the actual cokernel map and the precise bijectivity condition of the local datum.
-/
def obstructionZeroEquiv {n : ℕ} {P : Algebra.Generators R S (Fin n)}
    (D : AffineObstructionDatum P) :
    zeroCohomology D.complex ≃ₗ[S] zeroCohomology (polynomialCotangentModel P) :=
  LinearEquiv.ofBijective (zeroCohomologyMap D.toCotangent) D.obstruction_condition.1

end Toric.PrzyjalkowskiAffineObstructionStatements
