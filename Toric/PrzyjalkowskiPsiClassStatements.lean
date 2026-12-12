module
public import Toric.PrzyjalkowskiStableMapFamilyStatements
public import Toric.PrzyjalkowskiLineBundleStatements

/-!
# Cotangent line bundles and codimension-one psi classes on actual families

For an actual stable-map family pi : C -> S with smooth marking sigma_i, the
cotangent line is the prescribed module sheaf sigma_i^* Omega_{C/S}. Its local
rank-one theorem, base-change isomorphism and Cartier representation are
explicit statement targets. The associated Weil class uses the actual
Cartier-to-Weil quotient map, not a supplied value for a psi class.

These are test-family objects. Descent to a Deligne--Mumford moduli stack,
operational Chow classes, their products and the virtual fundamental cycle
remain distinct prerequisites for the numerical Gromov--Witten invariant.
-/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Toric.PrzyjalkowskiPsiClassStatements
open PrzyjalkowskiStableMapStatements PrzyjalkowskiStableMapFamilyStatements
open PrzyjalkowskiLineBundleStatements
open CartierDivisorStatements CartierSheafStatements DivisorClassStatements
open PrincipalDivisorStatements

variable {X : Scheme.{0}} {sX : X ⟶ complexBase} {n : ℕ}

/-- The exact rank-one assertion for the prescribed cotangent sheaf.
[source] Przyjalkowski2018v2; FultonPandharipande1997; Stacks01CR; Mathlib401d
[locator] Definition 2.2; cotangent line at the i-th marking
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Actual module sheaf on an actual family base; stack descent is separate.
-/
def familyPsiRankOneStatement (F : MarkedMapFamily sX n) (_hF : IsStableMapFamily F)
    (i : Fin n) : Prop :=
  IsLocallyRankOne F.base (familyCotangentSheaf F i)

/-- The actual cotangent line bundle after its precise rank-one theorem.
[source] Przyjalkowski2018v2; FultonPandharipande1997; Stacks01CR; Mathlib401d
[locator] Definition 2.2; L_i = sigma_i^* Omega_{C/S}
[relation] actual_geometric_construction
[status] definition
[scope] The proof parameter verifies the computed sheaf; it does not supply a replacement line bundle.
-/
def familyPsiLineBundle (F : MarkedMapFamily sX n) (i : Fin n)
    (h : IsLocallyRankOne F.base (familyCotangentSheaf F i)) : LineBundle F.base :=
  ⟨familyCotangentSheaf F i, h⟩

/-- The actual isomorphism class of the cotangent line bundle.
[source] Przyjalkowski2018v2; FultonPandharipande1997; Stacks01CR; Mathlib401d
[locator] Definition 2.2; underlying Picard class set of the base
[relation] actual_geometric_construction
[status] definition
[scope] This is a line-bundle class, before passing to any Chern class or Chow group.
-/
def familyPsiLineBundleClass (F : MarkedMapFamily sX n) (i : Fin n)
    (h : IsLocallyRankOne F.base (familyCotangentSheaf F i)) : LineBundleClasses F.base :=
  lineBundleClass F.base (familyPsiLineBundle F i h)

/-- The rank proof does not alter the prescribed line-bundle class.
[source] Przyjalkowski2018v2; Stacks01CR; Mathlib401d
[locator] Definition 2.2; quotient by actual sheaf isomorphisms
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Proof independence for the fixed actual cotangent sheaf.
-/
def familyPsiLineBundleProofIndependentStatement (F : MarkedMapFamily sX n) (i : Fin n)
    (h₁ h₂ : IsLocallyRankOne F.base (familyCotangentSheaf F i)) : Prop :=
  familyPsiLineBundleClass F i h₁ = familyPsiLineBundleClass F i h₂

/-- The actual cotangent sheaves agree under arbitrary base change.
[source] Przyjalkowski2018v2; FultonPandharipande1997; Mathlib401d
[locator] Definition 2.2; base change for relative differentials along smooth markings
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] The conclusion is an isomorphism of constructed module sheaves, not a numerical compatibility certificate.
-/
def familyPsiBaseChangeIsoStatement (F : MarkedMapFamily sX n) (_hF : IsStableMapFamily F)
    (i : Fin n) {T : Scheme.{0}} (a : T ⟶ F.base) : Prop :=
  Nonempty ((Scheme.Modules.pullback a).obj (familyCotangentSheaf F i) ≅
    familyCotangentSheaf (baseChangeFamily F a) i)

/-- Base change acts on the actual line-bundle isomorphism classes.
[source] Przyjalkowski2018v2; FultonPandharipande1997; Stacks01CR; Mathlib401d
[locator] Definition 2.2; cartesian compatibility of the cotangent line
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Both line bundles are constructed by actual pullback; their rank proofs are explicit.
-/
def familyPsiBaseChangeClassStatement (F : MarkedMapFamily sX n) (_hF : IsStableMapFamily F)
    (i : Fin n) {T : Scheme.{0}} (a : T ⟶ F.base)
    (hF : IsLocallyRankOne F.base (familyCotangentSheaf F i))
    (hT : IsLocallyRankOne T (familyCotangentSheaf (baseChangeFamily F a) i))
    (hPull : lineBundlePullbackRankOneStatement a (familyPsiLineBundle F i hF)) : Prop :=
  lineBundleClass T (lineBundlePullback a (familyPsiLineBundle F i hF) hPull) =
    familyPsiLineBundleClass (baseChangeFamily F a) i hT

/-- The cotangent line has an actual Cartier-divisor representative on an integral base.
[source] Przyjalkowski2018v2; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Definition 2.2; Stacks 02OZ, regular meromorphic sections of invertible sheaves
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] The representative must have an actual O(D) sheaf isomorphic to the prescribed cotangent line.
-/
def familyPsiCartierRepresentationStatement (F : MarkedMapFamily sX n) [IsIntegral F.base]
    (i : Fin n) (h : IsLocallyRankOne F.base (familyCotangentSheaf F i)) : Prop :=
  lineBundleCartierRepresentationStatement F.base (familyPsiLineBundle F i h)

/-- An actual Cartier representative of the specified cotangent line.
[source] Przyjalkowski2018v2; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Definition 2.2; Cartier representation of the cotangent line
[relation] actual_geometric_construction
[status] definition
[scope] Choice is restricted to the exact geometric representation theorem, not an arbitrary divisor or cycle.
-/
def familyPsiCartierRepresentative (F : MarkedMapFamily sX n) [IsIntegral F.base]
    (i : Fin n) (h : IsLocallyRankOne F.base (familyCotangentSheaf F i))
    (hRep : familyPsiCartierRepresentationStatement F i h) : CartierDivisor F.base :=
  lineBundleCartierRepresentative F.base (familyPsiLineBundle F i h) hRep

/-- The selected divisor represents the actual cotangent sheaf.
[source] Przyjalkowski2018v2; Stacks01CR; Stacks02AR; Mathlib401d
[locator] Definition 2.2; actual O(D) comparison
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] An isomorphism of module sheaves, before any quotient or numerical integration.
-/
def familyPsiCartierRepresentativeCorrectStatement (F : MarkedMapFamily sX n)
    [IsIntegral F.base] (i : Fin n)
    (h : IsLocallyRankOne F.base (familyCotangentSheaf F i))
    (hRep : familyPsiCartierRepresentationStatement F i h) : Prop :=
  Nonempty (cartierSheaf F.base (familyPsiCartierRepresentative F i h hRep) ≅
    familyCotangentSheaf F i)

/-- The actual first Chern class of the cotangent line in the Weil class group.
[source] Przyjalkowski2018v2; Stacks02AR; Mathlib401d
[locator] Definition 2.2; psi_i = c_1(L_i), codimension-one test-family realization
[relation] actual_geometric_construction
[status] definition
[scope] Defined on an integral locally Noetherian scheme base. No global stack Chow class or power of psi is asserted.
-/
def familyPsiWeilClass (F : MarkedMapFamily sX n) [IsIntegral F.base]
    [IsLocallyNoetherian F.base]
    (hLF : ∀ f : F.base.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (i : Fin n) (h : IsLocallyRankOne F.base (familyCotangentSheaf F i))
    (hRep : familyPsiCartierRepresentationStatement F i h) : WeilClassGroup F.base hLF :=
  firstChernWeilClass F.base hLF (familyPsiLineBundle F i h) hRep

/-- Every actual Cartier representative computes the same cotangent Chern class.
[source] Przyjalkowski2018v2; Stacks02AR; Mathlib401d
[locator] Definition 2.2; independence of the rational section defining c_1
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] This is the genuine divisor-choice independence target, stronger than proof irrelevance.
-/
def familyPsiWeilClassFormulaStatement (F : MarkedMapFamily sX n) [IsIntegral F.base]
    [IsLocallyNoetherian F.base]
    (hLF : ∀ f : F.base.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (i : Fin n) (h : IsLocallyRankOne F.base (familyCotangentSheaf F i))
    (hRep : familyPsiCartierRepresentationStatement F i h) (D : CartierDivisor F.base)
    (_e : Nonempty (cartierSheaf F.base D ≅ familyCotangentSheaf F i)) : Prop :=
  familyPsiWeilClass F hLF i h hRep = cartierToWeilClass F.base hLF D

end Toric.PrzyjalkowskiPsiClassStatements
