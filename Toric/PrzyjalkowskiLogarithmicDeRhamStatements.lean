module
public import Toric.PrzyjalkowskiLogarithmicFormsStatements
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Homology.HomologicalComplex

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

/-!
# Explicit differential and logarithmic de Rham complexes

This module does not take a differential operator as unexplained data.  It
constructs the rational exterior derivative from symbols a0 da1 ... daq:
the symbol evaluation and its prescribed derivative are actual C-linear maps.
Surjectivity and compatibility with the kernel are named mathematical targets.
Given proofs of exactly these targets, the quotient universal property defines
the actual derivative.  Square-zero and preservation of logarithmic/adapted
germs are separate targets.  They give actual cochain complexes of sheaves of
abelian groups; the exterior derivative is never incorrectly declared O-linear.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Toric.PrzyjalkowskiLogarithmicDeRhamStatements

open PrzyjalkowskiLogarithmicFormsStatements
attribute [local instance] IsScalarTower.of_compHom SMulCommClass.of_commMonoid
variable {X : Scheme.{0}} [IsIntegral X] (s : X ⟶ Spec (CommRingCat.of ℂ))

/--
[source] Mathlib401d
[locator] Module.compHom; functionFieldComplexMap
[relation] Actual C-module structure on rational forms through the coefficient map.
[status] definition
[scope] This scalar structure is used for the exterior derivative, which is only C-linear.
-/
instance rationalFormsComplexModule (q : ℕ) : Module ℂ (GlobalRationalForms s q) :=
  Module.compHom (GlobalRationalForms s q) (functionFieldComplexMap s)

/--
[source] Deligne1971; Mathlib401d
[locator] Section 3.1, de Rham differential; Finsupp
[relation] The actual free C-module on symbols a0 da1 wedge ... wedge daq.
[status] definition
[scope] Every coefficient and differential entry belongs to the actual function field.
-/
abbrev RationalFormPresentation (q : ℕ) := (Fin (q + 1) → X.functionField) →₀ ℂ

/--
[source] Deligne1971; Mathlib401d
[locator] Section 3.1; KaehlerDifferential.D and exteriorPower.ιMulti
[relation] Evaluation of a differential-form symbol in the actual exterior power.
[status] definition
[scope] The first entry is the function-field coefficient.
-/
def rationalFormSymbol (q : ℕ) (a : Fin (q + 1) → X.functionField) : GlobalRationalForms s q := by
  letI := functionFieldComplexAlgebra s
  exact a 0 • exteriorPower.ιMulti X.functionField q
    (fun i => KaehlerDifferential.D ℂ X.functionField (a i.succ))

/--
[source] Deligne1971; Mathlib401d
[locator] Section 3.1; KaehlerDifferential.D and exteriorPower.ιMulti
[relation] Prescribed exterior derivative da0 wedge ... wedge daq of a symbol.
[status] definition
[scope] This is the standard de Rham formula, not a chosen operator.
-/
def rationalFormSymbolDerivative (q : ℕ) (a : Fin (q + 1) → X.functionField) :
    GlobalRationalForms s (q + 1) := by
  letI := functionFieldComplexAlgebra s
  exact exteriorPower.ιMulti X.functionField (q + 1)
    (fun i => KaehlerDifferential.D ℂ X.functionField (a i))

/--
[source] Mathlib401d; Deligne1971
[locator] Finsupp.linearCombination; Section 3.1
[relation] Actual C-linear evaluation of finite differential-form presentations.
[status] definition
[scope] Surjectivity is a separate named target.
-/
def rationalPresentationEvaluation (q : ℕ) :
    RationalFormPresentation (X := X) q →ₗ[ℂ] GlobalRationalForms s q :=
  Finsupp.linearCombination ℂ (rationalFormSymbol s q)

/--
[source] Mathlib401d; Deligne1971
[locator] Finsupp.linearCombination; Section 3.1
[relation] Actual C-linear derivative of finite differential-form presentations.
[status] definition
[scope] Descent through the evaluation kernel is not assumed here.
-/
def rationalPresentationDerivative (q : ℕ) :
    RationalFormPresentation (X := X) q →ₗ[ℂ] GlobalRationalForms s (q + 1) :=
  Finsupp.linearCombination ℂ (rationalFormSymbolDerivative s q)

/--
[source] Mathlib401d
[locator] KaehlerDifferential.span_range_derivation; exteriorPower.ιMulti_span
[relation] Actual symbols span every rational exterior form.
[status] statement
[scope] Needed to identify the presentation quotient with the already constructed exterior power.
-/
def rationalPresentationSpanningStatement (q : ℕ) : Prop :=
  Function.Surjective (rationalPresentationEvaluation s q)

/--
[source] Deligne1971
[locator] Section 3.1, exterior differentiation; ordinary de Rham relations
[relation] The prescribed symbol derivative annihilates all relations among actual q-forms.
[status] statement
[scope] This is the exact well-definedness theorem required by the quotient construction.
-/
def rationalDerivativeRelationsStatement (q : ℕ) : Prop :=
  LinearMap.ker (rationalPresentationEvaluation s q) ≤
    LinearMap.ker (rationalPresentationDerivative s q)

/--
[source] Deligne1971; Mathlib401d
[locator] Section 3.1; Submodule.liftQ; LinearMap.quotKerEquivOfSurjective
[relation] Actual rational exterior derivative descended from the explicit symbol formula.
[status] definition
[scope] Conditional only on the two precisely named presentation theorems; C-linear, not O-linear.
-/
def rationalDeRhamDifferential (q : ℕ)
    (hspan : rationalPresentationSpanningStatement s q)
    (hrel : rationalDerivativeRelationsStatement s q) :
    GlobalRationalForms s q →ₗ[ℂ] GlobalRationalForms s (q + 1) :=
  ((LinearMap.ker (rationalPresentationEvaluation s q)).liftQ
    (rationalPresentationDerivative s q) hrel).comp
      ((rationalPresentationEvaluation s q).quotKerEquivOfSurjective hspan).symm.toLinearMap

/--
[source] Deligne1971
[locator] Section 3.1, ordinary de Rham formula
[relation] The descended derivative has the prescribed value on every actual symbol.
[status] statement
[scope] Characterizes the constructed map, not merely existence of some differential.
-/
def rationalDeRhamSymbolStatement (q : ℕ)
    (hspan : rationalPresentationSpanningStatement s q)
    (hrel : rationalDerivativeRelationsStatement s q) : Prop :=
  ∀ a, rationalDeRhamDifferential s q hspan hrel (rationalFormSymbol s q a) =
    rationalFormSymbolDerivative s q a

/--
[source] Deligne1971
[locator] Section 3.1, de Rham complex
[relation] Square-zero property of the actual descended derivative.
[status] statement
[scope] Proof obligations in every degree remain explicit.
-/
def rationalDeRhamSquaredZeroStatement
    (hspan : ∀ q, rationalPresentationSpanningStatement s q)
    (hrel : ∀ q, rationalDerivativeRelationsStatement s q) (q : ℕ) : Prop :=
  (rationalDeRhamDifferential s (q + 1) (hspan (q + 1)) (hrel (q + 1))).comp
    (rationalDeRhamDifferential s q (hspan q) (hrel q)) = 0

/--
[source] Deligne1971
[locator] Proposition 3.1.3, logarithmic de Rham subcomplex
[relation] Exterior differentiation preserves the actual logarithmic germ modules.
[status] statement
[scope] An explicit closure theorem used by the sheaf differential constructor.
-/
def logarithmicDerivativeClosureStatement (I : X.IdealSheafData) (q : ℕ)
    (hspan : rationalPresentationSpanningStatement s q)
    (hrel : rationalDerivativeRelationsStatement s q) : Prop :=
  ∀ x : X, ∀ a ∈ logarithmicFormsAt s I q x,
    rationalDeRhamDifferential s q hspan hrel a ∈ logarithmicFormsAt s I (q + 1) x

/--
[source] Przyjalkowski2018v2; KKP2017
[locator] VI.1.1 and Definition 6.5; Definition 2.11 and Lemma 2.12
[relation] Exterior differentiation preserves the actual adapted logarithmic germ modules.
[status] statement
[scope] Records precisely the subcomplex assertion used in the article.
-/
def adaptedDerivativeClosureStatement (I : X.IdealSheafData) (f : X.functionField) (q : ℕ)
    (hspan : rationalPresentationSpanningStatement s q)
    (hrel : rationalDerivativeRelationsStatement s q) : Prop :=
  ∀ x : X, ∀ a ∈ adaptedLogarithmicFormsAt s I f q x,
    rationalDeRhamDifferential s q hspan hrel a ∈ adaptedLogarithmicFormsAt s I f (q + 1) x

/--
[source] Mathlib401d
[locator] SheafOfModules.toSheaf
[relation] The actual underlying additive sheaf of admissible rational forms.
[status] definition
[scope] Necessary because exterior differentiation does not respect arbitrary O_X scalars.
-/
def admissibleAdditiveSheaf (q : ℕ)
    (L : ∀ x : X, Submodule (X.presheaf.stalk x) (GlobalRationalForms s q)) :=
  (SheafOfModules.toSheaf X.ringCatSheaf).obj (admissibleRationalSheaf s q L)

/--
[source] Mathlib401d
[locator] Sheaf.Hom; AddCommGrpCat.ofHom
[relation] Actual additive sheaf map induced by a rational-form homomorphism preserving the germ conditions.
[status] definition
[scope] Its naturality follows from pointwise restriction.
-/
def admissibleAdditiveMap (q r : ℕ)
    {L : ∀ x : X, Submodule (X.presheaf.stalk x) (GlobalRationalForms s q)}
    {M : ∀ x : X, Submodule (X.presheaf.stalk x) (GlobalRationalForms s r)}
    (d : GlobalRationalForms s q →+ GlobalRationalForms s r)
    (h : ∀ x, ∀ a ∈ L x, d a ∈ M x) :
    admissibleAdditiveSheaf s q L ⟶ admissibleAdditiveSheaf s r M where
  hom.app U := AddCommGrpCat.ofHom {
    toFun := fun f => ⟨fun x => d (f.val x),
      ⟨fun x y => congrArg d (f.property.1 x y), fun x => h x.val (f.val x) (f.property.2 x)⟩⟩
    map_zero' := by apply Subtype.ext; funext x; exact d.map_zero
    map_add' := by intro f g; apply Subtype.ext; funext x; exact d.map_add _ _ }
  hom.naturality := by intros; ext f; rfl

/--
[source] Deligne1971; Mathlib401d
[locator] Section 3.1; admissibleAdditiveMap
[relation] Actual logarithmic sheaf differential obtained from the constructed rational derivative.
[status] definition
[scope] The required closure theorem is explicitly named.
-/
def globalLogDifferential (I : X.IdealSheafData) (q : ℕ)
    (hspan : rationalPresentationSpanningStatement s q)
    (hrel : rationalDerivativeRelationsStatement s q)
    (hc : logarithmicDerivativeClosureStatement s I q hspan hrel) :
    admissibleAdditiveSheaf s q (logarithmicFormsAt s I q) ⟶
      admissibleAdditiveSheaf s (q + 1) (logarithmicFormsAt s I (q + 1)) :=
  admissibleAdditiveMap s q (q + 1) (rationalDeRhamDifferential s q hspan hrel).toAddMonoidHom hc

/--
[source] Przyjalkowski2018v2; KKP2017
[locator] Definition 6.5; Definition 2.11
[relation] Actual f-adapted logarithmic sheaf differential.
[status] definition
[scope] This is an additive sheaf morphism, with C-linear rational model.
-/
def globalAdaptedDifferential (I : X.IdealSheafData) (f : X.functionField) (q : ℕ)
    (hspan : rationalPresentationSpanningStatement s q)
    (hrel : rationalDerivativeRelationsStatement s q)
    (hc : adaptedDerivativeClosureStatement s I f q hspan hrel) :
    admissibleAdditiveSheaf s q (adaptedLogarithmicFormsAt s I f q) ⟶
      admissibleAdditiveSheaf s (q + 1) (adaptedLogarithmicFormsAt s I f (q + 1)) :=
  admissibleAdditiveMap s q (q + 1) (rationalDeRhamDifferential s q hspan hrel).toAddMonoidHom hc

/--
[source] Deligne1971
[locator] Section 3.1, logarithmic de Rham complex
[relation] Square-zero property for the actual logarithmic sheaf differentials.
[status] statement
[scope] Explicit well-definedness target for the following cochain-complex constructor.
-/
def globalLogDifferentialSquaredZeroStatement (I : X.IdealSheafData)
    (hspan : ∀ q, rationalPresentationSpanningStatement s q)
    (hrel : ∀ q, rationalDerivativeRelationsStatement s q)
    (hc : ∀ q, logarithmicDerivativeClosureStatement s I q (hspan q) (hrel q)) : Prop :=
  ∀ q, globalLogDifferential s I q (hspan q) (hrel q) (hc q) ≫
    globalLogDifferential s I (q + 1) (hspan (q + 1)) (hrel (q + 1)) (hc (q + 1)) = 0

/--
[source] Przyjalkowski2018v2; KKP2017
[locator] VI.1.1, subcomplex before Definition 6.5; Definition 2.11
[relation] Square-zero property for the actual adapted sheaf differentials.
[status] statement
[scope] Explicit target for the actual adapted cochain complex.
-/
def globalAdaptedDifferentialSquaredZeroStatement (I : X.IdealSheafData) (f : X.functionField)
    (hspan : ∀ q, rationalPresentationSpanningStatement s q)
    (hrel : ∀ q, rationalDerivativeRelationsStatement s q)
    (hc : ∀ q, adaptedDerivativeClosureStatement s I f q (hspan q) (hrel q)) : Prop :=
  ∀ q, globalAdaptedDifferential s I f q (hspan q) (hrel q) (hc q) ≫
    globalAdaptedDifferential s I f (q + 1) (hspan (q + 1)) (hrel (q + 1)) (hc (q + 1)) = 0

/--
[source] Deligne1971; Mathlib401d
[locator] Section 3.1; CochainComplex.of
[relation] Actual logarithmic de Rham cochain complex of additive sheaves.
[status] definition
[scope] Every required construction theorem is an explicit named proof parameter.
-/
def globalLogDeRhamComplex (I : X.IdealSheafData)
    (hspan : ∀ q, rationalPresentationSpanningStatement s q)
    (hrel : ∀ q, rationalDerivativeRelationsStatement s q)
    (hc : ∀ q, logarithmicDerivativeClosureStatement s I q (hspan q) (hrel q))
    (hsq : globalLogDifferentialSquaredZeroStatement s I hspan hrel hc) :=
  CochainComplex.of (fun q => admissibleAdditiveSheaf s q (logarithmicFormsAt s I q))
    (fun q => globalLogDifferential s I q (hspan q) (hrel q) (hc q)) hsq

/--
[source] Przyjalkowski2018v2; KKP2017; Mathlib401d
[locator] VI.1.1 and Definition 6.5; Definition 2.11; CochainComplex.of
[relation] Actual adapted logarithmic de Rham cochain complex of additive sheaves.
[status] definition
[scope] No differential or complex is an unexplained placeholder input.
-/
def globalAdaptedDeRhamComplex (I : X.IdealSheafData) (f : X.functionField)
    (hspan : ∀ q, rationalPresentationSpanningStatement s q)
    (hrel : ∀ q, rationalDerivativeRelationsStatement s q)
    (hc : ∀ q, adaptedDerivativeClosureStatement s I f q (hspan q) (hrel q))
    (hsq : globalAdaptedDifferentialSquaredZeroStatement s I f hspan hrel hc) :=
  CochainComplex.of (fun q => admissibleAdditiveSheaf s q (adaptedLogarithmicFormsAt s I f q))
    (fun q => globalAdaptedDifferential s I f q (hspan q) (hrel q) (hc q)) hsq

end Toric.PrzyjalkowskiLogarithmicDeRhamStatements
