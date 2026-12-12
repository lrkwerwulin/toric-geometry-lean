module
public import Toric.PrzyjalkowskiComplexPointsStatements
public import Toric.PrzyjalkowskiTameStatements
public import Toric.PrzyjalkowskiVanishingCyclesStatements

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

/-!
# Geometric realization of the vanishing-cycle spaces in Definition 6.12

The extension f:Z -> P1 does not define a complex-valued function on all of Z.
We first form the actual scheme-theoretic inverse image Z_fin of the finite
chart A1.  The actual tame open Y maps into Z_fin by the pullback universal
property.  Its map on the actual complex-point spaces supplies j in Rj_*Q.
The potential on Z_fin is the actual second pullback projection.

Thus the two hypercohomology constructions below use the actual algebraic
model, the actual analytic topology, the actual derived direct image, and the
actual nearby/specialization/cone construction.  Canonical mixed Hodge
filtrations on these spaces are still a separate geometric construction.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.PrzyjalkowskiGeometricVanishingStatements

open ProjectiveLineCoordinateStatements PrzyjalkowskiGeometryStatements
open PrzyjalkowskiLogCompactificationStatements PrzyjalkowskiTameStatements
open PrzyjalkowskiComplexPointsStatements PrzyjalkowskiVanishingCyclesStatements

variable {n : ℕ} {h₀ : chartPolynomialBijectiveStatement 0}
  {h₁ : chartPolynomialBijectiveStatement 1}

/--
[source] Przyjalkowski2018v2; Stacks01JO; Mathlib401d
[locator] Definition 6.12(ii); base change of f:Z to the finite chart of P1
[relation] The actual finite part of the tame compactification as a categorical pullback.
[status] definition
[scope] This is the ambient scheme on which the extended potential is complex-valued.
-/
def tameFinitePart (C : TameCompactification n h₀)
    (h₁ : chartPolynomialBijectiveStatement 1) : Scheme.{0} :=
  pullback C.extension (finiteChartInclusion h₁)

/--
[source] Przyjalkowski2018v2; Stacks01JO; Mathlib401d
[locator] Definition 6.12(ii), restriction of the compactified potential to the finite chart
[relation] Actual second projection from the base change to A1.
[status] definition
[scope] The domain is tameFinitePart, not all of the projective compactification.
-/
def tameFinitePotential (C : TameCompactification n h₀)
    (h₁ : chartPolynomialBijectiveStatement 1) : tameFinitePart C h₁ ⟶ affineLine ℂ :=
  pullback.snd C.extension (finiteChartInclusion h₁)

/--
[source] Mathlib401d
[locator] Structure map induced by the actual finite-chart projection
[relation] Actual complex structure map of the finite part.
[status] definition
[scope] By construction the finite potential is a morphism over C.
-/
def tameFiniteStructureMap (C : TameCompactification n h₀)
    (h₁ : chartPolynomialBijectiveStatement 1) :
    tameFinitePart C h₁ ⟶ Spec (CommRingCat.of ℂ) :=
  tameFinitePotential C h₁ ≫ affineLineStructureMap ℂ

/--
[source] Przyjalkowski2018v2; Stacks01JO; Mathlib401d
[locator] Definition 6.12(ii), inclusion Y into the finite part of Z
[relation] Actual pullback lift of the tame open immersion and the actual affine potential.
[status] definition
[scope] Its commutative square is the named tame-potential factorization theorem.
-/
def tameOpenIntoFinitePart (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) :
    (tameOpen C).toScheme ⟶ tameFinitePart C h₁ :=
  pullback.lift (tameOpen C).ι (tameOpenPotential C hp)
    (Classical.choose_spec hp.exists).symm

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definition 6.3(iv), compatibility of the finite coordinate with the C-structure
[relation] Actual proof that the chosen tame affine potential is over C.
[status] proved
[scope] Requires the named finite-chart structure-map theorem.
-/
theorem tameOpenPotentialOverComplex (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C)
    (hc : finiteChartStructureStatement h₁) :
    tameOpenPotential C hp ≫ affineLineStructureMap ℂ = tameOpenStructureMap C := by
  rw [← hc, ← Category.assoc]
  change (Classical.choose hp.exists ≫ finiteChartInclusion h₁) ≫
    projectiveLineStructureMap = _
  rw [Classical.choose_spec hp.exists, Category.assoc, C.overComplex]
  rfl

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definition 6.12(ii), the inclusion is over C
[relation] Actual coefficient compatibility of the constructed pullback lift.
[status] proved
[scope] Derived from the pullback projection equation and the actual potential's coefficient compatibility.
-/
theorem tameOpenIntoFinitePartOverComplex (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C)
    (hc : finiteChartStructureStatement h₁) :
    tameOpenIntoFinitePart C hp ≫ tameFiniteStructureMap C h₁ = tameOpenStructureMap C := by
  change pullback.lift _ _ _ ≫ (pullback.snd _ _ ≫ affineLineStructureMap ℂ) = _
  rw [← Category.assoc, pullback.lift_snd]
  exact tameOpenPotentialOverComplex C hp hc

/--
[source] Przyjalkowski2018v2; Stacks01JO; Mathlib401d
[locator] Definition 6.12(ii), open embedding j
[relation] The constructed lift into the finite part is an actual open immersion.
[status] statement
[scope] This is a geometric well-definedness target about the specified lift, not a supplied embedding.
-/
def tameOpenIntoFinitePartOpenImmersionStatement (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) : Prop :=
  IsOpenImmersion (tameOpenIntoFinitePart C hp)

/--
[source] Przyjalkowski2018v2; Serre1956; Mathlib401d
[locator] Definition 6.12, continuity obligations for the actual analytic diagram
[relation] Packages only proofs of the named chart and continuity statements for constructed maps.
[status] definition
[scope] No topological space, potential, inclusion map, or cohomology object is arbitrary input.
-/
structure TameComplexDiagram (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) where
  chartStructure : finiteChartStructureStatement h₁
  inclusionContinuous : complexPointMapContinuousStatement (tameOpenStructureMap C)
    (tameFiniteStructureMap C h₁) (tameOpenIntoFinitePart C hp)
    (tameOpenIntoFinitePartOverComplex C hp chartStructure)
  finitePotentialContinuous : complexPotentialContinuousStatement
    (tameFiniteStructureMap C h₁) (tameFinitePotential C h₁)
  openPotentialContinuous : complexPotentialContinuousStatement
    (tameOpenStructureMap C) (tameOpenPotential C hp)

/--
[source] Przyjalkowski2018v2; Serre1956; Mathlib401d
[locator] Definition 6.12; GAGA Section 2, number 5
[relation] Existence target for the precise continuity proofs of the constructed analytic diagram.
[status] statement
[scope] This does not postulate an independent analytification functor.
-/
def tameComplexDiagramExistsStatement (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) : Prop :=
  Nonempty (TameComplexDiagram C hp)

/--
[source] Przyjalkowski2018v2; Serre1956; Mathlib401d
[locator] Definition 6.12(ii), j on actual complex points
[relation] Actual continuous inclusion computed from the actual scheme-level pullback lift.
[status] definition
[scope] The continuity proof is supplied by the named diagram obligations.
-/
def tameComplexOpenInclusion (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) (D : TameComplexDiagram C hp) :
    complexPoints (tameOpenStructureMap C) ⟶ complexPoints (tameFiniteStructureMap C h₁) :=
  complexPointsMap (tameOpenStructureMap C) (tameFiniteStructureMap C h₁)
    (tameOpenIntoFinitePart C hp) (tameOpenIntoFinitePartOverComplex C hp D.chartStructure)
    D.inclusionContinuous

/--
[source] Przyjalkowski2018v2; Serre1956; Mathlib401d
[locator] Definition 6.12(ii), the finite part's complex-valued potential
[relation] Actual continuous evaluation of the finite-part potential.
[status] definition
[scope] The full compactification is not incorrectly treated as mapping to C.
-/
def tameComplexFinitePotential (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) (D : TameComplexDiagram C hp) :
    C(complexPoints (tameFiniteStructureMap C h₁), ℂ) :=
  ⟨complexPotentialValue (tameFiniteStructureMap C h₁) (tameFinitePotential C h₁),
    D.finitePotentialContinuous⟩

/--
[source] Przyjalkowski2018v2; Serre1956; Mathlib401d
[locator] Definition 6.12(i), the original LG potential on Y
[relation] Actual continuous evaluation of the actual tame-open affine potential.
[status] definition
[scope] It is the potential appearing in the constant-coefficient proper case.
-/
def tameComplexOpenPotential (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) (D : TameComplexDiagram C hp) :
    C(complexPoints (tameOpenStructureMap C), ℂ) :=
  ⟨complexPotentialValue (tameOpenStructureMap C) (tameOpenPotential C hp),
    D.openPotentialContinuous⟩

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Definition 6.12(ii), compatibility of w and its extension along j
[relation] The two actual continuous potentials commute with the actual open inclusion.
[status] statement
[scope] This checks the regular-function and spectrum conventions in the analytic realization.
-/
def tameComplexPotentialRestrictionStatement (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) (D : TameComplexDiagram C hp) : Prop :=
  (tameComplexFinitePotential C hp D).comp (tameComplexOpenInclusion C hp D).hom =
    tameComplexOpenPotential C hp D

/--
[source] Przyjalkowski2018v2; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12(i), the actual H^k(Y_lambda,phi_(w-lambda) Q_Y)
[relation] Constant-coefficient vanishing hypercohomology on actual complex points of the tame open.
[status] definition
[scope] This complex is defined generally; its use as case (i) of the paper requires properness of w.
-/
def geometricConstantVanishingSpace (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) (D : TameComplexDiagram C hp)
    (lam : ℂ) (k : ℤ) : ModuleCat.{0} ℚ :=
  properVanishingHypercohomology (complexPoints (tameOpenStructureMap C))
    (tameComplexOpenPotential C hp D) lam k

/--
[source] Przyjalkowski2018v2; KKP2017; GrossKatzarkovRuddat2017; Mathlib401d
[locator] Definition 6.12(ii); KKP Remark 3.5(ii), H^k(Z_lambda,phi_(f-lambda) Rj_* Q_Y)
[relation] Actual vanishing hypercohomology with derived-direct-image coefficients on the finite part.
[status] definition
[scope] Both Rj_* and the nearby/specialization/cone constructions use the actual constructed topological diagram.
-/
def geometricOpenVanishingSpace (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) (D : TameComplexDiagram C hp)
    (lam : ℂ) (k : ℤ) : ModuleCat.{0} ℚ :=
  openVanishingHypercohomology (complexPoints (tameFiniteStructureMap C h₁))
    (tameComplexFinitePotential C hp D) (tameComplexOpenInclusion C hp D) lam k

/--
[source] Przyjalkowski2018v2; Stacks01W0; Mathlib401d
[locator] Definition 6.12(i), equivalence of empty horizontal boundary and a proper potential
[relation] With no horizontal components, the actual tame-open potential is proper.
[status] statement
[scope] The horizontal boundary is the actual finite collection in the tame compactification.
-/
def emptyHorizontalProperPotentialStatement (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) (_hh : C.horizontal.count = 0) : Prop :=
  IsProper (tameOpenPotential C hp)

/--
[source] Przyjalkowski2018v2; Stacks01JO; Mathlib401d
[locator] Definition 6.12(i), absence of horizontal boundary
[relation] With no horizontal components, the actual map from Y to Z_fin is an isomorphism.
[status] statement
[scope] This is the precise scheme comparison needed to recover the proper formula from the general formula.
-/
def emptyHorizontalFinitePartIsoStatement (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) (_hh : C.horizontal.count = 0) : Prop :=
  IsIso (tameOpenIntoFinitePart C hp)

/--
[source] Przyjalkowski2018v2; KKP2017; Mathlib401d
[locator] Definition 6.12, agreement of cases (i) and (ii) in the absence of horizontal boundary
[relation] Actual constant-coefficient and derived-direct-image vanishing spaces are isomorphic.
[status] statement
[scope] This asserts a comparison of actual objects; mixed Hodge compatibility requires a further geometric realization theorem.
-/
def properGeneralVanishingComparisonStatement (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) (D : TameComplexDiagram C hp)
    (_hh : C.horizontal.count = 0) (lam : ℂ) (k : ℤ) : Prop :=
  Nonempty (geometricConstantVanishingSpace C hp D lam k ≅ geometricOpenVanishingSpace C hp D lam k)

/--
[source] Przyjalkowski2018v2; KKP2017; Mathlib401d
[locator] Definition 6.12(ii), constructibility and finite-dimensional hypercohomology
[relation] Finite-dimensionality target for the actual geometric vanishing-cycle space.
[status] statement
[scope] The derived coefficients are Rj_*Q on the actual finite chart of the projective compactification.
-/
def geometricOpenVanishingFiniteStatement (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) (D : TameComplexDiagram C hp)
    (lam : ℂ) (k : ℤ) : Prop :=
  FiniteDimensional ℚ (geometricOpenVanishingSpace C hp D lam k)

/--
[source] Przyjalkowski2018v2; KKP2017; Mathlib401d
[locator] Definition 6.12(ii), finitely many possibly nonzero vanishing fibres
[relation] Finite support in the complex parameter for actual geometric vanishing hypercohomology.
[status] statement
[scope] The support includes any contribution from the horizontal boundary; it is not silently replaced by the critical values inside Y.
-/
def geometricOpenVanishingSupportFiniteStatement (C : TameCompactification n h₀)
    (hp : tamePotentialFactorizationStatement h₁ C) (D : TameComplexDiagram C hp) : Prop :=
  {lam : ℂ | ∃ k : ℤ, ¬ IsZero (geometricOpenVanishingSpace C hp D lam k)}.Finite

end Toric.PrzyjalkowskiGeometricVanishingStatements
