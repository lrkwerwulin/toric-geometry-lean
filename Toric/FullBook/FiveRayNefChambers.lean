module

public import Toric.FullBook.FiveRayCartier
public import Toric.ToricClassStatements

/-! # All three ACTUAL Picard and nef images inside the SAME original Weil class space -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.FanSchemeStatements
open Toric.ToricBoundaryStatements Toric.ToricClassStatements Toric.PrincipalDivisorStatements
open Toric.CartierDivisorStatements Toric.DivisorClassStatements
open scoped TensorProduct Classical

namespace Toric.FullBook.FiveRayNefChambers

variable {phase : Fin 3} (A : FiveRayFans.Data phase) (h : HasColimit (chartDiagram ℂ A.fan))
variable [IsIntegral (gluedFanScheme ℂ A.fan h)] [IsLocallyNoetherian (gluedFanScheme ℂ A.fan h)]
variable [IsOpenImmersion (fanTorusInclusion ℂ A.fan h)]

/-- [source] CLS2011 [locator] the SAME original ray coefficients for the three class groups in Example6.4.12.
[relation] the additive reindexing from ORIGINAL five labels to ALL native original ray indices.
[status] construction [scope] the map is fixed by the original exhaustive label bijection. -/
def reindex : (Fin 5 → ℤ) →+ Toric.PolytopeSupportStatements.DivisorCoefficients A.rays where
  toFun := FiveRayFans.coefficients A
  map_zero' := rfl
  map_add' _ _ := rfl

/-- [source] CLS2011 [locator] the common character relations in Example6.4.12, from Theorem4.1.3.
[relation] original reindexing takes the SAME original character vector to its exact native principal coefficients.
[status] proved [scope] all three fans share the prescribed original primitive vectors. -/
theorem reindex_principal (m : Lattice 3) :
    reindex A (FiveRayClassSpace.principal m) = principalCoefficientHom A.rays m := by
  ext ρ
  change pairing m (FiveRayFans.ray (A.index ρ)) = pairing m (A.rays.vector ρ)
  rw [A.rayFormula]

/-- [source] CLS2011; Stacks0BE4 [locator] the SAME class group in Example6.4.12; actual Weil classes modulo principal divisors.
[relation] the actual original invariant Weil class map descends from the SAME fixed original integer character quotient.
[status] proved construction conditional on actual ray codimension, principal local finiteness and original character-divisor formula [scope] the map is CONSTRUCTED; its desired bijectivity is not used for descent. -/
def commonWeilMap (hc : rayCodimensionStatement ℂ A.fan h A.rays)
    (hf : ∀ f : (gluedFanScheme ℂ A.fan h).functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (hχ : ∀ m : Lattice 3, characterDivisorFormulaStatement ℂ A.fan h A.rays m) :
    FiveRayClassSpace.Class →+ WeilClassGroup (gluedFanScheme ℂ A.fan h) hf :=
  QuotientAddGroup.lift FiveRayClassSpace.principal.range
    ((invariantWeilClassMap ℂ A.fan h A.rays hc hf).comp (reindex A)) (by
      rintro a ⟨m, rfl⟩
      change invariantWeilClassMap ℂ A.fan h A.rays hc hf
        (reindex A (FiveRayClassSpace.principal m)) = 0
      rw [reindex_principal]
      exact invariantWeilClass_principal_of_characterFormula ℂ A.fan h A.rays hc hf hχ m)

/-- [source] CLS2011 [locator] the actual three geometric Weil class groups in Example6.4.12.
[relation] actual original ray geometry, original principal local finiteness/character formula, and bijectivity of the ALREADY CONSTRUCTED common Weil map.
[status] proposition structure [scope] no arbitrary class group, map or unrelated isomorphism is a field. All existence is a conclusion below. -/
structure Comparison : Prop where
  codimension : rayCodimensionStatement ℂ A.fan h A.rays
  finitePrincipal : ∀ f : (gluedFanScheme ℂ A.fan h).functionFieldˣ, LocallyFiniteSupport (orderFunction f)
  characters : ∀ m : Lattice 3, characterDivisorFormulaStatement ℂ A.fan h A.rays m
  bijective : Function.Bijective (commonWeilMap A h codimension finitePrincipal characters)

/-- [source] CLS2011 [locator] common class-group identification in Example6.4.12.
[relation] the actual geometric Weil equivalence whose forward map is the FIXED original invariant coefficient-class map.
[status] construction conditional on the named actual bijectivity proof [scope] no unrelated group equivalence can replace this map. -/
def classEquiv (T : Comparison A h) : FiveRayClassSpace.Class ≃+
    WeilClassGroup (gluedFanScheme ℂ A.fan h) T.finitePrincipal :=
  AddEquiv.ofBijective (commonWeilMap A h T.codimension T.finitePrincipal T.characters) T.bijective

/-- [source] CLS2011; Stacks02AR [locator] Picard inside common class group in Example6.4.12; actual Cartier-to-Weil class map.
[relation] the ORIGINAL native Cartier-to-Weil quotient map followed by the inverse of the FIXED original common Weil equivalence.
[status] construction conditional on actual original class comparison proofs [scope] this fixes the image of EVERY original Cartier class, including non-invariant representatives. -/
def cartierToCommon (T : Comparison A h) : CartierClassGroup (gluedFanScheme ℂ A.fan h) →+
    FiveRayClassSpace.Class :=
  (classEquiv A h T).symm.toAddMonoidHom.comp (cartierWeilClassHom _ T.finitePrincipal)

/-- [source] CLS2011; Stacks01CX [locator] actual sheaf-Picard subgroups in Example6.4.12.
[relation] the ACTUAL original invertible-sheaf quotient maps through its fixed native Cartier inverse and the ACTUAL native Weil class map to the SAME original coefficient quotient.
[status] construction conditional on original group/comparison laws [scope] no arbitrary embedding or chosen rank-two identification is supplied. -/
def sheafToCommon (S : SheafPicardReal.Realization (gluedFanScheme ℂ A.fan h)) (T : Comparison A h) :
    SheafPicardReal.Carrier (gluedFanScheme ℂ A.fan h) S →+ FiveRayClassSpace.Class :=
  (cartierToCommon A h T).comp (SheafPicardReal.cartierEquiv _ S).symm.toAddMonoidHom

/-- [source] CLS2011 [locator] the three ACTUAL real Picard spaces in the SAME class space in Example6.4.12.
[relation] native real scalar extension of the FIXED original actual sheaf-to-common class homomorphism.
[status] construction [scope] all maps are fixed on original representatives before any nef cone, dimension or image equality is stated. -/
def realPicardMap (S : SheafPicardReal.Realization (gluedFanScheme ℂ A.fan h)) (T : Comparison A h) :
    SheafPicardReal.Space (gluedFanScheme ℂ A.fan h) S →ₗ[ℝ] FiveRayClassSpace.Space :=
  (sheafToCommon A h S T).toIntLinearMap.baseChange ℝ

/-- [source] CLS2011 [locator] original class compatibility in the common real diagram of Example6.4.12.
[relation] EVERY actual original integral sheaf class maps to one tensor its SAME fixed original common class.
[status] proved [scope] this is the actual native scalar-extension formula, not an arbitrary real-linear comparison. -/
theorem realPicardMap_on_class (S : SheafPicardReal.Realization (gluedFanScheme ℂ A.fan h))
    (T : Comparison A h) (p : SheafPicardReal.Carrier (gluedFanScheme ℂ A.fan h) S) :
    realPicardMap A h S T (SheafPicardReal.classMap _ S p) =
      (1 : ℝ) ⊗ₜ[ℤ] sheafToCommon A h S T p := rfl

/-- [source] CLS2011 [locator] integral Picard image in Example6.4.12, with explicit automatic-TeX parity discrepancy.
[relation] the ACTUAL original sheaf-Picard image in the SAME integer class quotient is exactly its original computed parity locus.
[status] statement; unproved [scope] original phase0 has first coefficient unrestricted and second even, phase1 the reverse, phase2 equal even coordinates. This natural-image calculation does NOT refute the separately retained source ABSTRACT group isomorphism to the both-even model. -/
def integralImageStatement (S : SheafPicardReal.Realization (gluedFanScheme ℂ A.fan h))
    (T : Comparison A h) : Prop :=
  Set.range (sheafToCommon A h S T) = {q | FiveRayCartier.Parity phase
    (FiveRayClassSpace.classCoordinates q 0) (FiveRayClassSpace.classCoordinates q 1)}

/-- [source] CLS2011 [locator] the ABSTRACT Picard isomorphism displayed in Example6.4.12.
[relation] the actual ORIGINAL phase0 invertible-sheaf Picard GROUP is abstractly isomorphic to the displayed BOTH-even subgroup of the common class quotient.
[status] statement; unproved [scope] preserves the printed isomorphism symbol. It does NOT require that this abstract isomorphism be the natural Cartier-to-Weil embedding. -/
def sourceAbstractIsomorphismStatement
    (S : SheafPicardReal.Realization (gluedFanScheme ℂ A.fan h)) : Prop :=
  phase = 0 → Nonempty (SheafPicardReal.Carrier (gluedFanScheme ℂ A.fan h) S ≃+
    FiveRayClassSpace.bothEvenSubgroup)

/-- [source] CLS2011 [locator] the BOTH-even Picard line of Example6.4.12, under a STRICTLY STRONGER natural-image reading.
[relation] the actual original phase0 Picard NATURAL IMAGE equals the exact BOTH-even subgroup of the common integer quotient.
[status] source-interpretation-only proposition [scope] NOT accepted in fullStatement. This is STRONGER than the displayed ABSTRACT group isomorphism, which is retained and not refuted. No original PDF or author correction is claimed. -/
def BothEvenEmbeddedReadingSourceOnly (A : FiveRayFans.Data 0) (h : HasColimit (chartDiagram ℂ A.fan))
    [IsIntegral (gluedFanScheme ℂ A.fan h)] [IsLocallyNoetherian (gluedFanScheme ℂ A.fan h)]
    [IsOpenImmersion (fanTorusInclusion ℂ A.fan h)]
    (S : SheafPicardReal.Realization (gluedFanScheme ℂ A.fan h)) (T : Comparison A h) : Prop :=
  Set.range (sheafToCommon A h S T) = FiveRayClassSpace.bothEven

/-- [source] CLS2011 [locator] exact Picard parity scope check of Example6.4.12.
[relation] the actual ORIGINAL D1 class being a sheaf-Picard image contradicts ONLY the stronger BOTH-even NATURAL IMAGE reading for the SAME original phase0 scheme.
[status] proved conditional logical implication [scope] actual D1 membership is an explicit geometric hypothesis; the printed ABSTRACT group isomorphism is NOT refuted. -/
theorem embedded_reading_incompatible_of_ray1 (A : FiveRayFans.Data 0) (h : HasColimit (chartDiagram ℂ A.fan))
    [IsIntegral (gluedFanScheme ℂ A.fan h)] [IsLocallyNoetherian (gluedFanScheme ℂ A.fan h)]
    [IsOpenImmersion (fanTorusInclusion ℂ A.fan h)]
    (S : SheafPicardReal.Realization (gluedFanScheme ℂ A.fan h)) (T : Comparison A h)
    (hD : FiveRayClassSpace.basisMap ![1, 0] ∈ Set.range (sheafToCommon A h S T)) :
    ¬ BothEvenEmbeddedReadingSourceOnly A h S T := by
  intro he
  rw [he] at hD
  exact FiveRayClassSpace.ray1_not_bothEven hD

/-- [source] CLS2011 [locator] Picard real subspaces and strict coarse inclusion in Example6.4.12.
[relation] the FIXED actual original sheaf-Picard map is injective; both triangulations fill the SAME common real class space, while the original coarse image is exactly the diagonal and is a PROPER subspace.
[status] statement; unproved [scope] image equality uses fixed original D1,D2 class combinations, not unrelated copies of a plane. -/
def realImageStatement (S : SheafPicardReal.Realization (gluedFanScheme ℂ A.fan h))
    (T : Comparison A h) : Prop :=
  Function.Injective (realPicardMap A h S T) ∧
  if phase = 2 then
    Set.range (realPicardMap A h S T) = Set.range (fun t : ℝ => FiveRayClassSpace.realBasisMap ![t, t]) ∧
    Set.range (realPicardMap A h S T) ≠ Set.univ
  else Set.range (realPicardMap A h S T) = Set.univ

variable (G : ToricAmbientVarieties.Geometry A.fan h)
variable [IsIntegral (ToricAmbientVarieties.ambient A.fan h G).scheme]
variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient A.fan h G))

/-- [source] CLS2011 [locator] the THREE original nef cones in Example6.4.12 and Exercise6.4.5(d).
[relation] the image of the ACTUAL original nef set under its FIXED original class map is EXACTLY the corresponding chamber in the SAME original coefficient-quotient real space.
[status] statement; unproved [scope] actual nefness and actual class maps precede every coordinate inequality. Figure19 is not visually inspected; opposite and diagonal chambers are derived from original written rays and wall modification. -/
def nefImageStatement
    (S : SheafPicardReal.Realization (ToricAmbientVarieties.ambient A.fan h G).scheme)
    (T : Comparison A h)
    (P : PicardLattices.NumericalComparison (ToricAmbientVarieties.ambient A.fan h G) K S) : Prop :=
  realPicardMap A h S T '' PicardLattices.nefSheafSet (ToricAmbientVarieties.ambient A.fan h G) K S P =
    {q | ∃ x : Fin 2 → ℝ, FiveRayCartier.NefCondition phase (x 0) (x 1) ∧
      q = FiveRayClassSpace.realBasisMap x}

/-- [source] CLS2011 [locator] ALL common-class/Picard/nef assertions of Example6.4.12 and Exercise6.4.5(d).
[relation] each ORIGINAL fan has its actual Cartier bases and canonical common Weil comparison, actual integer/real Picard images and actual nef image in the SAME original class space.
[status] statement; unproved [scope] all technical class/group/lattice/numerical comparison witnesses are conclusions. The source ABSTRACT both-even group isomorphism is retained; ONLY the stronger incompatible natural-image reading is excluded. -/
def fullStatement : Prop := FiveRayCartier.fullStatement A h G K ∧
  ∃ T : Comparison A h,
    ∃ S : SheafPicardReal.Realization (ToricAmbientVarieties.ambient A.fan h G).scheme,
      PicardLattices.IsLattice (ToricAmbientVarieties.ambient A.fan h G) S ∧
      sourceAbstractIsomorphismStatement A h S ∧ integralImageStatement A h S T ∧ realImageStatement A h S T ∧
      ∃ P : PicardLattices.NumericalComparison (ToricAmbientVarieties.ambient A.fan h G) K S,
        nefImageStatement A h G K S T P

/-- [source] CLS2011 [locator] the original three fans of Example6.4.12 from their fixed five-ray prescriptions.
[relation] the original fan/actual colimit geometry and all original common-class/Picard/nef comparison data exist for the selected original phase.
[status] statement; unproved [scope] only the phase is input; no fan, group isomorphism, plane, cone or technical geometry certificate is supplied. -/
def originalInputStatement (phase : Fin 3) : Prop := ∃ A : FiveRayFans.Data phase,
  ∃ h : HasColimit (chartDiagram ℂ A.fan), ∃ G : ToricAmbientVarieties.Geometry A.fan h,
    letI : IsIntegral (gluedFanScheme ℂ A.fan h) := G.integralNormal.1
    letI : IsLocallyNoetherian (gluedFanScheme ℂ A.fan h) :=
      CompleteCurves.locallyNoetherian (ToricAmbientVarieties.ambient A.fan h G)
    letI : IsIntegral (ToricAmbientVarieties.ambient A.fan h G).scheme :=
      (ToricAmbientVarieties.ambient A.fan h G).integral
    letI : IsOpenImmersion (fanTorusInclusion ℂ A.fan h) := G.torusOpen
    ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient A.fan h G), fullStatement A h G K

/-- [source] CLS2011 [locator] the joint three-nef-cone comparison of Example6.4.12 and Exercise6.4.5(d).
[relation] ALL THREE actual original fan Picard/nef images use the SAME original coefficient quotient and fixed original real basis map, which is bijective.
[status] statement; unproved [scope] this closed proposition takes NO technical inputs and does not substitute independent arbitrary coordinate identifications. -/
def threeFansStatement : Prop := Function.Bijective FiveRayClassSpace.realBasisMap ∧
  ∀ phase : Fin 3, originalInputStatement phase

end Toric.FullBook.FiveRayNefChambers
