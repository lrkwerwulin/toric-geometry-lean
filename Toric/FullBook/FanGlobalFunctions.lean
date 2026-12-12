module

public import Toric.FullBook.FanFixedPoints
public import Toric.FullBook.ConeQuotientCharacters

/-! # Global characters and the canonical affinization of a fan scheme -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.FanGlobalFunctions

open FanoMirrorStatements ConeMorphismStatements FanSchemeStatements PolytopeSupportStatements

variable {n : ℕ} (fan : FiniteRationalFan n)

/-- [source] CLS2011 [locator] Exercise 7.2.3, global regular characters.
[relation] intersection of the actual dual semigroups over every cone of the fan.
[status] construction [scope] defined independently of the desired global-section identification. -/
def globalMonoid : AddSubmonoid (Lattice n) := ⨅ σ : ConeIndex fan, dualSemigroup σ.val

/-- [source] CLS2011 [locator] Exercise 7.2.3.
[relation] the actual complex algebra of all globally nonnegative characters.
[status] construction [scope] its normality and comparison with global sections are theorem targets. -/
abbrev Ring := AddMonoidAlgebra ℂ (globalMonoid fan)

/-- [source] CLS2011 [locator] restriction of global characters to each affine chart.
[relation] the same exponent included in its cone's dual semigroup.
[status] construction [scope] membership follows from the full intersection, not a selected set of charts. -/
def inclusion (σ : ConeIndex fan) : globalMonoid fan →+ dualSemigroup σ.val where
  toFun m := ⟨m.val, (iInf_le (fun τ : ConeIndex fan => dualSemigroup τ.val) σ) m.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- [source] CLS2011 [locator] restriction of globally regular functions in Exercise 7.2.3.
[relation] the canonical algebra map on character generators.
[status] construction [scope] preserves complex coefficients. -/
def chartAlgebra (σ : ConeIndex fan) : Ring fan →ₐ[ℂ] AddMonoidAlgebra ℂ (dualSemigroup σ.val) :=
  algebraMapOf (inclusion fan σ)

/-- [source] CLS2011 [locator] gluing regular characters over the fan.
[relation] all global character restrictions commute with face maps.
[status] proved [scope] exact equality of the prescribed algebra maps. -/
theorem chartAlgebra_compat {σ τ : ConeIndex fan} (h : σ.val ≤ τ.val) :
    (faceAlgebraMap ℂ h).comp (chartAlgebra fan τ) = chartAlgebra fan σ := by
  change (algebraMapOf (faceInclusion h)).comp (algebraMapOf (inclusion fan τ)) = _
  rw [← algebraMapOf_comp]
  congr 1

/-- [source] CLS2011 [locator] canonical morphism to the spectrum of globally regular characters.
[relation] the prescribed affine chart maps form a genuine cocone.
[status] construction [scope] the target is fixed before the colimit map is defined. -/
def cocone : Cocone (chartDiagram ℂ fan) where
  pt := Spec (CommRingCat.of (Ring fan))
  ι.app σ := Spec.map (CommRingCat.ofHom (chartAlgebra fan σ).toRingHom)
  ι.naturality {σ τ} h := by
    change Spec.map (CommRingCat.ofHom (faceAlgebraMap ℂ (leOfHom h)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (chartAlgebra fan τ).toRingHom) =
      Spec.map (CommRingCat.ofHom (chartAlgebra fan σ).toRingHom) ≫ 𝟙 _
    rw [Category.comp_id, ← Spec.map_comp]
    congr 1
    exact congrArg (fun f => CommRingCat.ofHom f.toRingHom) (chartAlgebra_compat fan (leOfHom h))

variable (hX : HasColimit (chartDiagram ℂ fan))

/-- [source] CLS2011 [locator] Exercise 7.2.3, global character map.
[relation] the actual colimit morphism to the spectrum of the character algebra.
[status] construction [scope] this map is not defined as an arbitrary affinization isomorphism. -/
def toCharacterSpectrum : gluedFanScheme ℂ fan hX ⟶ Spec (CommRingCat.of (Ring fan)) :=
  letI := hX
  colimit.desc (chartDiagram ℂ fan) (cocone fan)

/-- [source] CLS2011 [locator] Exercise 7.2.3, pullback on regular functions.
[relation] the actual character-algebra homomorphism into global regular functions.
[status] construction [scope] uses the canonical Spec/Gamma isomorphism and the constructed scheme map. -/
def coordinateMap : Ring fan →+* Γ(gluedFanScheme ℂ fan hX, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (Ring fan))).inv ≫ (toCharacterSpectrum fan hX).appTop).hom

/-- [source] CLS2011 [locator] Exercise 7.2.3.
[relation] the canonical character map identifies the independently constructed algebra with global sections.
[status] statement; unproved [scope] bijectivity is for this fixed map. -/
def globalSectionsStatement : Prop := Function.Bijective (coordinateMap fan hX)

/-- [source] CLS2011 [locator] normal affine toric target in Exercise 7.2.3.
[relation] the character algebra is a finitely generated normal complex domain.
[status] statement; unproved [scope] all three properties refer to the actual intersection semigroup algebra. -/
def algebraPropertiesStatement : Prop := IsDomain (Ring fan) ∧ IsIntegrallyClosed (Ring fan) ∧
  Algebra.FiniteType ℂ (Ring fan)

/-- [source] CLS2011 [locator] Spec(Gamma(X,O_X)) in the definition of semiprojective.
[relation] the actual affinization spectrum of the fan scheme.
[status] construction [scope] not identified by definition with a toric spectrum. -/
abbrev Affinization := Spec Γ(gluedFanScheme ℂ fan hX, ⊤)

/-- [source] CLS2011 [locator] the canonical map in the definition of semiprojective.
[relation] the actual unit of the Gamma/Spec adjunction.
[status] construction [scope] canonical morphism X to Spec of its global function ring. -/
def affinization : gluedFanScheme ℂ fan hX ⟶ Affinization fan hX :=
  (gluedFanScheme ℂ fan hX).toSpecΓ

/-- [source] CLS2011 [locator] the identification of the two maps in Exercise 7.2.3.
[relation] the specified character homomorphism gives the actual comparison of affine spectra.
[status] construction [scope] its isomorphism property is stated separately. -/
def comparison : Affinization fan hX ⟶ Spec (CommRingCat.of (Ring fan)) :=
  Spec.map (CommRingCat.ofHom (coordinateMap fan hX))

/-- [source] CLS2011 [locator] the maps are the same, paragraph after Proposition 7.2.9.
[relation] the actual affinization followed by the character comparison equals the constructed character-spectrum morphism.
[status] statement; unproved [scope] equality of actual morphisms, not just existence of an isomorphism of targets. -/
def triangleStatement : Prop :=
  affinization fan hX ≫ comparison fan hX = toCharacterSpectrum fan hX

/-- [source] CLS2011 [locator] Exercise 7.2.3.
[relation] the canonical comparison of the two affine targets is an isomorphism.
[status] statement; unproved [scope] separated from the normality and finite generation conclusions. -/
def comparisonStatement : Prop := IsIso (comparison fan hX)

/-- [source] CLS2011 [locator] Exercise 7.2.3, the dual of the ray-inequality cone.
[relation] the actual conical hull of the union of fan cones.
[status] construction [scope] the fan support itself need not be convex. -/
def supportCone : Cone n := PointedCone.hull ℝ (fanSupport fan)

/-- [source] CLS2011 [locator] Exercise 7.2.3.
[relation] the support hull is a rational polyhedral cone.
[status] statement; unproved [scope] finite rational fan data is retained. -/
def supportRationalStatement : Prop := RationalPolyhedral (supportCone fan)

/-- [source] CLS2011 [locator] Exercise 7.2.3, global regular exponents.
[relation] the global intersection semigroup equals the dual of the support hull, via the identity on exponents.
[status] structure definition [scope] equality of dimensions alone cannot satisfy this comparison. -/
structure ConeComparison where
  equiv : globalMonoid fan ≃+ dualSemigroup (supportCone fan)
  exponent : ∀ m : globalMonoid fan, (equiv m).val = m.val

/-- [source] CLS2011 [locator] Exercise 7.2.3, U_sigma.
[relation] the affine spectrum of the actual nonnegative characters of the lineality quotient lattice.
[status] construction [scope] reuses the independently constructed quotient lattice and quotient cone model. -/
abbrev QuotientBase := ConeQuotientCharacters.affineBase (supportCone fan)

/-- [source] CLS2011 [locator] Exercise 7.2.3, coordinate comparison.
[relation] global exponents descend to the actual quotient-lattice characters.
[status] construction [scope] combines the exponent-preserving cone comparison with canonical character descent. -/
def quotientCoordinateMap (E : ConeComparison fan) : Ring fan →ₐ[ℂ]
    ConeQuotientCharacters.QuotientAlgebra (supportCone fan) :=
  (ConeQuotientCharacters.algebraMap (supportCone fan)).comp (algebraMapOf E.equiv.toAddMonoidHom)

/-- [source] CLS2011 [locator] Exercise 7.2.3, U_sigma and the global-character spectrum.
[relation] the actual contravariant map induced by the prescribed character comparison.
[status] construction [scope] no arbitrary isomorphism of affine varieties is chosen. -/
def quotientBaseMap (E : ConeComparison fan) : QuotientBase fan ⟶ Spec (CommRingCat.of (Ring fan)) :=
  Spec.map (CommRingCat.ofHom (quotientCoordinateMap fan E).toRingHom)

/-- [source] CLS2011 [locator] Exercise 7.2.3.
[relation] the quotient-character spectrum and the actual affinization are both identified with the specified global-character spectrum.
[status] statement; unproved [scope] comparison maps and exponent formula are fixed before their isomorphism properties are asserted. -/
def quotientComparisonStatement : Prop := ∃ E : ConeComparison fan,
  IsIso (quotientBaseMap fan E) ∧ IsIso (comparison fan hX)

/-- [source] CLS2011 [locator] U_sigma is isomorphic to Spec(Gamma(X,O_X)), Exercise 7.2.3.
[relation] the actual isomorphism obtained from the two prescribed spectrum maps.
[status] construction [scope] conditional only on the separately stated comparison isomorphism hypotheses. -/
def quotientIso (E : ConeComparison fan) (hE : IsIso (quotientBaseMap fan E))
    (hΓ : IsIso (comparison fan hX)) : QuotientBase fan ≅ Affinization fan hX :=
  letI := hE
  letI := hΓ
  asIso (quotientBaseMap fan E) ≪≫ (asIso (comparison fan hX)).symm

/-- [source] CLS2011 [locator] complex structure of the affinization spectrum.
[relation] the scalar map into global functions is induced by the fixed fan-scheme structure morphism.
[status] construction [scope] no unrelated complex-algebra structure is chosen. -/
def scalarMap : ℂ →+* Γ(gluedFanScheme ℂ fan hX, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (gluedStructureMap ℂ fan hX).appTop).hom

/-- [source] CLS2011 [locator] the complex-base structure of Spec(Gamma(X,O_X)).
[relation] the actual scalar-induced structure map on the affinization.
[status] construction [scope] used by the relative projectivity definition. -/
def affinizationBase : Affinization fan hX ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (scalarMap fan hX))

end Toric.FullBook.FanGlobalFunctions
