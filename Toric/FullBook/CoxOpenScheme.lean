module

public import Toric.FullBook.CoxLaurent
public import Toric.FullBook.CoxCharacterAction
public import Toric.FullBook.GoodQuotients
public import Toric.ToricBoundaryStatements

/-! # The actual Cox open subscheme and its specified torus map -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Toric Toric.FanoMirrorStatements

namespace Toric.FullBook.CoxOpenScheme

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan)

/-- [source] CLS2011 [locator] affine Cox space in section 5.1 and Proposition 5.4.7.
[relation] the actual spectrum of the specified ray polynomial ring.
[status] construction [scope] no quotient scheme is built into this definition. -/
abbrev Ambient := Spec (CommRingCat.of (CoxRing.Ring R))

/-- [source] CLS2011 [locator] C^r minus Z(Sigma), Proposition 5.4.7.
[relation] the actual open complement of the Cox irrelevant ideal, as the union of its principal opens.
[status] construction [scope] includes all scheme points, not only complex evaluation points. -/
def openSet : (Ambient R).Opens :=
  ⨆ f : CoxRing.irrelevantIdeal R, PrimeSpectrum.basicOpen f.val

/-- [source] CLS2011 [locator] the source of Psi and pi in Proposition 5.4.7.
[relation] the actual open subscheme of the affine Cox spectrum.
[status] construction [scope] carries the restricted structure sheaf. -/
abbrev source := (openSet R).toScheme

/-- [source] CLS2011 [locator] Cox affine space over C.
[relation] the actual structure morphism of the Cox open to Spec(C).
[status] construction [scope] uses the polynomial coefficient map. -/
def toBase : source R ⟶ Spec (CommRingCat.of ℂ) :=
  (openSet R).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (CoxRing.Ring R)))

/-- [source] CLS2011 [locator] evaluating Cox coordinates on the source of Psi.
[relation] the existing evaluation-prime point lies in the scheme open exactly on the existing classical Cox open.
[status] proved [scope] compares the actual irrelevant ideal on both sides. -/
theorem point_mem (p : Fin R.count → ℂ) :
    DiagonalSchemeAction.point p ∈ openSet R ↔ p ∈ CoxRing.coxOpen R := by
  classical
  simp only [openSet, TopologicalSpace.Opens.mem_iSup,
    CoxRing.coxOpen, Set.mem_compl_iff, CoxRing.irrelevantLocus, Set.mem_ofPred_eq, not_forall]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.val, f.property, hf⟩
  · rintro ⟨f, hf, hp⟩
    exact ⟨⟨f, hf⟩, hp⟩

/-- [source] CLS2011 [locator] points of the Cox open in Proposition 5.4.7.
[relation] turn a classical Cox point into its actual evaluation-prime scheme point.
[status] construction [scope] membership uses the proved comparison. -/
def point (p : CoxRing.coxOpen R) : source R :=
  ⟨DiagonalSchemeAction.point p.val, (point_mem R p.val).mpr p.property⟩

/-- [source] CLS2011 [locator] Cox polynomials as regular functions on the open source of Psi.
[relation] the actual global restriction homomorphism from the Cox polynomial ring.
[status] construction [scope] uses Gamma-Spec and restriction along the open immersion. -/
def sectionsMap : CoxRing.Ring R →+* Γ(source R, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (CoxRing.Ring R))).inv ≫ (openSet R).ι.appTop).hom

/-- [source] CLS2011 [locator] the ambient G-action in Proposition 5.4.7.
[relation] the specified diagonal scheme automorphism induced by the existing quotient-character action.
[status] construction [scope] preserves the source's positive point-action convention. -/
def ambientAction (g : CoxRing.QuotientGroup R) : Ambient R ≅ Ambient R :=
  DiagonalSchemeAction.schemeEquiv (CoxCharacterAction.degreeMap R) g

/-- [source] CLS2011 [locator] the action on C^r minus Z(Sigma).
[relation] a restricted action must commute with the actual open immersion and specified ambient automorphisms.
[status] definition [scope] rules out an unrelated action on the same source scheme. -/
def IsRestrictedAction (ρ : GoodQuotients.Action (CoxRing.QuotientGroup R) (source R)) : Prop :=
  ∀ g, (ρ g).asIso.hom ≫ (openSet R).ι = (openSet R).ι ≫ (ambientAction R g).hom

/-- [source] CLS2011 [locator] Cox action on the quotient source, section 5.1.
[relation] the specified ambient character action restricts to the actual Cox open scheme.
[status] statement; unproved [scope] the existence and group laws are a conclusion. -/
def actionStatement : Prop :=
  ∃ ρ : GoodQuotients.Action (CoxRing.QuotientGroup R) (source R), IsRestrictedAction R ρ

/-- [source] CLS2011 [locator] the top torus inclusion in the diagram of Proposition 5.4.7.
[relation] the actual spectrum map from the Cox Laurent ring into affine Cox space.
[status] construction [scope] induced by the already proved injective polynomial-to-Laurent map. -/
def torusToAmbient : ToricBoundaryStatements.torusScheme ℂ R.count ⟶ Ambient R :=
  Spec.map (CommRingCat.ofHom (CoxLaurent.polynomialInclusion R).toRingHom)

/-- [source] CLS2011 [locator] the torus is contained in the Cox open in Proposition 5.4.7.
[relation] every scheme point of the coordinate torus maps into the actual irrelevant-ideal complement.
[status] statement; unproved [scope] includes generic torus points. -/
def torusRangeStatement : Prop := Set.range (torusToAmbient R) ⊆ (openSet R : Set (Ambient R))

/-- [source] CLS2011 [locator] the top inclusion in Proposition 5.4.7.
[relation] the canonical open-immersion lift of the specified affine torus map.
[status] conditional construction [scope] only the explicit range inclusion is assumed. -/
def torusToSource (h : torusRangeStatement R) :
    ToricBoundaryStatements.torusScheme ℂ R.count ⟶ source R :=
  IsOpenImmersion.lift (openSet R).ι (torusToAmbient R) (by simpa [torusRangeStatement] using h)

/-- [source] CLS2011 [locator] top torus inclusion in the diagram of Proposition 5.4.7.
[relation] the lifted morphism has exactly the prescribed affine composite.
[status] proved [scope] follows from the actual open-immersion lift. -/
theorem torusToSource_factor (h : torusRangeStatement R) :
    torusToSource R h ≫ (openSet R).ι = torusToAmbient R :=
  IsOpenImmersion.lift_fac _ _ _

/-- [source] CLS2011 [locator] coordinate torus to T_N in Proposition 5.4.7.
[relation] the actual scheme map induced by the integral principal-coefficient character map.
[status] construction [scope] all characters, not only the chosen basis, determine this map. -/
def torusProjection : ToricBoundaryStatements.torusScheme ℂ R.count ⟶
    ToricBoundaryStatements.torusScheme ℂ n :=
  Spec.map (CommRingCat.ofHom (CoxLaurent.characterPullback R).toRingHom)

end Toric.FullBook.CoxOpenScheme
