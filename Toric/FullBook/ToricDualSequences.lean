module

public import Toric.FullBook.PicardLattices
public import Toric.FullBook.ToricRayClasses

/-! # The two actual dual exact sequences and the actual curve/relation isomorphism -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements
open scoped BigOperators

namespace Toric.FullBook.ToricDualSequences

variable {n : ℕ} (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram ℂ fan))
variable (G : ToricAmbientVarieties.Geometry fan h) (R : RayEnumeration fan)
variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G))
variable [IsIntegral (ToricAmbientVarieties.ambient fan h G).scheme]

/-- [source] CLS2011 [locator] Proposition 6.4.1.
[relation] actual Q-Cartier ray lifts, the ORIGINAL invertible-sheaf Picard group realization, its fixed numerical real comparison and the ORIGINAL representative-constrained intersection pairing.
[status] structure definition [scope] the four sequence maps are CONSTRUCTED from these original objects, not supplied as arbitrary exact maps or coordinate isomorphisms. Existence is a conclusion below. -/
structure Data where
  rays : ToricRayClasses.Data fan h G R
  sheaf : SheafPicardReal.Realization (ToricAmbientVarieties.ambient fan h G).scheme
  sheafNumerical : PicardLattices.NumericalComparison (ToricAmbientVarieties.ambient fan h G) K sheaf
  intersection : NumericalSpaces.Pairing (ToricAmbientVarieties.ambient fan h G) K
  nondegenerate : NumericalSpaces.Nondegenerate (ToricAmbientVarieties.ambient fan h G) K intersection

variable (D : Data fan h G R K)

/-- [source] CLS2011 [locator] beta to the ACTUAL Pic(X)_R in Proposition 6.4.1.
[relation] the ORIGINAL Q-Cartier ray-class linear combination is transported by the inverse of the fixed actual sheaf/numerical comparison.
[status] construction [scope] the upper sequence targets the ORIGINAL invertible-sheaf Picard tensor space, not an unrelated finite vector space. -/
def betaSheaf : (Fin R.count → ℝ) →ₗ[ℝ]
    SheafPicardReal.Space (ToricAmbientVarieties.ambient fan h G).scheme D.sheaf :=
  D.sheafNumerical.equiv.symm.toLinearMap.comp (ToricRayClasses.beta fan h G R K D.rays)

/-- [source] CLS2011 [locator] BOTH dual exact sequences and the intersection dot formula in Proposition 6.4.1.
[relation] injectivity, exact original range/kernel equalities, surjectivity and both original adjoint pairing identities for the ALREADY CONSTRUCTED actual sequence maps.
[status] proposition structure [scope] no map is defined by these desired exactness properties; the maps and every ray class were constructed first. -/
structure Exactness : Prop where
  upperInjective : Function.Injective (ToricRayClasses.alpha fan R)
  upperExact : LinearMap.range (ToricRayClasses.alpha fan R) = LinearMap.ker (betaSheaf fan h G R K D)
  upperSurjective : Function.Surjective (betaSheaf fan h G R K D)
  lowerInjective : Function.Injective (ToricRayClasses.betaStar fan h G R K D.rays D.intersection)
  lowerExact : LinearMap.range (ToricRayClasses.betaStar fan h G R K D.rays D.intersection) =
    LinearMap.ker (ToricRayClasses.alphaStar fan R)
  lowerSurjective : Function.Surjective (ToricRayClasses.alphaStar fan R)
  characterDuality : ∀ (m : RealSpace n) (b : Fin R.count → ℝ),
    (∑ ρ, ToricRayClasses.alpha fan R m ρ * b ρ) =
      realPairing m (ToricRayClasses.alphaStar fan R b)
  intersectionDuality : ∀ (a : Fin R.count → ℝ)
      (c : NumericalSpaces.CurveSpace (ToricAmbientVarieties.ambient fan h G) K),
    D.intersection.map (D.sheafNumerical.equiv (betaSheaf fan h G R K D a)) c =
      ∑ ρ, a ρ * ToricRayClasses.betaStar fan h G R K D.rays D.intersection c ρ

/-- [source] CLS2011 [locator] Proposition 6.4.1, including the actual beta-star([C]) coordinates.
[relation] simplicial convex-full-support fan geometry yields the two exact sequences on the ORIGINAL actual sheaf/numerical spaces, both actual adjoint identities and exact original rational intersection coordinates.
[status] statement; unproved [scope] all Q-Cartier lifts, original sheaf group laws, numerical comparison, pairing and exactness are CONCLUSIONS. Completeness or projectivity is not added. -/
def fullStatement : Prop := ToricDivisors.IsSimplicial fan → ToricPositivity.ConvexFullSupport fan →
  ∃ D : Data fan h G R K,
    Exactness fan h G R K D ∧ ToricRayClasses.betaStarCurveStatement fan h G R K D.rays D.intersection

/-- [source] CLS2011 [locator] the linear relations among the ORIGINAL primitive rays in Proposition 6.4.1.
[relation] the ACTUAL kernel of the fixed original finite ray-sum linear map.
[status] construction [scope] keeps original real coefficients and primitive lattice vectors; no abstract relation space is supplied. -/
abbrev RelationSpace := LinearMap.ker (ToricRayClasses.alphaStar fan R)

/-- [source] CLS2011 [locator] the interpretation of N_1(X) as ORIGINAL ray relations in Proposition 6.4.1.
[relation] invert the ALREADY CONSTRUCTED actual beta-star map onto its exact original ray-relation kernel.
[status] construction conditional on the explicit original exactness proof [scope] the forward map remains the original intersection-coordinate map; no arbitrary numerical/coordinate equivalence is selected. -/
def curveRelationEquiv (E : Exactness fan h G R K D) :
    NumericalSpaces.CurveSpace (ToricAmbientVarieties.ambient fan h G) K ≃ₗ[ℝ] RelationSpace fan R := by
  let f := (ToricRayClasses.betaStar fan h G R K D.rays D.intersection).codRestrict
    (RelationSpace fan R) (fun c => by
      change ToricRayClasses.betaStar fan h G R K D.rays D.intersection c ∈
        LinearMap.ker (ToricRayClasses.alphaStar fan R)
      rw [← E.lowerExact]
      exact ⟨c, rfl⟩)
  apply LinearEquiv.ofBijective f
  constructor
  · intro c d he
    exact E.lowerInjective (congrArg Subtype.val he)
  · intro y
    have hy : y.val ∈ LinearMap.range (ToricRayClasses.betaStar fan h G R K D.rays D.intersection) := by
      rw [E.lowerExact]
      exact y.property
    obtain ⟨c, hc⟩ := hy
    exact ⟨c, Subtype.ext hc⟩

/-- [source] CLS2011 [locator] beta-star is the ORIGINAL intersection-coordinate map in Proposition 6.4.1.
[relation] the constructed curve/relation isomorphism has EXACTLY the original beta-star as its forward underlying coefficient map.
[status] proved conditional on the actual sequence exactness [scope] identifies the map itself, not merely the isomorphism type or dimension. -/
theorem curveRelationEquiv_val (E : Exactness fan h G R K D)
    (c : NumericalSpaces.CurveSpace (ToricAmbientVarieties.ambient fan h G) K) :
    (curveRelationEquiv fan h G R K D E c).val =
      ToricRayClasses.betaStar fan h G R K D.rays D.intersection c := rfl

/-- [source] CLS2011 [locator] a vector of ORIGINAL ray relations represents a numerical curve in Proposition 6.4.1.
[relation] the inverse of the CONSTRUCTED original intersection-coordinate isomorphism gives the actual numerical curve class of the original relation.
[status] construction conditional on the exact original sequence [scope] no arbitrary function from coefficients to numerical vectors is supplied. -/
def classOfRelation (E : Exactness fan h G R K D) (b : RelationSpace fan R) :
    NumericalSpaces.CurveSpace (ToricAmbientVarieties.ambient fan h G) K :=
  (curveRelationEquiv fan h G R K D E).symm b

/-- [source] CLS2011 [locator] the intersection-coordinate interpretation in Proposition 6.4.1.
[relation] the actual class constructed from an ORIGINAL relation has precisely those ORIGINAL beta-star coefficients.
[status] proved conditional on the exact original sequence [scope] prevents a class with unrelated intersection coordinates from serving as the relation class. -/
theorem classOfRelation_coefficients (E : Exactness fan h G R K D) (b : RelationSpace fan R) :
    ToricRayClasses.betaStar fan h G R K D.rays D.intersection
      (classOfRelation fan h G R K D E b) = b.val := by
  change ((curveRelationEquiv fan h G R K D E)
    ((curveRelationEquiv fan h G R K D E).symm b)).val = b.val
  exact congrArg Subtype.val ((curveRelationEquiv fan h G R K D E).apply_symm_apply b)

/-- [source] CLS2011 [locator] Proposition 6.4.1 on the ORIGINAL fan.
[relation] the ORIGINAL fan and ray enumeration yield their actual geometry/numerical context and the two exact original sequences when the original simplicial convex-full-support hypotheses hold.
[status] statement; unproved [scope] geometry, actual group/comparison data and all exactness laws are conclusions, not supplied abstract replacements. -/
def originalInputStatement : Prop := ∃ h : HasColimit (chartDiagram ℂ fan),
  ∃ G : ToricAmbientVarieties.Geometry fan h,
    letI : IsIntegral (ToricAmbientVarieties.ambient fan h G).scheme :=
      (ToricAmbientVarieties.ambient fan h G).integral
    ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G),
      fullStatement fan h G R K

end Toric.FullBook.ToricDualSequences
