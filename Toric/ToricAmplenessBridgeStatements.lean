module
public import Toric.CartierAmplenessStatements
public import Toric.FanoPairStatements

/-!
# Complete-fan ampleness and the actual toric Cartier sheaf

The geometric side uses the Cartier divisor assembled from actual rational
character equations and its actual module sheaf. The combinatorial tests use
maximal cones only. Cox--Little--Schenck's support function convention has
local values pairing(m_sigma, u) = -a_rho on rays; its convexity therefore
corresponds to upper bounds by the local linear parts, not Mathlib ConvexOn.
All targets below are proposition definitions, with no proofs supplied.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.ToricAmplenessBridgeStatements

open FanoMirrorStatements PolytopeSupportStatements FanSchemeStatements
open ToricBoundaryStatements ToricCartierStatements CartierDivisorStatements
open CartierSheafStatements CartierAmplenessStatements CanonicalBoundaryStatements
open FanoPairStatements

variable {n : ℕ}

/-- On maximal cones, each specified local linear part is a global section exponent.

[source] CLS2011
[locator] Theorem 6.1.7, pp.266-267, especially the Cartier-data and polyhedron criteria.
[relation] complete_fan_maximal_cone_specialization
[source] ToricBaseline20261125
[locator] Toric/PolytopeSupportStatements.lean, LocalCartierData and sectionExponents.
[relation] existing_definition_reuse
[status] definition
[scope] Only maximal cones are tested. Arbitrary choices on lower-dimensional cones need not lie in the divisor polyhedron even when the divisor is globally generated.
-/
def LocalPartsInPolyhedron {fan : FiniteRationalFan n} {R : RayEnumeration fan}
    {a : DivisorCoefficients R} (data : LocalCartierData fan R a) : Prop :=
  ∀ C : ConeIndex fan, IsMaximalCone fan C.val →
    data.linearPart C ∈ sectionExponents R a

/-- Strict inequalities off each maximal cone for the specified local support data.

[source] CLS2011
[locator] Definition 6.1.12 and Lemma 6.1.13(f), p.271.
[relation] explicit_ray_inequality_definition
[source] ToricBaseline20261125
[locator] Toric/PolytopeSupportStatements.lean, LocalCartierData.
[relation] existing_definition_reuse
[status] definition
[scope] On-cone equalities are already in LocalCartierData. The strict comparison uses -a_i < pairing(m_sigma,v_i), with the source's sign convention.
-/
def StrictSupportData {fan : FiniteRationalFan n} {R : RayEnumeration fan}
    {a : DivisorCoefficients R} (data : LocalCartierData fan R a) : Prop :=
  ∀ C : ConeIndex fan, IsMaximalCone fan C.val →
    ∀ i, realize (R.vector i) ∉ C.val → -a i < pairing (data.linearPart C) (R.vector i)

/-- The complete-fan tests do not depend on choices of local linear representatives.

[source] CLS2011
[locator] Theorem 4.2.8(1), p.181; Theorem 6.1.7 and Lemma 6.1.13(f).
[relation] derived_choice_independence_on_full_dimensional_maximal_cones
[status] statement
[scope] Completeness makes maximal cones full dimensional, so the relevant local parts are unique. Lower-dimensional representatives remain unconstrained by the tests.
-/
def localPartsChoiceIndependenceStatement (fan : FiniteRationalFan n)
    (R : RayEnumeration fan) (a : DivisorCoefficients R)
    (data other : LocalCartierData fan R a) : Prop :=
  IsComplete fan →
    (LocalPartsInPolyhedron data ↔ LocalPartsInPolyhedron other) ∧
    (StrictSupportData data ↔ StrictSupportData other)

/-- Polyhedron membership is equivalent to the support function lying below every maximal local part.

[source] CLS2011
[locator] Definition 6.1.4, p.264; Theorem 6.1.7, pp.266-267.
[relation] source_convexity_sign_convention
[source] ToricBaseline20261125
[locator] Toric/PolytopeSupportStatements.lean, chosenSupportFunction and supportFunctionRestrictionStatement.
[relation] fixed_function_comparison_target
[status] statement
[scope] Uses the actual chosen support function on the fan support; its independent restriction and choice-independence targets remain in the baseline. No Mathlib ConvexOn predicate with the opposite Jensen convention is substituted.
-/
def supportUpperBoundStatement (fan : FiniteRationalFan n)
    (R : RayEnumeration fan) (a : DivisorCoefficients R)
    (data : LocalCartierData fan R a) : Prop :=
  IsComplete fan →
    (LocalPartsInPolyhedron data ↔
      ∀ C : ConeIndex fan, IsMaximalCone fan C.val → ∀ x : fanSupport fan,
        chosenSupportFunction data x ≤ realPairing (realize (data.linearPart C)) x.val)

/-- Off-cone ray inequalities are equivalent to strict upper comparison away from each maximal cone.

[source] CLS2011
[locator] Definition 6.1.12 and Lemma 6.1.13(b),(f), p.271.
[relation] complete_fan_strict_support_equivalence
[status] statement
[scope] The strict inequality is imposed only outside the cone. Rank zero is allowed and gives the appropriate vacuous off-cone condition.
-/
def supportStrictnessStatement (fan : FiniteRationalFan n)
    (R : RayEnumeration fan) (a : DivisorCoefficients R)
    (data : LocalCartierData fan R a) : Prop :=
  IsComplete fan →
    (StrictSupportData data ↔
      ∀ C : ConeIndex fan, IsMaximalCone fan C.val → ∀ x : fanSupport fan,
        x.val ∉ C.val →
          chosenSupportFunction data x < realPairing (realize (data.linearPart C)) x.val)

section Geometric

variable (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram ℂ fan))
variable [IsIntegral (gluedFanScheme ℂ fan h)]
variable [IsOpenImmersion (fanTorusInclusion ℂ fan h)]
variable (R : RayEnumeration fan) (a : DivisorCoefficients R)
variable (data : LocalCartierData fan R a)
variable (ho : chartOpenImmersionStatement ℂ fan h) (hc : chartCoverStatement ℂ fan h)
variable (hu : localEquationsUnitOnOverlapStatement ℂ fan h R a data ho)

/-- The actual toric divisor sheaf is globally generated exactly when its maximal local parts satisfy all ray inequalities.

[source] CLS2011
[locator] Theorem 6.1.7, pp.266-267.
[relation] complete_complex_toric_scheme_statement
[source] Stacks01AM
[locator] Definition 17.4.1, generation by the global-section evaluation map.
[relation] actual_sheaf_global_generation_formulation
[source] ToricBaseline20261125
[locator] Toric/CartierAmplenessStatements.lean, GloballyGenerated; Toric/ToricCartierStatements.lean, toricCartierDivisor.
[relation] existing_definition_reuse
[status] statement
[scope] Colimit, chart and local-unit inputs only construct the actual scheme and Cartier divisor. Global generation is a conclusion, not an input. Smoothness is not required.
-/
def toricGloballyGeneratedStatement : Prop :=
  IsComplete fan →
    (GloballyGenerated (gluedFanScheme ℂ fan h)
      (cartierSheaf (gluedFanScheme ℂ fan h)
        (toricCartierDivisor ℂ fan h R a data ho hc hu)) ↔ LocalPartsInPolyhedron data)

/-- The actual toric Cartier divisor is ample exactly when its support data satisfy strict off-cone inequalities.

[source] CLS2011
[locator] Theorem 6.1.14, p.271.
[relation] complete_complex_toric_scheme_statement
[source] Stacks01Q3
[locator] Proposition 28.27.13(1),(4), ample invertible sheaves and affine nonvanishing bases.
[relation] actual_Cartier_affine_basis_formulation
[source] ToricBaseline20261125
[locator] Toric/CartierAmplenessStatements.lean, CartierAffineBasisAmple.
[relation] existing_definition_reuse
[status] statement
[scope] Completeness is explicit. This concerns actual divisor-section nonvanishing opens, and does not define ampleness by the combinatorial conclusion.
-/
def toricAmpleCriterionStatement : Prop :=
  IsComplete fan →
    (CartierAffineBasisAmple (gluedFanScheme ℂ fan h)
      (toricCartierDivisor ℂ fan h R a data ho hc hu) ↔ StrictSupportData data)

variable (coords : AdaptedFanCoordinates fan)
variable (hb : boundaryEquationsUnitOnOverlapStatement ℂ fan h coords ho)

/-- The actual positive boundary has all-one toric local coefficient data.

[source] CLS2011
[locator] Theorem 4.2.8(c), p.181; Theorem 8.2.3, pp.366-367.
[relation] actual_boundary_Cartier_data_comparison
[source] ToricBaseline20261125
[locator] Toric/CanonicalBoundaryStatements.lean, toricBoundaryCartier and AdaptedFanCoordinates.
[relation] existing_definition_reuse
[status] statement
[scope] Existence includes the named overlap-unit target for the new data and equality of actual Cartier divisors. Completeness is unnecessary; no ample or canonical comparison is assumed.
-/
def boundaryCartierDataStatement : Prop :=
  ∃ (boundaryData : LocalCartierData fan R (fun _ => 1))
    (hu' : localEquationsUnitOnOverlapStatement ℂ fan h R (fun _ => 1) boundaryData ho),
    toricCartierDivisor ℂ fan h R (fun _ => 1) boundaryData ho hc hu' =
      toricBoundaryCartier ℂ fan h coords ho hc hb

/-- The actual positive boundary is ample precisely under strict anticanonical support.

[source] CLS2011
[locator] Theorem 6.1.14, p.271; Theorem 8.2.3, pp.366-367.
[relation] actual_boundary_specialization
[source] ToricBaseline20261125
[locator] Toric/FanoMirrorStatements.lean, StrictAnticanonicalSupport.
[relation] existing_combinatorial_definition_reuse
[status] statement
[scope] The all-one coefficient identification is a separate target above. The divisor is the actual boundary from the specified chart equations.
-/
def toricBoundaryAmpleCriterionStatement : Prop :=
  IsComplete fan →
    (CartierAffineBasisAmple (gluedFanScheme ℂ fan h)
      (toricBoundaryCartier ℂ fan h coords ho hc hb) ↔ StrictAnticanonicalSupport fan R)

variable [SmoothOfRelativeDimension n (gluedStructureMap ℂ fan h)]

/-- The actual boundary defines a Fano pair exactly under the strict support criterion.

[source] CLS2011
[locator] Theorem 3.4.1, p.139; Theorem 6.1.14, p.271; Theorem 8.2.3, pp.366-367; Definition 8.3.1, p.379.
[relation] complete_smooth_actual_Fano_pair_criterion
[source] ToricBaseline20261125
[locator] Toric/FanoPairStatements.lean, IsFanoPair.
[relation] existing_definition_reuse
[status] statement
[scope] Properness, effectivity, canonical identification and ampleness are conclusions. Actual smooth relative dimension and genuine chart-construction parameters are retained.
-/
def toricBoundaryFanoPairCriterionStatement : Prop :=
  IsComplete fan →
    (IsFanoPair (gluedFanScheme ℂ fan h) (gluedStructureMap ℂ fan h) n
      (toricBoundaryCartier ℂ fan h coords ho hc hb) ↔ StrictAnticanonicalSupport fan R)

/-- The complete smooth toric scheme satisfies the concrete Cartier Fano condition exactly under strict anticanonical support.

[source] CLS2011
[locator] Theorem 3.4.1, p.139; Theorem 6.1.14, p.271; Theorem 8.2.3, pp.366-367; Definition 8.3.1, p.379.
[relation] complete_smooth_actual_Cartier_Fano_criterion
[source] ToricBaseline20261125
[locator] Toric/FanoPairStatements.lean, IsCartierFano.
[relation] existing_definition_reuse
[status] statement
[scope] Neither a Cartier representative nor a canonical/ample certificate is supplied. The actual glued scheme and structure morphism occur in the conclusion; unused chart-presentation variables are not parameters of this target.
-/
def toricFanoCriterionStatement : Prop :=
  IsComplete fan →
    (IsCartierFano (gluedFanScheme ℂ fan h) (gluedStructureMap ℂ fan h) n ↔
      StrictAnticanonicalSupport fan R)

end Geometric

end Toric.ToricAmplenessBridgeStatements
