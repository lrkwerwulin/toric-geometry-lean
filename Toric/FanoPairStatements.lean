module
public import Toric.CanonicalBoundaryStatements
public import Toric.CartierAmplenessStatements
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
/-!
# Actual anticanonical Fano-pair inputs and their Cartier complement

On an integral scheme, an effective Cartier divisor supplies an actual constant
rational section 1 of O(D). Its actual nonvanishing open is proved to be the
locus where the Cartier germ is 1. This constructs the complement as an open
scheme with its genuine inclusion, without assuming that an abstract support
is closed. Identification with a separately constructed closed subscheme Z(1_D)
and its ideal sheaf remains outside this module.

The Fano input predicates are deliberately fixed over C. Integrality and smooth
relative dimension are actual Mathlib hypotheses; properness is IsProper f.
Anticanonicity is an actual isomorphism O(-D) ~= Omega^n in X.Modules. Ampleness
is the existing concrete Cartier condition that affine nonvanishing opens of
sections of O(nD), n positive, form a basis. Its comparison with generic
invertible-sheaf tensor powers and projective embeddings remains unformalized.
The names IsCartierFano and IsFanoPair refer to this precise project formulation.
No effective divisor is inferred merely from the underlying Fano condition.

The toric bridges explicitly require the prior canonical-gluing and boundary
support conclusions, as well as boundary ampleness where relevant. Under these
named hypotheses the code proves anticanonicity and the Fano-pair condition,
and constructs an actual scheme isomorphism from the Laurent algebra torus to
the Cartier complement, with its inclusion factorization proved. These are
conditional interfaces, not proofs of the prior geometric targets or of SYZ
mirror duality. There are nine actual definitions and seven supporting proofs;
this module adds no new unproved target proposition.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace Toric.FanoPairStatements
open CartierDivisorStatements CartierSheafStatements CartierAmplenessStatements
open GlobalDifferentialStatements
universe u
section General
variable (X : Scheme.{u}) [IsIntegral X]

/-- The actual constant rational section 1 of O(D) for an effective Cartier divisor.

[source] Stacks0C4S
[locator] Definition 31.15.1(2), the canonical section of an effective Cartier divisor.
[relation] derived_rational_section_realization
[source] Stacks01X0
[locator] Lemma 31.15.10(1)-(2), effective divisors and regular sections.
[relation] derived_local_equation_realization
[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), local meromorphic-unit quotient convention.
[relation] definition_implementation
[source] Stacks01X5
[locator] Lemma 31.26.3, the function-field description on integral schemes.
[relation] integral_scheme_specialization
[status] definition
[scope] Effectivity is the actual regularity of chosen local equations. Representative independence transfers it to every representing equation, proving that the constant rational function lies in the previously constructed Cartier section module. This does not assume a section-existence conclusion.
-/
def effectiveCanonicalSection (D : CartierDivisor X) (hD : IsEffectiveCartier X D) :
    cartierSections X D ⊤ :=
  ⟨fun _ => 1, by
    refine ⟨fun _ _ => rfl, ?_⟩
    intro x f hf
    let e := localEquationAt X D x.val
    apply (sameCartierGermRegularIff X x.val f e.equation
      (hf.trans (e.represents x.val e.mem).symm) 1).mpr
    simpa only [mul_one] using hD x.val⟩

/-- The actual nonvanishing open of the effective Cartier canonical section.

[source] Stacks0C4S
[locator] Definition 31.15.1(2), the canonical section of an effective Cartier divisor.
[relation] derived_rational_section_realization
[source] Stacks01X0
[locator] Lemma 31.15.10(1)-(2), effective divisors and regular sections.
[relation] derived_local_equation_realization
[source] Stacks01CY
[locator] Lemma 17.25.10, nonvanishing loci of invertible-sheaf sections.
[relation] local_equation_implementation
[status] definition
[scope] Uses the existing union of basic opens of local regular coefficients, not an assumed openness proof or an unspecified support. The next theorem identifies its points intrinsically.
-/
def effectiveComplementOpen (D : CartierDivisor X) (hD : IsEffectiveCartier X D) : X.Opens :=
  nonvanishingOpen X D (effectiveCanonicalSection X D hD)

/-- The complement open consists precisely of points with trivial Cartier germ.

[source] Stacks0C4S
[locator] Definition 31.15.1(2), the canonical section of an effective Cartier divisor.
[relation] derived_rational_section_realization
[source] Stacks01X0
[locator] Lemma 31.15.10(1)-(2), effective divisors and regular sections.
[relation] derived_local_equation_realization
[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), local meromorphic-unit quotient convention.
[relation] definition_implementation
[source] Stacks01X5
[locator] Lemma 31.26.3, the function-field description on integral schemes.
[relation] integral_scheme_specialization
[source] Stacks01CY
[locator] Lemma 17.25.10, nonvanishing loci of invertible-sheaf sections.
[relation] local_equation_implementation
[status] proved
[scope] The proof reduces the actual section-nonvanishing condition to membership in the image of local-ring units. CartierGerm is multiplicative, so its trivial value is 1. No normality, valuation criterion or support-openness certificate is used.
-/
theorem mem_effectiveComplementOpen_iff (D : CartierDivisor X)
    (hD : IsEffectiveCartier X D) (x : X) :
    x ∈ effectiveComplementOpen X D hD ↔ cartierGerm X D x = 1 := by
  rw [effectiveComplementOpen, mem_nonvanishingOpen_iff]
  change RegularUnitValue X x
    (((localEquationAt X D x).equation : X.functionField) * 1) ↔ _
  rw [mul_one]
  let e := localEquationAt X D x
  rw [← e.represents x e.mem]
  change (∃ v : (X.presheaf.stalk x)ˣ,
    algebraMap (X.presheaf.stalk x) X.functionField (v : X.presheaf.stalk x) =
      (e.equation : X.functionField)) ↔
    quotientGerm X x e.equation = 1
  change (∃ v : (X.presheaf.stalk x)ˣ,
    algebraMap (X.presheaf.stalk x) X.functionField (v : X.presheaf.stalk x) =
      (e.equation : X.functionField)) ↔ (↑e.equation : CartierGerm X x) = 1
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, Units.ext hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, congrArg Units.val hv⟩

/-- The actual open subscheme complementary to the effective Cartier support.

[source] Stacks0C4S
[locator] Definition 31.15.1(2), the canonical section of an effective Cartier divisor.
[relation] derived_rational_section_realization
[source] Stacks01X0
[locator] Lemma 31.15.10(1)-(2), effective divisors and regular sections.
[relation] derived_local_equation_realization
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Restrict.lean, Scheme.Opens.toScheme.
[relation] existing_definition_reuse
[status] definition
[scope] Constructed from effectiveComplementOpen using the existing scheme restriction. This is the open complement in the actual quotient-germ Cartier model. A closed subscheme Z(1_D), its ideal sheaf and the comparison with that model are not constructed here.
-/
def effectiveComplementScheme (D : CartierDivisor X) (hD : IsEffectiveCartier X D) :
    Scheme.{u} := (effectiveComplementOpen X D hD).toScheme

/-- The actual inclusion of the effective Cartier complement into its ambient scheme.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Restrict.lean, Scheme.Opens.ι.
[relation] existing_definition_reuse
[source] Stacks0C4S
[locator] Definition 31.15.1(2), the canonical section of an effective Cartier divisor.
[relation] derived_rational_section_realization
[source] Stacks01X0
[locator] Lemma 31.15.10(1)-(2), effective divisors and regular sections.
[relation] derived_local_equation_realization
[status] definition
[scope] The map is the existing open-subscheme immersion. Its source is the constructed complement scheme.
-/
def effectiveComplementInclusion (D : CartierDivisor X) (hD : IsEffectiveCartier X D) :
    effectiveComplementScheme X D hD ⟶ X := (effectiveComplementOpen X D hD).ι

/-- The actual complement inclusion has precisely the Cartier-trivial range.

[source] Stacks0C4S
[locator] Definition 31.15.1(2), the canonical section of an effective Cartier divisor.
[relation] derived_rational_section_realization
[source] Stacks01X0
[locator] Lemma 31.15.10(1)-(2), effective divisors and regular sections.
[relation] derived_local_equation_realization
[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), local meromorphic-unit quotient convention.
[relation] definition_implementation
[source] Stacks01X5
[locator] Lemma 31.26.3, the function-field description on integral schemes.
[relation] integral_scheme_specialization
[status] proved
[scope] Uses the proved pointwise characterization and the actual open-subscheme inclusion. All points are scheme points; this is not only a statement about complex closed points.
-/
theorem effectiveComplementRange (D : CartierDivisor X) (hD : IsEffectiveCartier X D) :
    Set.range (effectiveComplementInclusion X D hD) = {x | cartierGerm X D x = 1} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (mem_effectiveComplementOpen_iff X D hD y.val).mp y.property
  · intro hx
    exact ⟨⟨x, (mem_effectiveComplementOpen_iff X D hD x).mpr hx⟩, rfl⟩

end General

section Complex
variable (X : Scheme.{0}) [IsIntegral X]
variable (f : X ⟶ Spec (CommRingCat.of ℂ)) (n : ℕ) [SmoothOfRelativeDimension n f]

/-- An actual Cartier divisor is anticanonical when O(-D) is the constructed smooth relative top-form sheaf.

[source] CLS2011
[locator] Theorem 8.2.3, pp.366-367.
[relation] smooth_anticanonical_sheaf_formulation
[source] Stacks0B37
[locator] Section 17.26, unnumbered Determinants paragraph preceding Lemma 17.26.1.
[relation] smooth_top_exterior_convention
[status] definition
[scope] The base is fixed to Spec C, the scheme is integral, and SmoothOfRelativeDimension n f is an explicit Mathlib hypothesis. The condition quantifies an actual X.Modules isomorphism. It is a definition of the input divisor condition, not an assumed mirror or duality object.
-/
def IsAnticanonicalDivisor (D : CartierDivisor X) : Prop :=
  Nonempty (cartierSheaf X (-D) ≅ smoothRelativeCanonicalSheaf f n)

/-- The concrete Cartier-section Fano condition on a smooth integral complex scheme.

[source] CLS2011
[locator] Definition 8.3.1 and its following smooth-case and projectivity discussion, p.379.
[relation] concrete_Cartier_section_definition_with_comparison_pending
[source] Stacks01Q3
[locator] Proposition 28.27.13(1) and (4), ample invertible sheaves and affine nonvanishing bases.
[relation] Cartier_form_pending_tensor_comparison
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Morphisms/Proper.lean, AlgebraicGeometry.IsProper; Mathlib/AlgebraicGeometry/Morphisms/Smooth.lean, SmoothOfRelativeDimension.
[relation] existing_definition_reuse
[status] definition
[scope] Requires the actual IsProper f predicate and an anticanonical Cartier divisor whose positive multiples have actual affine nonvanishing opens forming a topological basis. This project formulation uses O(nD); equivalence with generic tensor-power ampleness and a projective-embedding Fano definition remains unformalized. Effectivity is not inferred from this definition.
-/
def IsCartierFano : Prop :=
  IsProper f ∧ ∃ D : CartierDivisor X,
    IsAnticanonicalDivisor X f n D ∧ CartierAffineBasisAmple X D

/-- A proper smooth integral complex scheme with a specified effective anticanonical Cartier divisor.

[source] CLS2011
[locator] Theorem 8.2.3, pp.366-367.
[relation] smooth_anticanonical_sheaf_formulation
[source] Stacks0B37
[locator] Section 17.26, unnumbered Determinants paragraph preceding Lemma 17.26.1.
[relation] smooth_top_exterior_convention
[source] Stacks0C4S
[locator] Definition 31.15.1(2), the canonical section of an effective Cartier divisor.
[relation] derived_rational_section_realization
[source] Stacks01X0
[locator] Lemma 31.15.10(1)-(2), effective divisors and regular sections.
[relation] derived_local_equation_realization
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Morphisms/Proper.lean, AlgebraicGeometry.IsProper.
[relation] existing_definition_reuse
[status] definition
[scope] The divisor is supplied as actual Cartier data. Its effectivity, the actual canonical-sheaf isomorphism, and properness are separate predicates. No ampleness, simple-normal-crossings condition, symplectic form, SYZ fibration or mirror-duality datum is built into the pair.
-/
def IsEffectiveAnticanonicalPair (D : CartierDivisor X) : Prop :=
  IsProper f ∧ IsEffectiveCartier X D ∧ IsAnticanonicalDivisor X f n D

/-- A specified effective anticanonical pair with concrete Cartier affine-basis ampleness.

[source] CLS2011
[locator] Definition 8.3.1 and its following smooth-case and projectivity discussion, p.379.
[relation] concrete_Cartier_section_definition_with_comparison_pending
[source] Stacks01Q3
[locator] Proposition 28.27.13(1) and (4), ample invertible sheaves and affine nonvanishing bases.
[relation] Cartier_form_pending_tensor_comparison
[source] Stacks0C4S
[locator] Definition 31.15.1(2), the canonical section of an effective Cartier divisor.
[relation] derived_rational_section_realization
[source] Stacks01X0
[locator] Lemma 31.15.10(1)-(2), effective divisors and regular sections.
[relation] derived_local_equation_realization
[status] definition
[scope] This is the precise input-pair interface. Ampleness uses actual sections of O(nD), with the generic tensor-power and projectivity comparison still pending. A given Fano scheme is not silently assigned an effective anticanonical divisor.
-/
def IsFanoPair (D : CartierDivisor X) : Prop :=
  IsEffectiveAnticanonicalPair X f n D ∧ CartierAffineBasisAmple X D

/-- The specified effective Fano-pair condition gives the underlying concrete Cartier Fano condition.

[source] CLS2011
[locator] Definition 8.3.1 and its following smooth-case and projectivity discussion, p.379.
[relation] concrete_Cartier_section_definition_with_comparison_pending
[source] Stacks01Q3
[locator] Proposition 28.27.13(1) and (4), ample invertible sheaves and affine nonvanishing bases.
[relation] Cartier_form_pending_tensor_comparison
[status] proved
[scope] This is logical elimination of the specified divisor witness. It does not prove equivalence with an external projective Fano predicate or prove that an arbitrary fan is Fano.
-/
theorem fanoPairIsFano (D : CartierDivisor X) (hD : IsFanoPair X f n D) :
    IsCartierFano X f n :=
  ⟨hD.1.1, D, hD.1.2.2, hD.2⟩

end Complex

section Toric
open FanoMirrorStatements FanSchemeStatements ToricBoundaryStatements
open CanonicalBoundaryStatements
variable {n : ℕ} (fan : FiniteRationalFan n)
variable (h : HasColimit (chartDiagram ℂ fan))
variable [IsIntegral (gluedFanScheme ℂ fan h)]
variable [IsOpenImmersion (fanTorusInclusion ℂ fan h)]
variable [SmoothOfRelativeDimension n (gluedStructureMap ℂ fan h)]
variable (coords : AdaptedFanCoordinates fan)
variable (ho : chartOpenImmersionStatement ℂ fan h) (hc : chartCoverStatement ℂ fan h)
variable (hu : boundaryEquationsUnitOnOverlapStatement ℂ fan h coords ho)

/-- The fixed toric canonical-gluing conclusion makes the constructed positive boundary anticanonical.

[source] CLS2011
[locator] Theorem 8.2.3, pp.366-367.
[relation] smooth_anticanonical_sheaf_formulation
[source] Stacks0B37
[locator] Section 17.26, unnumbered Determinants paragraph preceding Lemma 17.26.1.
[relation] smooth_top_exterior_convention
[status] proved
[scope] This is a conditional bridge: the previously named canonicalBoundaryGluingStatement is an explicit proof parameter. The theorem extracts its actual isomorphism and checks the double-negative Cartier sign. It does not discharge that global canonical-gluing target.
-/
theorem toricBoundaryAnticanonical
    (hcanonical : canonicalBoundaryGluingStatement ℂ fan h coords ho hc hu) :
    IsAnticanonicalDivisor (gluedFanScheme ℂ fan h) (gluedStructureMap ℂ fan h) n
      (toricBoundaryCartier ℂ fan h coords ho hc hu) := by
  obtain ⟨e, he, hunique⟩ := hcanonical
  change Nonempty (cartierSheaf _ (-(-negativeBoundaryCartier ℂ fan h coords ho hc hu)) ≅ _)
  simpa only [neg_neg] using (show Nonempty (_ ≅ _) from ⟨e⟩)

/-- The canonical, effective and ample toric boundary hypotheses give the actual Fano-pair input condition.

[source] CLS2011
[locator] Definition 8.3.1 and its following smooth-case and projectivity discussion, p.379.
[relation] concrete_Cartier_section_definition_with_comparison_pending
[source] Stacks01Q3
[locator] Proposition 28.27.13(1) and (4), ample invertible sheaves and affine nonvanishing bases.
[relation] Cartier_form_pending_tensor_comparison
[source] CLS2011
[locator] Theorem 8.2.3, pp.366-367.
[relation] smooth_anticanonical_sheaf_formulation
[source] Stacks0B37
[locator] Section 17.26, unnumbered Determinants paragraph preceding Lemma 17.26.1.
[relation] smooth_top_exterior_convention
[source] Stacks0C4S
[locator] Definition 31.15.1(2), the canonical section of an effective Cartier divisor.
[relation] derived_rational_section_realization
[source] Stacks01X0
[locator] Lemma 31.15.10(1)-(2), effective divisors and regular sections.
[relation] derived_local_equation_realization
[status] proved
[scope] Properness and smooth relative dimension are actual Mathlib predicates. The prior canonical-gluing and effectivity/support targets remain explicit hypotheses, as does CartierAffineBasisAmple of the actual boundary. The result is conditional and does not assert that a fan automatically supplies these proofs.
-/
theorem toricBoundaryFanoPair [IsProper (gluedStructureMap ℂ fan h)]
    (hcanonical : canonicalBoundaryGluingStatement ℂ fan h coords ho hc hu)
    (heffective : boundaryCartierEffectivitySupportStatement ℂ fan h coords ho hc hu)
    (hample : CartierAffineBasisAmple (gluedFanScheme ℂ fan h)
      (toricBoundaryCartier ℂ fan h coords ho hc hu)) :
    IsFanoPair (gluedFanScheme ℂ fan h) (gluedStructureMap ℂ fan h) n
      (toricBoundaryCartier ℂ fan h coords ho hc hu) :=
  ⟨⟨inferInstance, heffective.1,
    toricBoundaryAnticanonical fan h coords ho hc hu hcanonical⟩, hample⟩

/-- The constructed effective boundary complement is exactly the actual torus image open.

[source] CLS2011
[locator] Theorem 3.2.6, pp.119-121; Theorem 8.2.3, pp.366-367.
[relation] conditional_boundary_complement_bridge
[source] Stacks0C4S
[locator] Definition 31.15.1(2), the canonical section of an effective Cartier divisor.
[relation] derived_rational_section_realization
[source] Stacks01X0
[locator] Lemma 31.15.10(1)-(2), effective divisors and regular sections.
[relation] derived_local_equation_realization
[status] proved
[scope] Requires the previously named boundaryCartierEffectivitySupportStatement, whose support clause supplies the range equality. The complement itself and its Cartier-trivial characterization were constructed and proved independently above.
-/
theorem toricBoundaryComplementOpen
    (heffective : boundaryCartierEffectivitySupportStatement ℂ fan h coords ho hc hu) :
    effectiveComplementOpen (gluedFanScheme ℂ fan h)
      (toricBoundaryCartier ℂ fan h coords ho hc hu) heffective.1 =
        (fanTorusInclusion ℂ fan h).opensRange := by
  ext x
  exact (mem_effectiveComplementOpen_iff _ _ _ x).trans (heffective.2 x)

/-- The actual algebraic torus is isomorphic to the actual open complement of the Cartier boundary.

[source] CLS2011
[locator] Theorem 3.1.5, pp.107-108; Theorem 3.2.6, pp.119-121.
[relation] conditional_scheme_complement_construction
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/OpenImmersion.lean, IsOpenImmersion.isoOfRangeEq and isoOfRangeEq_hom_fac.
[relation] existing_definition_reuse
[status] definition
[scope] Constructs the scheme isomorphism using the existing equal-range open-immersion theorem. The source is Spec of the actual Laurent group algebra; the target is effectiveComplementScheme. Torus openness and the named effectivity/support proof are explicit.
-/
def toricBoundaryComplementIso
    (heffective : boundaryCartierEffectivitySupportStatement ℂ fan h coords ho hc hu) :
    torusScheme ℂ n ≅ effectiveComplementScheme (gluedFanScheme ℂ fan h)
      (toricBoundaryCartier ℂ fan h coords ho hc hu) heffective.1 := by
  let : IsOpenImmersion (effectiveComplementInclusion (gluedFanScheme ℂ fan h)
      (toricBoundaryCartier ℂ fan h coords ho hc hu) heffective.1) :=
    inferInstanceAs (IsOpenImmersion (effectiveComplementOpen (gluedFanScheme ℂ fan h)
      (toricBoundaryCartier ℂ fan h coords ho hc hu) heffective.1).ι)
  apply IsOpenImmersion.isoOfRangeEq (fanTorusInclusion ℂ fan h)
    (effectiveComplementInclusion (gluedFanScheme ℂ fan h)
      (toricBoundaryCartier ℂ fan h coords ho hc hu) heffective.1)
  rw [effectiveComplementRange]
  ext x
  exact (heffective.2 x).symm

/-- The constructed torus-complement isomorphism respects the actual immersion into the glued fan scheme.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/OpenImmersion.lean, IsOpenImmersion.isoOfRangeEq and isoOfRangeEq_hom_fac.
[relation] existing_definition_reuse
[status] proved
[scope] This verifies the specified morphism, not just abstract existence of an isomorphic scheme. It follows from the existing equal-range open-immersion factorization law.
-/
theorem toricBoundaryComplementIso_fac
    (heffective : boundaryCartierEffectivitySupportStatement ℂ fan h coords ho hc hu) :
    (toricBoundaryComplementIso fan h coords ho hc hu heffective).hom ≫
      effectiveComplementInclusion (gluedFanScheme ℂ fan h)
        (toricBoundaryCartier ℂ fan h coords ho hc hu) heffective.1 =
          fanTorusInclusion ℂ fan h := by
  let : IsOpenImmersion (effectiveComplementInclusion (gluedFanScheme ℂ fan h)
      (toricBoundaryCartier ℂ fan h coords ho hc hu) heffective.1) :=
    inferInstanceAs (IsOpenImmersion (effectiveComplementOpen (gluedFanScheme ℂ fan h)
      (toricBoundaryCartier ℂ fan h coords ho hc hu) heffective.1).ι)
  simp only [toricBoundaryComplementIso, IsOpenImmersion.isoOfRangeEq_hom_fac]

end Toric
end Toric.FanoPairStatements
