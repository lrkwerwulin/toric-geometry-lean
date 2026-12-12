module
public import Toric.ToricBoundaryStatements
public import Toric.CartierPresentationStatements
public import Toric.CartierWeilStatements

/-!
# Toric local integral data and actual Cartier divisors

A combinatorial local part m_sigma satisfying <m_sigma,v_rho>=-a_rho
corresponds to the divisor equation chi^(-m_sigma). This module keeps that
sign explicit and uses the actual rational-character map and actual chart
open sets. The cover and local-unit comparison targets remain visible inputs
to the conditional assembly, not hidden fields of the original fan.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace Toric.ToricCartierStatements

open FanoMirrorStatements PolytopeSupportStatements FanSchemeStatements
open ToricBoundaryStatements CartierDivisorStatements CartierPresentationStatements
open CartierWeilStatements

universe u
variable {n : ℕ}
variable (k : Type u) [Field k] (fan : FiniteRationalFan n)
variable (h : HasColimit (chartDiagram k fan))
local notation "XΣ" => gluedFanScheme k fan h

/-- The image open of the actual affine chart map.

[source] CLS2011
[locator] Theorem 3.1.5 and gluing construction, pp.106-108.
[relation] field-generalized scheme construction
[status] definition; actual object, map or predicate.
[scope] The separately stated open-immersion theorem is explicit; the set is the range of the prescribed chart, not an arbitrary open.
-/
def chartOpen (ho : chartOpenImmersionStatement k fan h) (C : ConeIndex fan) : XΣ.Opens :=
  letI : IsOpenImmersion (chartInclusion k fan h C) := ho C
  (chartInclusion k fan h C).opensRange

/-- The actual image opens cover once the chart coverage theorem is given.

[source] CLS2011
[locator] Theorem 3.1.5 and gluing construction, pp.106-108.
[relation] field-generalized scheme construction
[status] proved; supporting construction law.
[scope] This converts the independently stated pointwise chart coverage to the open-cover representation needed for Cartier equations.
-/
theorem chartOpenCover (ho : chartOpenImmersionStatement k fan h)
    (hc : chartCoverStatement k fan h) (x : XΣ) :
    ∃ C, x ∈ chartOpen k fan h ho C := by
  obtain ⟨C, y, hy⟩ := hc x
  refine ⟨C, ?_⟩
  let : IsOpenImmersion (chartInclusion k fan h C) := ho C
  change x ∈ Set.range (chartInclusion k fan h C)
  exact ⟨y, hy⟩

/-- The actual nonzero rational equation prescribed by a toric integral local part.

[source] CLS2011
[locator] Theorem 4.2.8(c)-(d) and its local-equation proof, pp.181-182.
[relation] field-generalized scheme construction
[status] definition; actual object, map or predicate.
[scope] The exponent is minus m_sigma because the stored support data pairs with each ray as minus its divisor coefficient.
-/
def localCharacterEquation (R : RayEnumeration fan) (a : DivisorCoefficients R)
    (data : LocalCartierData fan R a) [IsIntegral XΣ]
    [IsOpenImmersion (fanTorusInclusion k fan h)] (C : ConeIndex fan) : XΣ.functionFieldˣ :=
  rationalCharacterUnit k (fanTorusInclusion k fan h) (-data.linearPart C)

/-- The prescribed rational local equations differ by actual regular units on chart overlaps.

[source] CLS2011
[locator] Theorem 4.2.8(c)-(d) and its local-equation proof, pp.181-182.
[relation] field-generalized derived comparison
[status] statement; target proposition defined, no proof supplied.
[scope] The condition concerns the local-ring unit subgroup on the glued scheme; it is the missing geometric comparison, not a condition silently included in LocalCartierData.
-/
def localEquationsUnitOnOverlapStatement (R : RayEnumeration fan)
    (a : DivisorCoefficients R) (data : LocalCartierData fan R a)
    [IsIntegral XΣ] [IsOpenImmersion (fanTorusInclusion k fan h)]
    (ho : chartOpenImmersionStatement k fan h) : Prop :=
  ∀ C D : ConeIndex fan,
    UnitOn XΣ (chartOpen k fan h ho C ⊓ chartOpen k fan h ho D)
      (localCharacterEquation k fan h R a data C / localCharacterEquation k fan h R a data D)

/-- The actual open-cover equation presentation from toric local data and named geometric comparison proofs.

[source] CLS2011
[locator] Theorem 4.2.8(c)-(d) and its local-equation proof, pp.181-182.
[relation] field-generalized scheme construction
[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] actual Cartier germ model and cover-data implementation
[status] definition; actual object, map or predicate.
[scope] Existence of the colimit, chart openness, chart coverage and overlap-unit comparison remain visible parameters; no target theorem is converted into an axiom.
-/
def toricCartierPresentation (R : RayEnumeration fan) (a : DivisorCoefficients R)
    (data : LocalCartierData fan R a) [IsIntegral XΣ]
    [IsOpenImmersion (fanTorusInclusion k fan h)]
    (ho : chartOpenImmersionStatement k fan h) (hc : chartCoverStatement k fan h)
    (hu : localEquationsUnitOnOverlapStatement k fan h R a data ho) :
    CartierPresentation XΣ (ConeIndex fan) where
  opens := chartOpen k fan h ho
  equation := localCharacterEquation k fan h R a data
  covers := chartOpenCover k fan h ho hc
  overlap C D x hxC hxD := hu C D x ⟨hxC, hxD⟩

/-- The actual Cartier divisor assembled from the prescribed rational character equations.

[source] CLS2011
[locator] Theorem 4.2.8(c)-(d) and its local-equation proof, pp.181-182.
[relation] field-generalized scheme construction
[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] actual Cartier germ model and cover-data implementation
[status] definition; actual object, map or predicate.
[scope] This is a concrete conditional construction in the Cartier germ group. The geometric theorem inputs are named and independently stated.
-/
def toricCartierDivisor (R : RayEnumeration fan) (a : DivisorCoefficients R)
    (data : LocalCartierData fan R a) [IsIntegral XΣ]
    [IsOpenImmersion (fanTorusInclusion k fan h)]
    (ho : chartOpenImmersionStatement k fan h) (hc : chartCoverStatement k fan h)
    (hu : localEquationsUnitOnOverlapStatement k fan h R a data ho) : CartierDivisor XΣ :=
  fromPresentation XΣ (toricCartierPresentation k fan h R a data ho hc hu)

/-- The assembled divisor has exactly the intended local character equations.

[source] CLS2011
[locator] Theorem 4.2.8(c)-(d) and its local-equation proof, pp.181-182.
[relation] field-generalized scheme construction
[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] actual Cartier germ model and cover-data implementation
[status] proved; supporting construction law.
[scope] The assembly law is proved from the constructed presentation, with the same explicit geometric inputs.
-/
theorem toricCartier_represents (R : RayEnumeration fan) (a : DivisorCoefficients R)
    (data : LocalCartierData fan R a) [IsIntegral XΣ]
    [IsOpenImmersion (fanTorusInclusion k fan h)]
    (ho : chartOpenImmersionStatement k fan h) (hc : chartCoverStatement k fan h)
    (hu : localEquationsUnitOnOverlapStatement k fan h R a data ho) (C : ConeIndex fan) :
    RepresentsOn XΣ (toricCartierDivisor k fan h R a data ho hc hu)
      (chartOpen k fan h ho C) (localCharacterEquation k fan h R a data C) :=
  fromPresentation_represents XΣ (toricCartierPresentation k fan h R a data ho hc hu) C

/-- A rational character is regular on the chart exactly when its exponent lies in the dual cone.

[source] CLS2011
[locator] Section 4.3, character regularity and equation (4.3.1), p.189; affine chart ring, Theorem 1.2.18, p.30.
[relation] field-generalized scheme construction
[status] statement; target proposition defined, no proof supplied.
[scope] The left side is membership in the actual local rings on the actual chart image; the right side is the original geometric dual cone.
-/
def characterRegularOnChartStatement [IsIntegral XΣ]
    [IsOpenImmersion (fanTorusInclusion k fan h)]
    (ho : chartOpenImmersionStatement k fan h) (C : ConeIndex fan) (m : Lattice n) : Prop :=
  RegularOn XΣ (chartOpen k fan h ho C)
    (rationalCharacterUnit k (fanTorusInclusion k fan h) m : XΣ.functionField) ↔
      realize m ∈ dualCone C.val

/-- A rational character is a unit on the chart exactly when its exponent annihilates the cone.

[source] CLS2011
[locator] Theorem 4.2.8, proof and uniqueness modulo the cone annihilator, p.181.
[relation] field-generalized scheme construction
[status] statement; target proposition defined, no proof supplied.
[scope] This compares actual local units to the cone-annihilator condition, without defining either side by the other.
-/
def characterUnitOnChartStatement [IsIntegral XΣ]
    [IsOpenImmersion (fanTorusInclusion k fan h)]
    (ho : chartOpenImmersionStatement k fan h) (C : ConeIndex fan) (m : Lattice n) : Prop :=
  UnitOn XΣ (chartOpen k fan h ho C)
    (rationalCharacterUnit k (fanTorusInclusion k fan h) m) ↔
      ∀ v ∈ C.val, realPairing (realize m) v = 0

/-- The assembled Cartier divisor has the prescribed invariant Weil coefficients at all points.

[source] CLS2011
[locator] Theorem 4.2.8, pp.181-182; Propositions 4.1.1-4.1.2, p.171.
[relation] field-generalized scheme construction
[status] statement; target proposition defined, no proof supplied.
[scope] Uses the independently constructed Cartier-to-Weil order map and actual coefficient cycle; no local-finiteness premise is needed for a pointwise identity.
-/
def toricCartierCoefficientStatement (R : RayEnumeration fan)
    (a : DivisorCoefficients R) (data : LocalCartierData fan R a)
    [IsIntegral XΣ] [IsLocallyNoetherian XΣ]
    [IsOpenImmersion (fanTorusInclusion k fan h)]
    (ho : chartOpenImmersionStatement k fan h) (hc : chartCoverStatement k fan h)
    (hu : localEquationsUnitOnOverlapStatement k fan h R a data ho) : Prop :=
  ∀ x : XΣ, cartierCoefficient XΣ (toricCartierDivisor k fan h R a data ho hc hu) x =
    coefficientCycle k fan h R a x

/-- The actual Cartier cycle of the assembled divisor equals the prescribed ray cycle.

[source] CLS2011
[locator] Theorem 4.2.8, pp.181-182; Propositions 4.1.1-4.1.2, p.171.
[relation] field-generalized scheme construction
[status] statement; target proposition defined, no proof supplied.
[scope] Cycle-level interface to the coefficient formula; the local-finiteness proof for the left side remains explicit.
-/
def toricCartierWeilStatement (R : RayEnumeration fan)
    (a : DivisorCoefficients R) (data : LocalCartierData fan R a)
    [IsIntegral XΣ] [IsLocallyNoetherian XΣ]
    [IsOpenImmersion (fanTorusInclusion k fan h)]
    (ho : chartOpenImmersionStatement k fan h) (hc : chartCoverStatement k fan h)
    (hu : localEquationsUnitOnOverlapStatement k fan h R a data ho)
    (hLF : LocallyFiniteSupport (cartierCoefficient XΣ
      (toricCartierDivisor k fan h R a data ho hc hu))) : Prop :=
  cartierCycle XΣ (toricCartierDivisor k fan h R a data ho hc hu) hLF =
    coefficientCycle k fan h R a

/-- Different integral local parts for the same coefficients assemble to the same Cartier divisor.

[source] CLS2011
[locator] Theorem 4.2.8(c) and uniqueness modulo M(sigma), p.181.
[relation] field-generalized scheme construction
[status] statement; target proposition defined, no proof supplied.
[scope] The local data is nonunique on lower-dimensional cones; the statement compares the resulting actual divisors.
-/
def toricCartierChoiceIndependenceStatement (R : RayEnumeration fan)
    (a : DivisorCoefficients R) (data data' : LocalCartierData fan R a)
    [IsIntegral XΣ] [IsOpenImmersion (fanTorusInclusion k fan h)]
    (ho : chartOpenImmersionStatement k fan h) (hc : chartCoverStatement k fan h)
    (hu : localEquationsUnitOnOverlapStatement k fan h R a data ho)
    (hu' : localEquationsUnitOnOverlapStatement k fan h R a data' ho) : Prop :=
  toricCartierDivisor k fan h R a data ho hc hu =
    toricCartierDivisor k fan h R a data' ho hc hu' 

/-- The actual invariant cycle is represented by a Cartier divisor exactly when the ray equations have integral local solutions.

[source] CLS2011
[locator] Theorem 4.2.8(c)-(d) and its local-equation proof, pp.181-182.
[relation] field-generalized scheme reformulation
[status] statement; target proposition defined, no proof supplied.
[scope] This is the full geometric/combinatorial Cartier criterion in the constructed scheme model. Neither Cartier representability nor integral local equations is defined by the other.
-/
def invariantCycleCartierCriterionStatement (R : RayEnumeration fan)
    (a : DivisorCoefficients R) [IsIntegral XΣ] [IsLocallyNoetherian XΣ] : Prop :=
  (∃ D : CartierDivisor XΣ, ∀ x : XΣ,
    cartierCoefficient XΣ D x = coefficientCycle k fan h R a x) ↔
      HasIntegralLocalEquations fan R a

/-- The actual ray boundary is Cartier exactly when the all-one coefficients admit integral local equations.

[source] CLS2011
[locator] Theorem 4.2.8, p.181, specialized to all coefficients one; Proposition 8.2.12, p.373, for the anticanonical motivation.
[relation] specialization
[status] statement; target proposition defined, no proof supplied.
[scope] This establishes a future Cartierness interface for the boundary, not its identification with the anticanonical class.
-/
def boundaryCartierCriterionStatement (R : RayEnumeration fan)
    [IsIntegral XΣ] [IsLocallyNoetherian XΣ] : Prop :=
  (∃ D : CartierDivisor XΣ, ∀ x : XΣ,
    cartierCoefficient XΣ D x = boundaryCycle k fan h R x) ↔
      HasIntegralLocalEquations fan R (fun _ => 1)

/-- Smooth integral-basis cones make every invariant coefficient cycle Cartier.

[source] CLS2011
[locator] Theorem 4.2.8(c), p.181; Proposition 4.2.6, pp.179-180.
[relation] field-generalized scheme construction
[status] statement; target proposition defined, no proof supplied.
[scope] The premise is the existing combinatorial smooth-cone condition; scheme smoothness is a distinct comparison target.
-/
def smoothInvariantCycleCartierStatement (R : RayEnumeration fan)
    (a : DivisorCoefficients R) [IsIntegral XΣ] [IsLocallyNoetherian XΣ] : Prop :=
  FanoMirrorStatements.IsSmooth fan →
    ∃ D : CartierDivisor XΣ, ∀ x : XΣ,
      cartierCoefficient XΣ D x = coefficientCycle k fan h R a x

end Toric.ToricCartierStatements
