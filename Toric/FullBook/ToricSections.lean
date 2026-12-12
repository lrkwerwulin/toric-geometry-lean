module

public import Toric.FullBook.DivisorialSheaves
public import Toric.FullBook.ToricDivisors
public import Toric.ToricSheafComparisonStatements

/-!
# CLS section 4.3: global sections of arbitrary invariant Weil divisors

The section space is the actual order-defined sheaf from DivisorialSheaves,
including non-Cartier Weil divisors. Scalar actions come from the given scheme
structure map, and comparison targets specify the rational value of every
monomial. No Cartier hypothesis is substituted for the Weil-divisor statement.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Toric Toric.FanoMirrorStatements Toric.PolytopeSupportStatements
open Toric.FanSchemeStatements Toric.ToricBoundaryStatements
open Toric.FullBook.WeilDivisors
open Toric.ToricSheafComparisonStatements

namespace Toric.FullBook.ToricSections

universe u
variable {n : ℕ} (k : Type u) [Field k] (fan : FiniteRationalFan n)
variable (h : HasColimit (chartDiagram k fan))
variable [IsIntegral (gluedFanScheme k fan h)] [IsLocallyNoetherian (gluedFanScheme k fan h)]
local notation "XΣ" => gluedFanScheme k fan h

/-- [source] CLS2011 [locator] global sections in section 4.3.
[relation] actual global sections of the order-defined Weil-divisor sheaf.
[status] construction [scope] the divisor may be non-Cartier and need not be invariant. -/
abbrev GlobalSections
    (hDVR : ∀ p : PrimeDivisor XΣ, IsDiscreteValuationRing (primeLocalRing XΣ p))
    (D : Divisor XΣ) := DivisorialSheaves.sections XΣ hDVR D ⊤

/-- [source] CLS2011 [locator] the complex vector space of global sections in section 4.3.
[relation] scalars act through the actual structure morphism to Spec k.
[status] construction [scope] restriction of scalars is applied to the existing global-section module. -/
instance globalSectionModule
    (hDVR : ∀ p : PrimeDivisor XΣ, IsDiscreteValuationRing (primeLocalRing XΣ p))
    (D : Divisor XΣ) : Module k (GlobalSections k fan h hDVR D) :=
  Module.compHom _ (fanGlobalCoefficientMap k fan h)

/-- [source] CLS2011 [locator] rational-function realization of sections, equation (4.0.6) and section 4.3.
[relation] the actual k-linear rational-value map on global sections.
[status] construction [scope] the generic point only reads the constant rational value; it does not select an arbitrary field isomorphism. -/
def globalValue
    (hDVR : ∀ p : PrimeDivisor XΣ, IsDiscreteValuationRing (primeLocalRing XΣ p))
    (D : Divisor XΣ) : GlobalSections k fan h hDVR D →ₗ[k] XΣ.functionField where
  toFun s := s.val ⟨genericPoint XΣ,trivial⟩
  map_add' _ _ := rfl
  map_smul' r s := by
    let x := genericPoint XΣ
    letI : Nonempty (⊤ : XΣ.Opens) := ⟨⟨x,trivial⟩⟩
    change Toric.CartierSheafStatements.sectionGermFunction XΣ ⊤
        (fanGlobalCoefficientMap k fan h r) ⟨x,trivial⟩ * s.val ⟨x,trivial⟩ =
      (XΣ.presheaf.germ ⊤ x trivial (fanGlobalCoefficientMap k fan h r)) * s.val ⟨x,trivial⟩
    congr 1
    exact XΣ.algebraMap_germ_eq_germToFunctionField
      (show x ∈ (⊤ : XΣ.Opens) from trivial) (fanGlobalCoefficientMap k fan h r)

/-- [source] CLS2011 [locator] inclusion of global sections in rational functions, section 4.3.
[relation] the constructed value map loses no actual global section.
[status] proved construction [scope] follows from the defining constancy condition. -/
theorem globalValue_injective
    (hDVR : ∀ p : PrimeDivisor XΣ, IsDiscreteValuationRing (primeLocalRing XΣ p))
    (D : Divisor XΣ) : Function.Injective (globalValue k fan h hDVR D) := by
  intro s t he
  apply Subtype.ext
  funext x
  exact (s.property.1 x ⟨genericPoint XΣ,trivial⟩).trans
    (he.trans (t.property.1 x ⟨genericPoint XΣ,trivial⟩).symm)

variable (R : RayEnumeration fan) (hρ : rayCodimensionStatement k fan h R)
variable [IsOpenImmersion (fanTorusInclusion k fan h)]

/-- [source] CLS2011 [locator] the summation condition in Proposition 4.3.2.
[relation] the actual characters whose principal divisor plus the prescribed invariant divisor is effective.
[status] definition [scope] effectiveness is checked at every actual scheme point. -/
def allowedCharacters (a : DivisorCoefficients R) : Set (Lattice n) :=
  {m | ∀ x : XΣ,
    0 ≤ Scheme.ord (rationalCharacterUnit k (fanTorusInclusion k fan h) m : XΣ.functionField) x +
      (ToricDivisors.invariantDivisorMap k fan h R hρ a).val x}

/-- [source] CLS2011 [locator] Proposition 4.3.2.
[relation] the direct sum of allowed characters identifies with the actual order-defined global sections.
[status] statement; unproved [scope] the comparison fixes the rational value of each monomial basis vector. -/
def characterExpansionStatement
    (hDVR : ∀ p : PrimeDivisor XΣ, IsDiscreteValuationRing (primeLocalRing XΣ p))
    (a : DivisorCoefficients R) : Prop :=
  ∃ e : (allowedCharacters k fan h R hρ a →₀ k) ≃ₗ[k]
      GlobalSections k fan h hDVR (ToricDivisors.invariantDivisorMap k fan h R hρ a),
    ∀ m : allowedCharacters k fan h R hρ a,
      globalValue k fan h hDVR _ (e (Finsupp.single m 1)) =
        (rationalCharacterUnit k (fanTorusInclusion k fan h) m.val : XΣ.functionField)

/-- [source] CLS2011 [locator] equation (4.3.2) and Proposition 4.3.3.
[relation] the effective-character condition is exactly the lattice-point inequality system.
[status] statement; unproved [scope] includes orders outside the boundary, not merely the ray pairings. -/
def exponentCriterionStatement (a : DivisorCoefficients R) : Prop :=
  allowedCharacters k fan h R hρ a = {m : Lattice n | realize m ∈ coefficientPolyhedron R a}

/-- [source] CLS2011 [locator] Proposition 4.3.3.
[relation] the actual global section space has the prescribed lattice-point monomial basis.
[status] statement; unproved [scope] all invariant Weil divisors are allowed, including non-Cartier ones. -/
def polyhedronExpansionStatement
    (hDVR : ∀ p : PrimeDivisor XΣ, IsDiscreteValuationRing (primeLocalRing XΣ p))
    (a : DivisorCoefficients R) : Prop :=
  ∃ e : ({m : Lattice n // realize m ∈ coefficientPolyhedron R a} →₀ k) ≃ₗ[k]
      GlobalSections k fan h hDVR (ToricDivisors.invariantDivisorMap k fan h R hρ a),
    ∀ m : {m : Lattice n // realize m ∈ coefficientPolyhedron R a},
      globalValue k fan h hDVR _ (e (Finsupp.single m 1)) =
        (rationalCharacterUnit k (fanTorusInclusion k fan h) m.val : XΣ.functionField)

/-- [source] CLS2011 [locator] Laurent polynomial form of Proposition 4.3.3.
[relation] the supported Laurent module identifies with the same actual global sections, preserving rational values.
[status] statement; unproved [scope] no freeness conclusion or Cartier presentation is supplied as input. -/
def supportedLaurentComparisonStatement
    (hDVR : ∀ p : PrimeDivisor XΣ, IsDiscreteValuationRing (primeLocalRing XΣ p))
    (a : DivisorCoefficients R) : Prop :=
  ∃ e : Toric.DivisorialModuleStatements.sectionModule (k := k) R a ≃ₗ[k]
      GlobalSections k fan h hDVR (ToricDivisors.invariantDivisorMap k fan h R hρ a),
    ∀ p, globalValue k fan h hDVR _ (e p) = rationalLaurentAlgHom k fan h p.val

/-- [source] CLS2011 [locator] Proposition 4.3.8(a).
[relation] the canonical field-to-global-regular-functions map is bijective for a complete fan.
[status] statement; unproved [scope] the structure map, not an arbitrary algebra isomorphism, is specified. -/
def completeRegularFunctionsStatement : Prop :=
  IsComplete fan → Function.Bijective (fanGlobalCoefficientMap k fan h)

/-- [source] CLS2011 [locator] Proposition 4.3.8(b).
[relation] the actual coefficient polyhedron is compact and convex for a complete fan.
[status] statement; unproved [scope] emptiness is allowed; no existence of lattice points is assumed. -/
def completePolytopeStatement (a : DivisorCoefficients R) : Prop :=
  IsComplete fan → IsCompact (coefficientPolyhedron R a) ∧ Convex ℝ (coefficientPolyhedron R a)

/-- [source] CLS2011 [locator] Proposition 4.3.8(c).
[relation] every actual Weil-divisor global section space is finite-dimensional for a complete fan.
[status] statement; unproved [scope] the divisor need not be invariant or Cartier. -/
def completeFiniteDimensionalStatement
    (hDVR : ∀ p : PrimeDivisor XΣ, IsDiscreteValuationRing (primeLocalRing XΣ p))
    (D : Divisor XΣ) : Prop :=
  IsComplete fan → FiniteDimensional k (GlobalSections k fan h hDVR D)

end Toric.FullBook.ToricSections
