module

public import Toric.FullBook.ConeQuotientCharacters
public import Toric.FullBook.PolyhedronProjComparison

/-! # The quotient-lattice affine base of a polyhedron's normal fan -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.PolyhedronQuotientBase

open Toric.FanSchemeStatements Toric.ConeMorphismStatements Toric.FanoMirrorStatements
open Toric.PolytopeSupportStatements
open PolyhedronConeLattice PolyhedronFanProjection

variable {n : ℕ} (H : Polyhedra.HalfspacePresentation n) (A : PolyhedronFanProjection.Data H)

/-- [source] CLS2011 [locator] support C dual before Theorem 7.1.10; beginning of section 7.2.
[relation] the actual conical hull of the union of normal-fan cones.
[status] construction [scope] equality with the union is separately stated, not assumed for an arbitrary fan. -/
def supportCone : Cone n := PointedCone.hull ℝ (fanSupport A.fan)

/-- [source] CLS2011 [locator] Theorem 7.1.6 and the affine-base construction.
[relation] the support union is a rational cone and the hull adds no points.
[status] statement; unproved [scope] A specifies the actual normal fan of a full-dimensional lattice polyhedron. -/
def supportStatement : Prop := RationalPolyhedral (supportCone H A) ∧
  (supportCone H A : Set (RealSpace n)) = fanSupport A.fan

/-- [source] CLS2011 [locator] N_P=N/(W intersect N).
[relation] the actual quotient lattice of the normal-fan support cone.
[status] construction [scope] uses the whole integral lineality subgroup. -/
abbrev QuotientLattice := ConeLinealityQuotient.LatticeQuotient (supportCone H A)

/-- [source] CLS2011 [locator] sigma_P in the quotient space.
[relation] the actual quotient cone of the normal-fan support.
[status] construction [scope] no complement or basis is selected. -/
abbrev quotientCone := ConeLinealityQuotient.quotientCone (supportCone H A)

/-- [source] CLS2011 [locator] U_P, affine toric variety of sigma_P.
[relation] spectrum of the nonnegative integral characters of the actual quotient lattice.
[status] construction [scope] positivity is on original integral support-cone points, with the rational-cone comparison stated in ConeQuotientCharacters. -/
abbrev base := ConeQuotientCharacters.affineBase (supportCone H A)

/-- [source] CLS2011 [locator] (S_P)_0=C[C intersect M] after Theorem 7.1.13.
[relation] a semigroup isomorphism between the recession lattice points and the dual of the support, fixing every ambient exponent.
[status] structure definition [scope] no arbitrary isomorphism or dimension-only comparison is allowed. -/
structure RecessionComparison where
  equiv : recessionMonoid H ≃+ dualSemigroup (supportCone H A)
  exponent : ∀ m : recessionMonoid H, (equiv m).val = m.val

/-- [source] CLS2011 [locator] the equality of dual cones after Theorem 7.1.13.
[relation] existence of the exact-exponent recession comparison.
[status] statement; unproved [scope] follows from the geometric support-duality theorem, which is not assumed as data. -/
def recessionComparisonStatement : Prop := Nonempty (RecessionComparison H A)

/-- [source] CLS2011 [locator] coordinate ring of U_P after Theorem 7.1.13.
[relation] the actual map from recession characters to quotient-lattice characters.
[status] construction [scope] combines the fixed exponent comparison with canonical character descent. -/
def coordinateMap (E : RecessionComparison H A) : PolyhedronConeAlgebra.RecessionRing H →ₐ[ℂ]
    ConeQuotientCharacters.QuotientAlgebra (supportCone H A) :=
  (ConeQuotientCharacters.algebraMap (supportCone H A)).comp (algebraMapOf E.equiv.toAddMonoidHom)

/-- [source] CLS2011 [locator] Spec((S_P)_0)=U_P after Theorem 7.1.13.
[relation] the actual contravariant spectrum map induced by the specified character comparison.
[status] construction [scope] the direction is from the quotient-character spectrum to the recession spectrum. -/
def baseMap (E : RecessionComparison H A) : base H A ⟶ PolyhedronConeAlgebra.affineBase H :=
  Spec.map (CommRingCat.ofHom (coordinateMap H A E).toRingHom)

/-- [source] CLS2011 [locator] the affine-base identification after Theorem 7.1.13.
[relation] the exact character-induced base map is an isomorphism.
[status] statement; unproved [scope] states existence of the exponent comparison as well as the isomorphism property. -/
def baseComparisonStatement : Prop := ∃ E : RecessionComparison H A, IsIso (baseMap H A E)

variable (hR : RecessionCompatible H A) (hX : HasColimit (chartDiagram ℂ A.fan))

/-- [source] CLS2011 [locator] X_P to U_P before Theorem 7.1.10.
[relation] transport the constructed recession-character projection to the actual quotient-lattice base.
[status] construction [scope] the base isomorphism is an explicit proof argument until baseComparisonStatement is proved. -/
def projection (E : RecessionComparison H A) (hE : IsIso (baseMap H A E)) :
    PolyhedronFanProjection.space H A hX ⟶ base H A :=
  letI := hE
  PolyhedronFanProjection.projection H A hR hX ≫ inv (baseMap H A E)

/-- [source] CLS2011 [locator] the base triangle in the two descriptions of phi.
[relation] the transported morphism recovers the original recession-character projection.
[status] proved [scope] a compatibility identity conditional only on the specified base isomorphism. -/
theorem projection_base (E : RecessionComparison H A) (hE : IsIso (baseMap H A E)) :
    projection H A hR hX E hE ≫ baseMap H A E = PolyhedronFanProjection.projection H A hR hX := by
  letI := hE
  simp [projection]

end Toric.FullBook.PolyhedronQuotientBase
