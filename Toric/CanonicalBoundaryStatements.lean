module
public import Toric.GlobalDifferentialStatements
public import Toric.CartierSheafStatements
public import Toric.ToricCartierStatements
public import Toric.ToricSheafComparisonProofs
public import Mathlib.LinearAlgebra.Determinant

/-!
# Actual smooth toric canonical and boundary comparison maps

An explicit integral basis and boundary-coordinate subset for every fan cone
provide actual regular coordinate sections on the actual chart image opens.
The global relative derivation acts on those sections. Their ordered exterior
wedge is corrected by the inverse determinant unit of the dual character basis
and by inverse torus-factor coordinate units. The resulting regular top form
is (product of boundary coordinates) times one fixed standard torus log volume.

The local Cartier equation is the inverse boundary-character product. The
actual Cartier local trivialization followed by the actual section morphism
therefore gives a specific O(-boundary) -> Omega^n map on each chart. Neither
frame invertibility nor any desired canonical isomorphism is constructor data.
Coordinate-character compatibility and chart/base compatibility are proved.

Seven substantive targets remain: fixed relative smooth dimension, overlap-unit
comparison, local canonical invertibility, agreement of the prescribed arrows
on overlaps, their unique global isomorphism, the negative boundary coefficient
formula, and effectivity/support of the positive boundary. The global isomorphism
target is between actual X.Modules objects and must restrict to the fixed local
maps. Smooth relative dimension, chart openness, cover, integrality and torus
openness remain explicit; local Noetherianity is included for Cartier orders.

The main source is CLS2011 Theorem 8.2.3 and its proof, pp.366-367, together with
its explicit smooth-chart coordinates on p.359 and the character valuations on
p.171. Arbitrary-field versions and the chosen Lean implementations are marked
as derived generalizations. Nothing here proves Fano ampleness or SYZ duality.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

namespace Toric.CanonicalBoundaryStatements
open FanoMirrorStatements PolytopeSupportStatements FanSchemeStatements
open ToricBoundaryStatements CartierDivisorStatements CartierPresentationStatements
open CartierSheafStatements ToricCartierStatements GlobalDifferentialStatements
open SmoothChartDifferentialStatements DifferentialStatements

universe u
variable {n : ℕ}

/-- Explicit integral bases and boundary-coordinate subsets for every cone.

[source] CLS2011
[locator] Example 1.2.21, p.31; Theorem 8.1.1, affine-chart proof, p.359.
[relation] explicit_smooth_coordinate_implementation
[source] CLS2011
[locator] Definition 1.2.16(a), p.30; Theorem 3.1.19(a), p.113.
[relation] basis_subset_smoothness_data
[status] definition
[scope] The fields are primitive coordinate data and the actual cone equality. They do not store differential-frame invertibility, canonical-sheaf isomorphisms, or scheme-smoothness conclusions.
-/
structure AdaptedFanCoordinates (fan : FiniteRationalFan n) where
  basis : ConeIndex fan → Module.Basis (Fin n) ℤ (Lattice n)
  boundary : ConeIndex fan → Finset (Fin n)
  cone_eq : ∀ C, C.val = basisCone (basis C) (boundary C)

/-- The actual adapted coordinate data chosen from the existing smooth-fan predicate.

[source] CLS2011
[locator] Definition 1.2.16(a), p.30, applied cone by cone.
[relation] existing_combinatorial_definition_elimination
[status] definition
[scope] Classical choice extracts precisely the basis and subset witnesses already present in SmoothLatticeCone. No geometric target is used as a constructor hypothesis.
-/
def adaptedCoordinatesOfSmooth (fan : FiniteRationalFan n)
    (hs : FanoMirrorStatements.IsSmooth fan) : AdaptedFanCoordinates fan where
  basis C := Classical.choose (hs C.val C.property)
  boundary C := Classical.choose (Classical.choose_spec (hs C.val C.property))
  cone_eq C := Classical.choose_spec (Classical.choose_spec (hs C.val C.property))

/-- The actual inverse determinant unit relating the dual character basis to the fixed standard lattice basis.

[source] CLS2011
[locator] Equation (8.1.1), p.358; Theorem 8.1.1, affine-chart proof, p.359; Proposition 8.2.1, p.366; Theorem 8.2.3, proof, pp.366-367.
[relation] derived_fixed_volume_canonical_comparison
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/Determinant.lean, Module.Basis.isUnit_det and Module.Basis.det; Mathlib/Algebra/Group/Units/Defs.lean, IsUnit.unit.
[relation] existing_definition_reuse
[status] definition
[scope] Uses the proved integral-basis determinant unit. The inverse is essential: it normalizes every ordered local logarithmic wedge to the same standard torus volume. Wedge order is always Fin n.
-/
def orientationUnit (b : Module.Basis (Fin n) ℤ (Lattice n)) : ℤˣ :=
  ((Pi.basisFun ℤ (Fin n)).isUnit_det (characterDualBasis b)).unit⁻¹

variable (k : Type u) [Field k] (fan : FiniteRationalFan n)
variable (h : HasColimit (chartDiagram k fan))
local notation "XΣ" => gluedFanScheme k fan h
local notation "fΣ" => gluedStructureMap k fan h

variable (coords : AdaptedFanCoordinates fan)

/-- The actual coordinate-algebra isomorphism induced by the prescribed cone equality.

[source] CLS2011
[locator] Example 1.2.21, p.31; Theorem 8.1.1, affine-chart proof, p.359.
[relation] explicit_smooth_coordinate_implementation
[source] Mathlib401d
[locator] Mathlib/CategoryTheory/EqToHom.lean, CategoryTheory.eqToIso.
[relation] existing_definition_reuse
[status] definition
[scope] Transports the complete semigroup-algebra ring object along cone_eq. The source is the actual basis-subset smooth-chart algebra and the target is the original cone-coordinate algebra.
-/
def chartAlgebraIso (C : ConeIndex fan) :
    CommRingCat.of (ChartAlgebra k (coords.basis C) (coords.boundary C)) ≅
      CommRingCat.of (coneAlgebra k C.val) :=
  eqToIso (congrArg (fun D => CommRingCat.of (coneAlgebra k D)) (coords.cone_eq C).symm)

/-- The transported coordinate has exactly its prescribed Laurent-character exponent.

[source] CLS2011
[locator] Equation (1.1.1), p.11; Theorem 1.2.18, pp.30-31.
[relation] coordinate_monomial_verification
[source] ToricBaseline20261106
[locator] Toric/Semigroup.lean, Toric.algebraMapOf_chi.
[relation] existing_theorem_specialization
[status] proved
[scope] This supporting identity is proved by equality transport and the existing semigroup-algebra monomial formula. It removes a possible ambiguity in how local coordinate bases meet the fixed global character lattice.
-/
theorem chartAlgebraIso_character (C : ConeIndex fan) (i : Fin n) :
    DivisorialModuleStatements.coneCoordinateInclusion C.val
      ((chartAlgebraIso k fan coords C).hom
        (chartCoordinate k (coords.basis C) (coords.boundary C) i)) =
      (chi (characterDualBasis (coords.basis C) i) : AddMonoidAlgebra k (Lattice n)) := by
  have transport (D : Cone n) (b : Module.Basis (Fin n) ℤ (Lattice n))
      (s : Finset (Fin n)) (heq : D = basisCone b s) :
      DivisorialModuleStatements.coneCoordinateInclusion D
        ((eqToIso (congrArg (fun E => CommRingCat.of (coneAlgebra k E)) heq.symm)).hom
          (chartCoordinate k b s i)) =
        (chi (characterDualBasis b i) : AddMonoidAlgebra k (Lattice n)) := by
    subst D
    exact algebraMapOf_chi _ _
  exact transport C.val (coords.basis C) (coords.boundary C) (coords.cone_eq C)

/-- The actual isomorphism from a smooth coordinate algebra to sections on its image open.

[source] CLS2011
[locator] Section 3.1, chart gluing construction, pp.106-107; Theorem 3.1.5, pp.107-108.
[relation] actual_fan_chart_implementation
[source] CLS2011
[locator] Example 1.2.21, p.31; Theorem 8.1.1, affine-chart proof, p.359.
[relation] explicit_smooth_coordinate_implementation
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Scheme.lean, Scheme.ΓSpecIso; Mathlib/AlgebraicGeometry/OpenImmersion.lean, IsOpenImmersion.ΓIsoTop.
[relation] existing_definition_reuse
[status] definition
[scope] Composes chartAlgebraIso, Gamma-Spec, and the existing open-immersion GammaIsoTop. Chart openness is explicit; the target open is the actual chart image.
-/
def coordinateRingIso (ho : chartOpenImmersionStatement k fan h) (C : ConeIndex fan) :
    CommRingCat.of (ChartAlgebra k (coords.basis C) (coords.boundary C)) ≅
      Γ(XΣ, chartOpen k fan h ho C) := by
  letI : IsOpenImmersion (chartInclusion k fan h C) := ho C
  exact chartAlgebraIso k fan coords C ≪≫
    (Scheme.ΓSpecIso (CommRingCat.of (coneAlgebra k C.val))).symm ≪≫
      IsOpenImmersion.ΓIsoTop (chartInclusion k fan h C)

/-- The actual character-coordinate section on an actual fan-chart open.

[source] CLS2011
[locator] Example 1.2.21, p.31; Theorem 8.1.1, affine-chart proof, p.359.
[relation] explicit_smooth_coordinate_implementation
[source] CLS2011
[locator] Section 3.1, chart gluing construction, pp.106-107; Theorem 3.1.5, pp.107-108.
[relation] actual_fan_chart_implementation
[status] definition
[scope] Applies the constructed coordinate ring isomorphism to the actual semigroup character coordinate. This is a regular section of O_X, not an abstract coordinate symbol.
-/
def coordinateSection (ho : chartOpenImmersionStatement k fan h) (C : ConeIndex fan)
    (i : Fin n) : Γ(XΣ, chartOpen k fan h ho C) :=
  (coordinateRingIso k fan h coords ho C).hom
    (chartCoordinate k (coords.basis C) (coords.boundary C) i)

/-- The actual unit for a coordinate outside the cone boundary.

[source] CLS2011
[locator] Example 1.2.21, p.31; Theorem 8.1.1, affine-chart proof, p.359.
[relation] explicit_smooth_coordinate_implementation
[source] Mathlib401d
[locator] Mathlib/Algebra/Group/Units/Hom.lean, Units.map.
[relation] existing_definition_reuse
[status] definition
[scope] Maps the already constructed character unit through coordinateRingIso. The nonboundary-index condition is explicit and supplies an actual inverse.
-/
def outsideCoordinateUnit (ho : chartOpenImmersionStatement k fan h) (C : ConeIndex fan)
    (i : Fin n) (hi : i ∉ coords.boundary C) : Γ(XΣ, chartOpen k fan h ho C)ˣ :=
  Units.map (coordinateRingIso k fan h coords ho C).hom.hom.toMonoidHom
    (chartCoordinateUnit k (coords.basis C) (coords.boundary C) i hi)

/-- The actual orientation and torus-factor correction unit on a chart.

[source] CLS2011
[locator] Equation (8.1.1), p.358; Theorem 8.1.1, affine-chart proof, p.359; Proposition 8.2.1, p.366; Theorem 8.2.3, proof, pp.366-367.
[relation] derived_fixed_volume_canonical_comparison
[status] definition
[scope] It is the inverse determinant unit times the inverse product of all nonboundary coordinate units. Every factor is an actual unit of the chart section ring; no invertibility target is assumed.
-/
def normalizedVolumeUnit (ho : chartOpenImmersionStatement k fan h) (C : ConeIndex fan) :
    Γ(XΣ, chartOpen k fan h ho C)ˣ := by
  classical
  exact Units.map (Int.castRingHom Γ(XΣ, chartOpen k fan h ho C)).toMonoidHom
      (orientationUnit (coords.basis C)) *
    (∏ i : ↥((coords.boundary C)ᶜ), outsideCoordinateUnit k fan h coords ho C
      i.val (Finset.mem_compl.mp i.property))⁻¹

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual global relative top-form section on a chart, normalized to the fixed torus volume.

[source] CLS2011
[locator] Equation (8.1.1), p.358; Theorem 8.1.1, affine-chart proof, p.359; Proposition 8.2.1, p.366; Theorem 8.2.3, proof, pp.366-367.
[relation] derived_fixed_volume_canonical_comparison
[source] Stacks01CG
[locator] Lemma 17.21.1, exterior powers of sheaves by objectwise exterior powers and sheafification.
[relation] actual_exterior_section_construction
[status] definition
[scope] Differentiates the actual chart sections with the constructed global relative derivation, takes their ordered exterior wedge, and multiplies by normalizedVolumeUnit. Its image under the exterior sheafification unit is a concrete section of relativeFormsSheaf. No local frame or affine comparison isomorphism is an input.
-/
def normalizedVolumeSection (ho : chartOpenImmersionStatement k fan h) (C : ConeIndex fan) :
    (relativeFormsSheaf fΣ n).val.obj (op (chartOpen k fan h ho C)) := by
  let U := chartOpen k fan h ho C
  let M := relativeDifferentialSheaf fΣ
  let v : Fin n → M.val.obj (op U) := fun i =>
    (relativeSheafDerivation fΣ).d (X := op U) (coordinateSection k fan h coords ho C i)
  let w := exteriorPower.ιMulti Γ(XΣ, U) n v
  exact (exteriorSheafificationMap M n).app (op U)
    ((normalizedVolumeUnit k fan h coords ho C : Γ(XΣ, U)) • w)

variable {X : Scheme.{u}}

/-- An actual section on one open gives its compatible section family over that open site.

[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Presheaf.lean, PresheafOfModules.sectionsMk, map_comp_apply, and congr_map_apply; Mathlib/Algebra/Category/ModuleCat/Sheaf/PushforwardContinuous.lean, SheafOfModules.over.
[relation] existing_definition_reuse
[status] definition
[scope] Restricts the supplied section along every object over U and proves compatibility using the existing presheaf composition law.
-/
def sectionFamilyOver (M : X.Modules) (U : X.Opens) (s : M.val.obj (op U)) :
    (M.over U).sections := by
  refine (M.over U).val.sectionsMk (fun V => M.val.map V.unop.hom.op s) ?_
  intro V W i
  change M.val.map i.unop.left.op (M.val.map V.unop.hom.op s) =
    M.val.map W.unop.hom.op s
  rw [← M.val.map_comp_apply]
  exact M.val.congr_map_apply (Subsingleton.elim _ _) s

/-- The actual sheaf morphism that sends the local structure-module generator to a prescribed section.

[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Sheaf.lean, SheafOfModules.unitHomEquiv; Mathlib/Algebra/Category/ModuleCat/Sheaf/PushforwardContinuous.lean, SheafOfModules.overFunctor.
[relation] existing_definition_reuse
[status] definition
[scope] Uses the existing unit-Hom equivalence on the over-open site. The map is constructed regardless of whether the chosen section is a frame.
-/
def unitToSectionOver (M : X.Modules) (U : X.Opens) (s : M.val.obj (op U)) :
    (SheafOfModules.unit X.ringCatSheaf).over U ⟶ M.over U :=
  (M.over U).unitHomEquiv.symm (sectionFamilyOver M U s)

/-- The actual restriction of a local module-sheaf morphism to a smaller open.

[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Sheaf/PushforwardContinuous.lean, SheafOfModules.overMap and overFunctorMap.
[relation] existing_definition_reuse
[status] definition
[scope] Uses the existing overMap functor and its canonical overFunctorMap isomorphisms. This gives both overlap arrows the exact same source and target.
-/
def restrictComparisonOver {M N : X.Modules} {U V : X.Opens} (hVU : V ≤ U)
    (α : M.over U ⟶ N.over U) : M.over V ⟶ N.over V :=
  ((SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE hVU)).app M).inv ≫
    (SheafOfModules.overMap X.ringCatSheaf (homOfLE hVU)).map α ≫
      ((SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE hVU)).app N).hom

/-- The actual glued base morphism restricts to the original cone structure morphism.

[source] CLS2011
[locator] Section 3.1, chart gluing construction, pp.106-107; Theorem 3.1.5, pp.107-108.
[relation] actual_fan_chart_implementation
[source] Mathlib401d
[locator] Mathlib/CategoryTheory/Limits/HasLimits.lean, CategoryTheory.Limits.colimit.ι_desc.
[relation] existing_colimit_law_specialization
[status] proved
[scope] Discharges the previously named chartStructureMapStatement by the existing colimit.ι_desc law. This is a verified construction law; it is not left as an additional geometric assumption in the canonical targets.
-/
theorem chartStructureCompatibility (C : ConeIndex fan) :
    chartStructureMapStatement k fan h C := by
  let := h
  exact colimit.ι_desc (baseCocone k fan) C

/-- Every actual chart image open is nonempty over the field base.

[source] ToricBaseline20261106
[locator] Toric/Scheme.lean, the IsIntegral instance for Toric.coneScheme.
[relation] existing_instance_specialization
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/FunctionField.lean, Scheme.germToFunctionField nonempty-open requirement.
[relation] existing_definition_reuse
[status] proved
[scope] Chooses a point of the already integral cone scheme and maps it into its actual image open. This supplies the legitimate generic-germ map on each chart open.
-/
instance chartOpenNonempty (ho : chartOpenImmersionStatement k fan h) (C : ConeIndex fan) :
    Nonempty (chartOpen k fan h ho C) := by
  let y : coneScheme k (fan.rational C.val C.property) :=
    Classical.choice (inferInstance : Nonempty (coneScheme k (fan.rational C.val C.property)))
  refine ⟨⟨chartInclusion k fan h C y, ?_⟩⟩
  exact ⟨y,rfl⟩

/-- The adapted smooth charts make the actual glued morphism smooth of relative dimension n.

[source] CLS2011
[locator] Theorem 3.1.19(a), p.113; Example 1.2.21, p.31.
[relation] field_generalized_fixed_dimension_formulation
[source] Stacks02G2
[locator] Definition 29.35.13, smooth morphisms of fixed relative dimension.
[relation] scheme_theoretic_dimension_interface
[status] statement
[scope] The adapted coordinate data, chart-open proof and chart-cover proof are explicit parameters even though they are not used computationally by the proposition body. This does not assert smoothness for an arbitrary fan.
-/
def smoothFanRelativeDimensionStatement (_coords : AdaptedFanCoordinates fan) (_ho : chartOpenImmersionStatement k fan h)
    (_hc : chartCoverStatement k fan h) : Prop :=
  SmoothOfRelativeDimension n fΣ

/-- The actual open-immersion rational value equals the generic germ on the image open.

[source] Stacks01X5
[locator] Lemma 31.26.3, the rational-function sheaf of an integral scheme.
[relation] generic_germ_specialization
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/OpenImmersion.lean, IsOpenImmersion.ΓIsoTop; Mathlib/Topology/Sheaves/Stalks.lean, TopCat.Presheaf.germ_res'.
[relation] existing_restriction_identity_specialization
[status] proved
[scope] Checks the image-of-top to opensRange transport in GammaIsoTop by the structure-presheaf germ restriction law. The source and image nonemptiness assumptions are explicit.
-/
theorem openGlobalFunctionValue_rangeGerm {X Y : Scheme.{u}} [IsIntegral X]
    [Nonempty Y] (j : Y ⟶ X) [IsOpenImmersion j] [Nonempty j.opensRange]
    (r : Γ(Y, ⊤)) :
    X.germToFunctionField j.opensRange ((IsOpenImmersion.ΓIsoTop j).hom r) =
      ToricSheafComparisonProofs.openGlobalFunctionValue j r := by
  change ((IsOpenImmersion.ΓIsoTop j).hom ≫ X.germToFunctionField j.opensRange) r = _
  dsimp only [IsOpenImmersion.ΓIsoTop, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.op_hom, eqToIso.inv, Scheme.germToFunctionField]
  rw [Category.assoc, X.presheaf.germ_res']
  rfl

variable [IsIntegral (gluedFanScheme k fan h)] [IsOpenImmersion (fanTorusInclusion k fan h)]

/-- The actual rational character equation for the negative boundary on each chart.

[source] CLS2011
[locator] Equation (8.1.1), p.358; Theorem 8.1.1, affine-chart proof, p.359; Proposition 8.2.1, p.366; Theorem 8.2.3, proof, pp.366-367.
[relation] derived_fixed_volume_canonical_comparison
[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), Cartier divisors from local equations.
[relation] definition_implementation
[status] definition
[scope] The exponent is minus the sum of the boundary dual-basis characters. Thus the local equation is the inverse boundary-coordinate product, agreeing with D = -sum D_rho and the convention O(D)={s : f_D*s is regular}.
-/
def negativeBoundaryEquation (C : ConeIndex fan) : XΣ.functionFieldˣ :=
  rationalCharacterUnit k (fanTorusInclusion k fan h)
    (-∑ i ∈ coords.boundary C, characterDualBasis (coords.basis C) i)

/-- The specified negative-boundary equations have actual regular-unit ratios on chart overlaps.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), Cartier divisors from local equations.
[relation] definition_implementation
[source] CLS2011
[locator] Theorem 4.2.8(c)-(d), pp.181-182; Theorem 6.0.18, p.253.
[relation] local_equation_and_invertible_sheaf_implementation
[source] CLS2011
[locator] Theorem 8.2.3, proof, pp.366-367.
[relation] negative_boundary_specialization
[status] statement
[scope] This uses UnitOn in the already constructed scheme local rings. The condition is a separately named remaining geometric target; it is not a field of AdaptedFanCoordinates.
-/
def boundaryEquationsUnitOnOverlapStatement (ho : chartOpenImmersionStatement k fan h) : Prop :=
  ∀ C D : ConeIndex fan,
    UnitOn XΣ (chartOpen k fan h ho C ⊓ chartOpen k fan h ho D)
      (negativeBoundaryEquation k fan h coords C / negativeBoundaryEquation k fan h coords D)

/-- The actual Cartier equation presentation of the negative boundary.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), Cartier divisors from local equations.
[relation] definition_implementation
[source] CLS2011
[locator] Theorem 4.2.8(c)-(d), pp.181-182; Theorem 6.0.18, p.253.
[relation] local_equation_and_invertible_sheaf_implementation
[status] definition
[scope] The actual image-open cover, explicit cover proof, actual rational equations, and explicit proof of the named overlap-unit target build CartierPresentation. No canonical-sheaf theorem is used.
-/
def negativeBoundaryPresentation (ho : chartOpenImmersionStatement k fan h)
    (hc : chartCoverStatement k fan h)
    (hu : boundaryEquationsUnitOnOverlapStatement k fan h coords ho) :
    CartierPresentation XΣ (ConeIndex fan) where
  opens := chartOpen k fan h ho
  equation := negativeBoundaryEquation k fan h coords
  covers := chartOpenCover k fan h ho hc
  overlap C D x hxC hxD := hu C D x ⟨hxC,hxD⟩

/-- The actual Cartier divisor assembled from the inverse boundary-character equations.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), Cartier divisors from local equations.
[relation] definition_implementation
[source] CLS2011
[locator] Theorem 4.2.8(c)-(d), pp.181-182; Theorem 6.0.18, p.253.
[relation] local_equation_and_invertible_sheaf_implementation
[source] CLS2011
[locator] Equation (8.1.1), p.358; Theorem 8.1.1, affine-chart proof, p.359; Proposition 8.2.1, p.366; Theorem 8.2.3, proof, pp.366-367.
[relation] derived_fixed_volume_canonical_comparison
[status] definition
[scope] Uses the existing fromPresentation construction. Colimit existence, chart openness, coverage and overlap-unit comparison remain visible parameters.
-/
def negativeBoundaryCartier (ho : chartOpenImmersionStatement k fan h)
    (hc : chartCoverStatement k fan h)
    (hu : boundaryEquationsUnitOnOverlapStatement k fan h coords ho) : CartierDivisor XΣ :=
  fromPresentation XΣ (negativeBoundaryPresentation k fan h coords ho hc hu)

/-- The actual positive boundary Cartier divisor obtained by negating the constructed negative boundary.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), Cartier divisors from local equations.
[relation] definition_implementation
[source] CLS2011
[locator] Theorem 4.2.8(c)-(d), pp.181-182; Theorem 6.0.18, p.253.
[relation] local_equation_and_invertible_sheaf_implementation
[source] CLS2011
[locator] Theorem 8.2.3, pp.366-367.
[relation] positive_boundary_sign_convention
[status] definition
[scope] This is an element of the existing Cartier-divisor group. Effectivity and identification of its support with the torus complement are stated separately.
-/
def toricBoundaryCartier (ho : chartOpenImmersionStatement k fan h)
    (hc : chartCoverStatement k fan h)
    (hu : boundaryEquationsUnitOnOverlapStatement k fan h coords ho) : CartierDivisor XΣ :=
  -negativeBoundaryCartier k fan h coords ho hc hu

/-- The actual prescribed local morphism from the negative-boundary Cartier sheaf to relative top forms.

[source] CLS2011
[locator] Equation (8.1.1), p.358; Theorem 8.1.1, affine-chart proof, p.359; Proposition 8.2.1, p.366; Theorem 8.2.3, proof, pp.366-367.
[relation] derived_fixed_volume_canonical_comparison
[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), Cartier divisors from local equations.
[relation] definition_implementation
[source] CLS2011
[locator] Theorem 4.2.8(c)-(d), pp.181-182; Theorem 6.0.18, p.253.
[relation] local_equation_and_invertible_sheaf_implementation
[status] definition
[scope] First multiplies a Cartier section by its actual local equation using the proved Cartier local trivialization, then sends 1 to normalizedVolumeSection. No IsIso, differential-frame, or affine-comparison certificate is input. The resulting local formula is s times the fixed standard torus logarithmic volume.
-/
def localCanonicalComparison (ho : chartOpenImmersionStatement k fan h)
    (hc : chartCoverStatement k fan h)
    (hu : boundaryEquationsUnitOnOverlapStatement k fan h coords ho) (C : ConeIndex fan) :
    (cartierSheaf XΣ (negativeBoundaryCartier k fan h coords ho hc hu)).over
      (chartOpen k fan h ho C) ⟶
    (relativeFormsSheaf fΣ n).over (chartOpen k fan h ho C) :=
  (cartierLocalSheafIso XΣ (negativeBoundaryCartier k fan h coords ho hc hu)
    (chartOpen k fan h ho C) (negativeBoundaryEquation k fan h coords C)
    (fromPresentation_represents XΣ
      (negativeBoundaryPresentation k fan h coords ho hc hu) C)).hom ≫
    unitToSectionOver (relativeFormsSheaf fΣ n) (chartOpen k fan h ho C)
      (normalizedVolumeSection k fan h coords ho C)


/-- The actual regular coordinate germ equals its prescribed global rational character.

[source] CLS2011
[locator] Equation (1.1.1), p.11; Theorem 1.2.18, pp.30-31; Section 3.1, pp.106-108.
[relation] derived_actual_coordinate_identity
[source] Stacks01X5
[locator] Lemma 31.26.3, rational-function interpretation of regular germs.
[relation] integral_scheme_realization
[status] proved
[scope] Reuses the already proved chartCoordinate_rationalValue from ToricSheafComparisonProofs together with chartAlgebraIso_character and the checked GammaIsoTop/germ transport. Character compatibility is proved rather than added as an input to the global canonical targets.
-/
theorem coordinateCharacterComparison (ho : chartOpenImmersionStatement k fan h)
    (C : ConeIndex fan) (i : Fin n) :
    XΣ.germToFunctionField (chartOpen k fan h ho C) (coordinateSection k fan h coords ho C i) =
      (rationalCharacterUnit k (fanTorusInclusion k fan h)
        (characterDualBasis (coords.basis C) i) : XΣ.functionField) := by
  let : IsOpenImmersion (chartInclusion k fan h C) := ho C
  let : Nonempty (chartInclusion k fan h C).opensRange := chartOpenNonempty k fan h ho C
  let r := (chartAlgebraIso k fan coords C).hom
    (chartCoordinate k (coords.basis C) (coords.boundary C) i)
  change XΣ.germToFunctionField (chartInclusion k fan h C).opensRange
    ((IsOpenImmersion.ΓIsoTop (chartInclusion k fan h C)).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (coneAlgebra k C.val))).inv r)) =
    rationalLaurentMap k (fanTorusInclusion k fan h)
      (chi (characterDualBasis (coords.basis C) i))
  have hr := ToricSheafComparisonProofs.chartCoordinate_rationalValue k fan h ho C r
  have hm := chartAlgebraIso_character k fan coords C i
  exact (openGlobalFunctionValue_rangeGerm (chartInclusion k fan h C)
    ((Scheme.ΓSpecIso (CommRingCat.of (coneAlgebra k C.val))).inv r)).trans
      (hr.symm.trans (congrArg (rationalLaurentMap k (fanTorusInclusion k fan h)) hm))


/-- The prescribed local canonical comparison is an isomorphism.

[source] CLS2011
[locator] Equation (8.1.1), p.358; Theorem 8.1.1, affine-chart proof, p.359; Proposition 8.2.1, p.366; Theorem 8.2.3, proof, pp.366-367.
[relation] derived_fixed_volume_canonical_comparison
[status] statement
[scope] The actual smooth relative-dimension-n hypothesis is explicit. The comparison map was already constructed without an invertibility premise; this target is its substantive local canonical-bundle identification.
-/
def localCanonicalIsomorphismStatement
    [SmoothOfRelativeDimension n fΣ]
    (ho : chartOpenImmersionStatement k fan h) (hc : chartCoverStatement k fan h)
    (hu : boundaryEquationsUnitOnOverlapStatement k fan h coords ho) (C : ConeIndex fan) : Prop :=
  IsIso (localCanonicalComparison k fan h coords ho hc hu C)

/-- The prescribed local canonical arrows agree on every actual chart intersection.

[source] CLS2011
[locator] Equation (8.1.1), p.358; Theorem 8.1.1, affine-chart proof, p.359; Proposition 8.2.1, p.366; Theorem 8.2.3, proof, pp.366-367.
[relation] derived_fixed_volume_canonical_comparison
[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), Cartier divisors from local equations.
[relation] definition_implementation
[source] CLS2011
[locator] Theorem 4.2.8(c)-(d), pp.181-182; Theorem 6.0.18, p.253.
[relation] local_equation_and_invertible_sheaf_implementation
[status] statement
[scope] The comparison uses actual overMap restriction functors on both sides. The determinant normalization fixes the same ordered torus volume on all charts; arbitrary signs or unrelated local isomorphisms are not allowed.
-/
def canonicalOverlapStatement [SmoothOfRelativeDimension n fΣ]
    (ho : chartOpenImmersionStatement k fan h) (hc : chartCoverStatement k fan h)
    (hu : boundaryEquationsUnitOnOverlapStatement k fan h coords ho) : Prop :=
  ∀ C D : ConeIndex fan,
    restrictComparisonOver (show chartOpen k fan h ho C ⊓ chartOpen k fan h ho D ≤
        chartOpen k fan h ho C from inf_le_left)
      (localCanonicalComparison k fan h coords ho hc hu C) =
    restrictComparisonOver (show chartOpen k fan h ho C ⊓ chartOpen k fan h ho D ≤
        chartOpen k fan h ho D from inf_le_right)
      (localCanonicalComparison k fan h coords ho hc hu D)

/-- There is a unique global canonical sheaf isomorphism with the prescribed local formulas.

[source] CLS2011
[locator] Equation (8.1.1), p.358; Theorem 8.1.1, affine-chart proof, p.359; Proposition 8.2.1, p.366; Theorem 8.2.3, proof, pp.366-367.
[relation] derived_fixed_volume_canonical_comparison
[source] Stacks0B37
[locator] Section 17.26, unnumbered Determinants paragraph before Lemma 17.26.1.
[relation] smooth_top_exterior_line_bundle_interface
[status] statement
[scope] The quantified object is an actual isomorphism in X.Modules from O(negativeBoundaryCartier) to smoothRelativeCanonicalSheaf. Its restriction must equal localCanonicalComparison on every chart. The local isomorphism and overlap targets are not hypotheses; proving them and gluing is remaining work. Only genuine geometric construction parameters ho, hc, hu and fixed relative smooth dimension are supplied.
-/
def canonicalBoundaryGluingStatement [SmoothOfRelativeDimension n fΣ]
    (ho : chartOpenImmersionStatement k fan h) (hc : chartCoverStatement k fan h)
    (hu : boundaryEquationsUnitOnOverlapStatement k fan h coords ho) : Prop :=
  ∃! e : cartierSheaf XΣ (negativeBoundaryCartier k fan h coords ho hc hu) ≅
      smoothRelativeCanonicalSheaf fΣ n,
    ∀ C : ConeIndex fan, e.hom.over (chartOpen k fan h ho C) =
      localCanonicalComparison k fan h coords ho hc hu C

/-- The actual Cartier coefficient function is minus the actual invariant boundary cycle.

[source] CLS2011
[locator] Propositions 4.1.1-4.1.2, p.171; Theorem 8.2.3, pp.366-367.
[relation] field_generalized_cartier_to_weil_boundary_comparison
[status] statement
[scope] Uses the actual generic ray points and Scheme.ord-based Cartier coefficients. The identity holds at all points; both sides vanish away from codimension one. A field base, local Noetherianity and fixed relative smooth dimension are explicit.
-/
def negativeBoundaryCoefficientStatement [SmoothOfRelativeDimension n fΣ]
    [IsLocallyNoetherian (gluedFanScheme k fan h)]
    (R : RayEnumeration fan) (ho : chartOpenImmersionStatement k fan h)
    (hc : chartCoverStatement k fan h)
    (hu : boundaryEquationsUnitOnOverlapStatement k fan h coords ho) : Prop :=
  ∀ x : XΣ, CartierWeilStatements.cartierCoefficient XΣ
      (negativeBoundaryCartier k fan h coords ho hc hu) x = -(boundaryCycle k fan h R x)


/-- The actual positive Cartier boundary is effective and has exactly the torus complement as support.

[source] CLS2011
[locator] Theorem 3.2.6, pp.119-121; equation (8.1.4), p.359; Theorem 8.2.3, pp.366-367.
[relation] derived_smooth_cartier_boundary_support
[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), Cartier local-equation convention; effectivity here is derived from regular coordinate products.
[relation] local_equation_convention
[status] statement
[scope] The support is expressed by nontriviality of the actual local Cartier germ. CartierGerm is a multiplicative quotient, so its trivial value is 1. Effectivity and the support identification are conclusions, not assumptions or constructor fields.
-/
def boundaryCartierEffectivitySupportStatement [SmoothOfRelativeDimension n fΣ]
    (ho : chartOpenImmersionStatement k fan h) (hc : chartCoverStatement k fan h)
    (hu : boundaryEquationsUnitOnOverlapStatement k fan h coords ho) : Prop :=
  IsEffectiveCartier XΣ (toricBoundaryCartier k fan h coords ho hc hu) ∧
    ∀ x : XΣ, cartierGerm XΣ (toricBoundaryCartier k fan h coords ho hc hu) x = 1 ↔
      x ∈ Set.range (fanTorusInclusion k fan h)

end Toric.CanonicalBoundaryStatements
