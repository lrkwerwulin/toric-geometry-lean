module
public import Toric.CartierAmplenessStatements
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-!
# Actual tensor sheaves, Cartier multiplication and ampleness

The tensor object is the sheafification of the sectionwise tensor presheaf.
Its structural morphisms are actual morphisms of module sheaves. Positive
powers are recursive, and the nonvanishing locus is constructed from actual
local trivializations. Isomorphism, choice-independence and ample-comparison
obligations are named proposition definitions, with no proofs postulated.

For a module sheaf not locally free of rank one, sectionNonvanishingOpen uses
its rank-one locus only. TensorAmple explicitly requires local rank one.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[expose] public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open CategoryTheory.BraidedCategory

namespace Toric.CartierTensorStatements
open CartierDivisorStatements CartierSheafStatements CartierAmplenessStatements

universe u
variable (X : Scheme.{u})

/-- The actual sectionwise tensor presheaf.

[source] Stacks01CA
[locator] Section 17.16, tensor product presheaf.
[relation] definition_implementation
[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Presheaf/Monoidal.lean, Monoidal.tensorObj.
[relation] existing_definition_reuse
[status] definition
[scope] Restrictions are the existing semilinear tensor restrictions. This is a presheaf, not a claimed sheaf of sectionwise tensor products.
-/
def tensorPresheaf (M N : X.Modules) : X.PresheafOfModules :=
  PresheafOfModulesOfCommRing.Monoidal.tensorObj
    ((Scheme.Modules.toPresheafOfModules X).obj M)
    ((Scheme.Modules.toPresheafOfModules X).obj N)

/-- Sheafification of the actual tensor presheaf.

[source] Stacks01CA
[locator] Section 17.16, definition of the tensor product sheaf.
[relation] definition_implementation
[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Presheaf/Sheafification.lean, sheafification.
[relation] existing_definition_reuse
[status] definition
[scope] An actual object of X.Modules; no additional sheaf is supplied as data.
-/
def tensorSheaf (M N : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (tensorPresheaf X M N)

/-- The actual unit from the tensor presheaf to its sheafification.

[source] Stacks05NA
[locator] Lemma 17.16.2, tensor product and sheafification.
[relation] sheafification_unit_implementation
[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Presheaf/Sheafification.lean, sheafificationAdjunction.
[relation] existing_definition_reuse
[status] definition
[scope] This is the unit of the existing module-sheafification adjunction.
-/
def tensorSheafificationMap (M N : X.Modules) :
    tensorPresheaf X M N ⟶
      (Scheme.Modules.toPresheafOfModules X).obj (tensorSheaf X M N) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app _

/-- Pure tensors of sections map to actual sections of the tensor sheaf.

[source] Stacks01CA
[locator] Section 17.16, the canonical bilinear map into the tensor sheaf.
[relation] specified_section_pairing
[source] Mathlib401d
[locator] TensorProduct.tmul; PresheafOfModules.Hom.app.
[relation] existing_definition_reuse
[status] definition
[scope] No surjectivity on arbitrary-open sections is asserted.
-/
def tensorSection (M N : X.Modules) (U : X.Opens) (s : Γ(M, U)) (t : Γ(N, U)) :
    Γ(tensorSheaf X M N, U) :=
  (tensorSheafificationMap X M N).app (op U) (TensorProduct.tmul Γ(X, U) s t)

/-- Tensoring two sheaf morphisms and then sheafifying.

[source] Stacks01CA
[locator] Section 17.16, functoriality of tensor product.
[relation] actual_morphism_implementation
[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Presheaf/Monoidal.lean, Monoidal.tensorHom; sheafification.map.
[relation] existing_definition_reuse
[status] definition
[scope] The map is determined by the specified factor morphisms.
-/
def tensorSheafMap {M M' N N' : X.Modules} (α : M ⟶ M') (β : N ⟶ N') :
    tensorSheaf X M N ⟶ tensorSheaf X M' N' :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    (PresheafOfModulesOfCommRing.Monoidal.tensorHom α.val β.val)

/-- The actual descent of a map out of the tensor presheaf into a sheaf.

[source] Stacks01CA
[locator] Section 17.16, universal property of the tensor sheaf.
[relation] actual_descent_implementation
[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Presheaf/Sheafification.lean, sheafificationHomEquiv.
[relation] existing_definition_reuse
[status] definition
[scope] The existing adjunction constructs the arrow; factorization and uniqueness are stated next.
-/
def tensorSheafDesc (M N P : X.Modules)
    (φ : tensorPresheaf X M N ⟶ (Scheme.Modules.toPresheafOfModules X).obj P) :
    tensorSheaf X M N ⟶ P :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm φ

/-- Factorization and uniqueness for the specified descent arrow.

[source] Stacks01CA
[locator] Section 17.16, tensor-sheaf universal property.
[relation] specified_universal_property_statement
[status] statement
[scope] Both the source object and descent map are already constructed; no universal certificate is an input.
-/
def tensorSheafUniversalStatement (M N P : X.Modules)
    (φ : tensorPresheaf X M N ⟶ (Scheme.Modules.toPresheafOfModules X).obj P) : Prop :=
  tensorSheafificationMap X M N ≫
      (Scheme.Modules.toPresheafOfModules X).map (tensorSheafDesc X M N P φ) = φ ∧
    ∀ g : tensorSheaf X M N ⟶ P,
      tensorSheafificationMap X M N ≫ (Scheme.Modules.toPresheafOfModules X).map g = φ →
        g = tensorSheafDesc X M N P φ

/-- Symmetry is obtained by sheafifying the actual presheaf braiding.

[source] Stacks01CA
[locator] Section 17.16, symmetry of tensor product.
[relation] actual_isomorphism_construction
[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Presheaf/Monoidal.lean, symmetricCategory; Functor.mapIso.
[relation] existing_definition_reuse
[status] definition
[scope] No sheaf-level monoidal structure is postulated.
-/
def tensorSheafSymmetry (M N : X.Modules) : tensorSheaf X M N ≅ tensorSheaf X N M :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
    (braiding (C := PresheafOfModulesOfCommRing X.presheaf)
      ((Scheme.Modules.toPresheafOfModules X).obj M)
      ((Scheme.Modules.toPresheafOfModules X).obj N))

/-- Nonnegative tensor powers of the constructed tensor sheaf.

[source] Stacks01CU
[locator] Definition 17.25.6, tensor powers.
[relation] recursive_nonnegative_power_implementation
[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Sheaf.lean, SheafOfModules.unit.
[relation] existing_definition_reuse
[status] definition
[scope] The zeroth power is the actual structure-module sheaf; successors use tensorSheaf.
-/
def tensorPower (M : X.Modules) : ℕ → X.Modules
  | 0 => SheafOfModules.unit X.ringCatSheaf
  | n + 1 => tensorSheaf X (tensorPower M n) M

/-- Local freeness of rank one on the actual open site.

[source] Stacks0B8M
[locator] Lemma 17.25.4, locally rank-one characterization on locally ringed spaces.
[relation] equivalent_scheme_definition
[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Sheaf/PushforwardContinuous.lean, SheafOfModules.over; Mathlib/AlgebraicGeometry/Modules/Sheaf.lean, Scheme.Modules.overFunctorEquiv.
[relation] existing_definition_reuse
[status] definition
[scope] Every point has an actual open neighborhood and an actual module-sheaf trivialization.
-/
def IsInvertibleSheaf (M : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (M.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U)

/-- The regular coefficient of a global section in a specified local trivialization.

[source] Stacks01CY
[locator] Lemma 17.25.10, local description of section nonvanishing.
[relation] actual_coefficient_construction
[source] Mathlib401d
[locator] SheafOfModules.Hom.val; PresheafOfModules.Hom.app; CategoryTheory.Over.mk.
[relation] existing_definition_reuse
[status] definition
[scope] Evaluates the actual trivialization on the identity object of the open over-category.
-/
def localSectionCoefficient (M : X.Modules) (U : X.Opens)
    (e : M.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U) (s : Γ(M, ⊤)) : Γ(X, U) :=
  e.hom.val.app (op (Over.mk (𝟙 U))) (M.val.map (homOfLE le_top).op s)

/-- The actual open obtained from all local rank-one coefficients.

[source] Stacks01CY
[locator] Lemma 17.25.10, section nonvanishing open.
[relation] choice_free_open_construction
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Scheme.lean, Scheme.basicOpen; complete lattice of opens.
[relation] existing_definition_reuse
[status] definition
[scope] For an arbitrary sheaf this ranges over its rank-one locus. For an invertible sheaf it is the usual nonvanishing open.
-/
def sectionNonvanishingOpen (M : X.Modules) (s : Γ(M, ⊤)) : X.Opens :=
  ⨆ (U : X.Opens) (e : M.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U),
    X.basicOpen (localSectionCoefficient X M U e s)

/-- Nonvanishing does not depend on the selected local frame.

[source] Stacks01CY
[locator] Lemma 17.25.10, local trivialization invariance.
[relation] well_definedness_statement
[status] statement
[scope] Two actual frames on the same open give equal basic opens in X.
-/
def localNonvanishingChoiceIndependenceStatement (M : X.Modules) (U : X.Opens)
    (e e' : M.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U) (s : Γ(M, ⊤)) : Prop :=
  X.basicOpen (localSectionCoefficient X M U e s) =
    X.basicOpen (localSectionCoefficient X M U e' s)

/-- The union construction has the expected formula on each trivializing open.

[source] Stacks01CY
[locator] Lemma 17.25.10, local description of the nonvanishing locus.
[relation] local_gluing_compatibility_statement
[status] statement
[scope] The target compares actual opens, including the empty open; no choice of a covering is hidden.
-/
def nonvanishingLocalFormulaStatement (M : X.Modules) (U : X.Opens)
    (e : M.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U) (s : Γ(M, ⊤)) : Prop :=
  sectionNonvanishingOpen X M s ⊓ U = X.basicOpen (localSectionCoefficient X M U e s)

/-- Transporting a section through an actual isomorphism preserves nonvanishing.

[source] Stacks01CY
[locator] Lemma 17.25.10, intrinsic nonvanishing criterion.
[relation] isomorphism_invariance_statement
[status] statement
[scope] The image section is computed by the supplied sheaf isomorphism on the top open.
-/
def nonvanishingIsoInvariantStatement (M N : X.Modules) (e : M ≅ N) (s : Γ(M, ⊤)) : Prop :=
  sectionNonvanishingOpen X M s =
    sectionNonvanishingOpen X N (e.hom.val.app (op ⊤) s)

/-- Actual tensor products preserve invertibility.

[source] Stacks01CT
[locator] Lemma 17.25.5(1), tensor products of invertible modules.
[relation] specified_tensor_closure_statement
[status] statement
[scope] The conclusion is local rank one of tensorSheaf, not an unrelated tensor object.
-/
def tensorInvertibleStatement (M N : X.Modules) : Prop :=
  IsInvertibleSheaf X M → IsInvertibleSheaf X N → IsInvertibleSheaf X (tensorSheaf X M N)

/-- Every nonnegative power of an invertible sheaf is invertible.

[source] Stacks01CT
[locator] Lemma 17.25.5(1), iterated tensor products.
[relation] derived_power_closure_statement
[source] Stacks01CU
[locator] Definition 17.25.6, tensor powers.
[relation] recursive_power_comparison
[status] statement
[scope] Includes the zeroth power and quantifies over the already fixed recursive construction.
-/
def tensorPowerInvertibleStatement (M : X.Modules) : Prop :=
  IsInvertibleSheaf X M → ∀ n : ℕ, IsInvertibleSheaf X (tensorPower X M n)

/-- Actual tensor-power ampleness on a scheme.

[source] Stacks01PS
[locator] Definition 28.27.1(1)-(2).
[relation] definition_implementation
[status] definition
[scope] Quasicompactness is explicit. Every point must belong to an affine nonvanishing open of a global section of some positive tensor power.
-/
def TensorAmple (M : X.Modules) : Prop :=
  IsInvertibleSheaf X M ∧ CompactSpace X ∧
    ∀ x : X, ∃ (n : ℕ) (_ : 0 < n) (s : Γ(tensorPower X M n, ⊤)),
      x ∈ sectionNonvanishingOpen X (tensorPower X M n) s ∧
        IsAffineOpen (sectionNonvanishingOpen X (tensorPower X M n) s)

/-- Ampleness is invariant under an actual isomorphism of sheaves.

[source] Stacks01PS
[locator] Definition 28.27.1, functorial invariance of the section criterion.
[relation] derived_isomorphism_invariance_statement
[status] statement
[scope] The isomorphism is an explicit parameter, and ampleness remains a conclusion.
-/
def tensorAmpleIsoInvariantStatement (M N : X.Modules) (_e : M ≅ N) : Prop :=
  TensorAmple X M ↔ TensorAmple X N

variable [IsIntegral X]

/-- Pointwise rational multiplication defines a natural tensor-presheaf map.

[source] Stacks0C4S
[locator] Lemma 31.15.4, local-equation multiplication, generalized from effective Cartier divisors.
[relation] derived_arbitrary_Cartier_construction
[source] ToricBaseline20261125
[locator] Toric/CartierAmplenessStatements.lean, cartierSectionTensorMap and cartierSectionTensorMap_tmul.
[relation] existing_definition_reuse
[status] definition
[scope] Naturality is supplied on actual pure tensors; no global tensor-of-sections assertion is used.
-/
def cartierTensorPresheafMap (D E : CartierDivisor X) :
    tensorPresheaf X (cartierSheaf X D) (cartierSheaf X E) ⟶
      (Scheme.Modules.toPresheafOfModules X).obj (cartierSheaf X (D + E)) where
  app U := ModuleCat.ofHom (cartierSectionTensorMap X D E U.unop)
  naturality {U V} i := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro s t
    apply Subtype.ext
    rfl

/-- The actual Cartier tensor multiplication map obtained by descent.

[source] Stacks0C4S
[locator] Lemma 31.15.4, local-equation generalization to arbitrary Cartier divisors.
[relation] actual_sheaf_morphism_construction
[source] ToricContinuation20261128
[locator] Toric/CartierTensorStatements.lean, cartierTensorPresheafMap and tensorSheafDesc.
[relation] specified_construction_dependency
[status] definition
[scope] The map is constructed before and independently of its isomorphism target.
-/
def cartierTensorMap (D E : CartierDivisor X) :
    tensorSheaf X (cartierSheaf X D) (cartierSheaf X E) ⟶ cartierSheaf X (D + E) :=
  tensorSheafDesc X _ _ _ (cartierTensorPresheafMap X D E)

/-- The prescribed Cartier multiplication map is an isomorphism.

[source] Stacks0C4S
[locator] Lemma 31.15.4, derived local-equation version for arbitrary Cartier divisors.
[relation] specified_isomorphism_statement
[status] statement
[scope] Named well-definedness obligation for cartierTensorIso; the actual map already exists.
-/
def cartierTensorIsomorphismStatement (D E : CartierDivisor X) : Prop :=
  IsIso (cartierTensorMap X D E)

/-- The specified Cartier isomorphism conditional on its named obligation.

[source] Stacks0C4S
[locator] Lemma 31.15.4, arbitrary Cartier local-equation generalization.
[relation] conditional_isomorphism_construction
[source] Mathlib401d
[locator] CategoryTheory.asIso.
[relation] existing_definition_reuse
[status] definition
[scope] The proof of IsIso is an explicit parameter and no instance is postulated globally.
-/
def cartierTensorIso (D E : CartierDivisor X) (h : cartierTensorIsomorphismStatement X D E) :
    tensorSheaf X (cartierSheaf X D) (cartierSheaf X E) ≅ cartierSheaf X (D + E) := by
  letI : IsIso (cartierTensorMap X D E) := h
  exact asIso (cartierTensorMap X D E)

/-- The fixed global map sends pure tensors to fixed Cartier section products.

[source] Stacks0C4S
[locator] Lemma 31.15.4, multiplication formula in local equations.
[relation] specified_section_formula_statement
[source] ToricBaseline20261125
[locator] Toric/CartierAmplenessStatements.lean, cartierSectionProduct.
[relation] existing_definition_reuse
[status] statement
[scope] Applies on every open without asserting that all tensor-sheaf sections are pure tensors or sums of section tensors globally.
-/
def cartierTensorSectionFormulaStatement (D E : CartierDivisor X) : Prop :=
  ∀ (U : X.Opens) (s : cartierSections X D U) (t : cartierSections X E U),
    (cartierTensorMap X D E).val.app (op U)
      (tensorSection X (cartierSheaf X D) (cartierSheaf X E) U s t) =
        cartierSectionProduct X D E U s t

/-- Cartier multiplication respects all actual restrictions.

[source] Stacks01CA
[locator] Section 17.16, naturality of the tensor pairing.
[relation] restriction_compatibility_statement
[source] ToricBaseline20261125
[locator] Toric/CartierSheafStatements.lean, cartierRestriction; Toric/CartierAmplenessStatements.lean, cartierSectionProduct.
[relation] existing_definition_reuse
[status] statement
[scope] All restrictions and products appearing below are fixed actual maps.
-/
def cartierTensorRestrictionStatement (D E : CartierDivisor X) : Prop :=
  ∀ (U V : X.Opens) (i : U ⟶ V) (s : cartierSections X D V) (t : cartierSections X E V),
    cartierRestriction X (D + E) i (cartierSectionProduct X D E V s t) =
      cartierSectionProduct X D E U (cartierRestriction X D i s) (cartierRestriction X E i t)

/-- The specified Cartier multiplication is compatible with tensor symmetry.

[source] Stacks01CA
[locator] Section 17.16, symmetry and commutative multiplication.
[relation] specified_commutative_diagram_statement
[source] Mathlib401d
[locator] CategoryTheory.eqToHom; Functor.mapIso.
[relation] existing_definition_reuse
[status] statement
[scope] The final transport uses the actual equality E+D=D+E in the Cartier group.
-/
def cartierTensorSymmetryStatement (D E : CartierDivisor X) : Prop :=
  (tensorSheafSymmetry X (cartierSheaf X D) (cartierSheaf X E)).hom ≫
      cartierTensorMap X E D ≫ eqToHom (congrArg (cartierSheaf X) (add_comm E D)) =
    cartierTensorMap X D E

/-- Recursive, specified comparison from tensor powers of O(D) to O(nD).

[source] Stacks01CU
[locator] Definition 17.25.6, nonnegative powers.
[relation] recursive_comparison_construction
[source] Stacks0C4S
[locator] Lemma 31.15.4, iterated local-equation multiplication.
[relation] derived_arbitrary_Cartier_construction
[source] ToricBaseline20261125
[locator] Toric/CartierSheafStatements.lean, zeroCartierSheafIso.
[relation] existing_definition_reuse
[status] definition
[scope] The zero branch uses the already proved structure-sheaf comparison; no isomorphism assumption is required to construct the map.
-/
def cartierTensorPowerMap (D : CartierDivisor X) :
    (n : ℕ) → tensorPower X (cartierSheaf X D) n ⟶ cartierSheaf X (n • D)
  | 0 => by
    simpa only [tensorPower, zero_nsmul] using (zeroCartierSheafIso X).hom
  | n + 1 =>
    tensorSheafMap X (cartierTensorPowerMap D n) (𝟙 (cartierSheaf X D)) ≫
      cartierTensorMap X (n • D) D ≫
        eqToHom (congrArg (cartierSheaf X) (by simp [succ_nsmul]))

/-- All the fixed tensor-power comparisons are isomorphisms.

[source] Stacks0C4S
[locator] Lemma 31.15.4, iterated using local Cartier equations.
[relation] derived_iterated_isomorphism_statement
[status] statement
[scope] Includes n=0 and concerns the fixed recursively constructed maps.
-/
def cartierTensorPowerIsomorphismStatement (D : CartierDivisor X) : Prop :=
  ∀ n : ℕ, IsIso (cartierTensorPowerMap X D n)

/-- The conditional isomorphism associated with the specified tensor-power map.

[source] Stacks0C4S
[locator] Lemma 31.15.4, iterated local-equation formulation.
[relation] conditional_isomorphism_construction
[source] Mathlib401d
[locator] CategoryTheory.asIso.
[relation] existing_definition_reuse
[status] definition
[scope] Requires the explicit family of named IsIso proofs.
-/
def cartierTensorPowerIso (D : CartierDivisor X)
    (h : cartierTensorPowerIsomorphismStatement X D) (n : ℕ) :
    tensorPower X (cartierSheaf X D) n ≅ cartierSheaf X (n • D) := by
  letI : IsIso (cartierTensorPowerMap X D n) := h n
  exact asIso (cartierTensorPowerMap X D n)

/-- The actual Cartier sheaf is invertible in the stated over-site formulation.

[source] Stacks0B8M
[locator] Lemma 17.25.4.
[relation] existing_local_trivialization_comparison
[source] ToricBaseline20261125
[locator] Toric/CartierSheafStatements.lean, cartierLocalSheafIso and cartierSheafLocallyRankOne.
[relation] existing_definition_reuse
[status] statement
[scope] The local equations and local isomorphisms are actual baseline constructions.
-/
def cartierInvertibilityStatement (D : CartierDivisor X) : Prop :=
  IsInvertibleSheaf X (cartierSheaf X D)

/-- The generic and Cartier-specific nonvanishing opens agree.

[source] Stacks01CY
[locator] Lemma 17.25.10, intrinsic section nonvanishing.
[relation] existing_construction_comparison_statement
[source] ToricBaseline20261125
[locator] Toric/CartierAmplenessStatements.lean, nonvanishingOpen.
[relation] existing_definition_reuse
[status] statement
[scope] Both opens are actual constructions on the same scheme and section.
-/
def cartierNonvanishingComparisonStatement (D : CartierDivisor X) : Prop :=
  ∀ s : cartierSections X D ⊤,
    sectionNonvanishingOpen X (cartierSheaf X D) s = nonvanishingOpen X D s

/-- The fixed power comparison transports the actual nonvanishing opens.

[source] Stacks01CY
[locator] Lemma 17.25.10, nonvanishing under an invertible sheaf isomorphism.
[relation] specified_power_map_comparison_statement
[source] ToricContinuation20261128
[locator] Toric/CartierTensorStatements.lean, cartierTensorPowerMap.
[relation] specified_map_dependency
[status] statement
[scope] Isomorphism is a separate theorem target, not an extra premise smuggled into this conclusion.
-/
def cartierTensorPowerNonvanishingStatement (D : CartierDivisor X) : Prop :=
  ∀ (n : ℕ) (s : Γ(tensorPower X (cartierSheaf X D) n, ⊤)),
    sectionNonvanishingOpen X (tensorPower X (cartierSheaf X D) n) s =
      nonvanishingOpen X (n • D) ((cartierTensorPowerMap X D n).val.app (op ⊤) s)

/-- The Cartier affine-basis definition agrees with actual tensor-power ampleness.

[source] Stacks01PS
[locator] Definition 28.27.1.
[relation] tensor_ample_definition_comparison
[source] Stacks01Q3
[locator] Proposition 28.27.13(1),(4).
[relation] affine_cover_affine_basis_comparison
[status] statement
[scope] The actual tensor-power maps and nonvanishing comparisons above support this bridge; none of their conclusions is assumed here.
-/
def cartierAmpleTensorComparisonStatement (D : CartierDivisor X) : Prop :=
  CartierAffineBasisAmple X D ↔ TensorAmple X (cartierSheaf X D)

/-- Isomorphic Cartier sheaves have equivalent Cartier ampleness conditions.

[source] Stacks01PS
[locator] Definition 28.27.1, isomorphism invariance.
[relation] derived_Cartier_isomorphism_invariance_statement
[source] Stacks01Q3
[locator] Proposition 28.27.13(1),(4).
[relation] affine_basis_formulation
[status] statement
[scope] The sheaf isomorphism is explicit; no linear-equivalence conclusion is assumed.
-/
def cartierAmpleIsoInvariantStatement (D E : CartierDivisor X)
    (_e : cartierSheaf X D ≅ cartierSheaf X E) : Prop :=
  CartierAffineBasisAmple X D ↔ CartierAffineBasisAmple X E

end Toric.CartierTensorStatements
