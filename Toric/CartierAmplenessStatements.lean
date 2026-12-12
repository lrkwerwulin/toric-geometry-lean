module
public import Toric.CartierSheafStatements
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Cartier-section nonvanishing and concrete ampleness conditions

The objects below are actual sections and opens of an integral scheme.
The Cartier predicates use O(nD). Comparison with the usual tensor-power
definition of an ample invertible sheaf remains a separate mathematical
bridge: the pinned library has no installed sheaf tensor-power interface.
No general IsAmple class or Fano conclusion is asserted here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

namespace Toric.CartierAmplenessStatements

open CartierDivisorStatements CartierSheafStatements

universe u

variable (X : Scheme.{u})

set_option backward.isDefEq.respectTransparency false in
/-- A section on the top open gives its actual compatible restriction family.

[source] Stacks01AM; Mathlib401d
[locator] Definition 17.4.1, tag 01AM; PresheafOfModules.sectionsMk and map_comp_apply.
[relation] auxiliary_actual_construction
[status] definition
[scope] This uses the genuine restriction maps of an arbitrary Scheme.Modules object.
-/
def globalSectionFamily (M : X.Modules) (s : Γ(M, ⊤)) : M.sections :=
  PresheafOfModules.sectionsMk (M := M.val)
    (fun U => M.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s)
    (by
      intro U V i
      rw [← M.val.map_comp_apply]
      rfl)

/-- Evaluation sends the free generator indexed by a global section to that section.

[source] Stacks01AM; Mathlib401d
[locator] Definition 17.4.1, tag 01AM; SheafOfModules.freeHomEquiv.
[relation] direct_implementation
[status] definition
[scope] The domain is the actual coproduct of copies of the structure module indexed by all top-open sections; surjectivity is not assumed.
-/
def globalEvaluation (M : X.Modules) :
    SheafOfModules.free (R := X.ringCatSheaf) Γ(M, ⊤) ⟶ M :=
  M.freeHomEquiv.symm (globalSectionFamily X M)

/-- The constructed evaluation morphism has the prescribed generator formula.

[source] Stacks01AM; Mathlib401d
[locator] Definition 17.4.1, tag 01AM; SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection.
[relation] auxiliary_verification
[status] proved
[scope] This verifies the fixed evaluation morphism rather than merely asserting existence of some epimorphism.
-/
theorem globalEvaluation_generator (M : X.Modules) (s : Γ(M, ⊤)) :
    SheafOfModules.sectionsMap (globalEvaluation X M) (SheafOfModules.freeSection s) =
      globalSectionFamily X M s :=
  SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection _ _

/-- Global generation expressed by the fixed actual evaluation morphism.

[source] Stacks01AM; Mathlib401d
[locator] Definition 17.4.1, tag 01AM; SheafOfModules.GeneratingSections.epi.
[relation] direct_categorical_formulation
[status] definition
[scope] This is a property of an actual sheaf, not an opaque field added to a line-bundle structure. No instance of this property is postulated.
-/
def GloballyGenerated (M : X.Modules) : Prop := Epi (globalEvaluation X M)

variable [IsIntegral X]

/-- The proved O(0) comparison as an actual linear equivalence on each open.

[source] Stacks01X5; Mathlib401d
[locator] Lemma 31.26.3, tag 01X5; LinearEquiv.ofBijective; CartierSheafStatements.structureToZeroCartierSheaf_injective and surjective.
[relation] derived_construction
[status] definition
[scope] Includes the empty open and uses the already proved regular-germ recovery theorem.
-/
def zeroSectionEquiv (U : X.Opens) : Γ(X, U) ≃ₗ[Γ(X, U)] cartierSections X 0 U :=
  LinearEquiv.ofBijective (structureSectionToZero X U)
    ⟨structureToZeroCartierSheaf_injective X U,
      structureToZeroCartierSheaf_surjective X U⟩

/-- The regular coefficient f*s of a Cartier section in a specified local equation.

[source] Stacks02AR; Stacks01CY; Mathlib401d
[locator] Definition 111.49.1(7), tag 02AR; Lemma 17.25.10, tag 01CY; cartierLocalZeroEquiv.
[relation] derived_local_coordinate_construction
[status] definition
[scope] f represents D on U, so O(D)|U=f inverse times O. The coefficient is an actual element of Γ(X,U), not just a function-field element.
-/
def localCoefficientEquiv (D : CartierDivisor X) (U : X.Opens)
    (f : X.functionFieldˣ) (hf : RepresentsOn X D U f) :
    cartierSections X D U ≃ₗ[Γ(X, U)] Γ(X, U) :=
  (cartierLocalZeroEquiv X D U f hf).trans (zeroSectionEquiv X U).symm

/-- The regular local coefficient has exactly the expected rational germ.

[source] Stacks02AR; Stacks01CY; Mathlib401d
[locator] Definition 111.49.1(7), tag 02AR; Lemma 17.25.10, tag 01CY; LinearEquiv.apply_symm_apply.
[relation] derived_coordinate_identity
[status] proved
[scope] The equality is in the actual function field via the fixed local-ring embedding.
-/
theorem localCoefficient_germ (D : CartierDivisor X) (U : X.Opens)
    (f : X.functionFieldˣ) (hf : RepresentsOn X D U f)
    (s : cartierSections X D U) (x : U) :
    sectionGermFunction X U (localCoefficientEquiv X D U f hf s) x =
      (f : X.functionField) * s.val x := by
  exact congrArg (fun t : cartierSections X 0 U => t.val x)
    ((zeroSectionEquiv X U).apply_symm_apply (cartierLocalZeroEquiv X D U f hf s))

/-- A rational value is a unit in the actual local ring.

[source] Stacks01CY; Mathlib401d
[locator] Lemma 17.25.10, tag 01CY; local rank-one trivialization and Units.map.
[relation] derived_local_coordinate_predicate
[status] definition
[scope] Membership requires a local-ring unit preimage; nonzero in the function field alone is insufficient.
-/
def RegularUnitValue (x : X) (q : X.functionField) : Prop :=
  ∃ v : (X.presheaf.stalk x)ˣ,
    algebraMap (X.presheaf.stalk x) X.functionField (v : X.presheaf.stalk x) = q

/-- The local-unit condition on a regular section is precisely membership in its basic open.

[source] Stacks01CY; Mathlib401d
[locator] Lemma 17.25.10, tag 01CY; Scheme.mem_basicOpen; IsFractionRing.injective.
[relation] derived_verification
[status] proved
[scope] This verifies that the local nonvanishing test uses the residue-field criterion for a rank-one local module.
-/
theorem regularUnitValue_germ_iff (U : X.Opens) (r : Γ(X, U)) (x : U) :
    RegularUnitValue X x.val (sectionGermFunction X U r x) ↔ x.val ∈ X.basicOpen r := by
  rw [X.mem_basicOpen r x.val x.property]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    exact IsFractionRing.injective (X.presheaf.stalk x.val) X.functionField hv
  · rintro ⟨v, hv⟩
    exact ⟨v, congrArg (algebraMap (X.presheaf.stalk x.val) X.functionField) hv⟩

/-- Multiplication by a local unit preserves the local-unit-value predicate.

[source] Stacks02AR; Stacks01CY; Mathlib401d
[locator] Definition 111.49.1(7), tag 02AR; Lemma 17.25.10, tag 01CY; Units inverse and multiplication laws.
[relation] elementary_derived
[status] proved
[scope] An explicit algebraic calculation supporting representative independence.
-/
theorem regularUnitValue_mul_iff (x : X) (v : (X.presheaf.stalk x)ˣ)
    (q : X.functionField) :
    RegularUnitValue X x
      (algebraMap (X.presheaf.stalk x) X.functionField (v : X.presheaf.stalk x) * q) ↔
      RegularUnitValue X x q := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨v⁻¹ * w, ?_⟩
    change (algebraMap (X.presheaf.stalk x) X.functionField)
      ((v⁻¹ : (X.presheaf.stalk x)ˣ).val * w.val) = q
    rw [map_mul, hw, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  · rintro ⟨w, hw⟩
    exact ⟨v * w, by simp only [Units.val_mul, map_mul, hw]⟩

/-- Equivalent Cartier equations give the same nonvanishing condition.

[source] Stacks02AR; Stacks01CY
[locator] Definition 111.49.1(7), tag 02AR, quotient by local units; Lemma 17.25.10, tag 01CY.
[relation] derived_representative_independence
[status] proved
[scope] No choice-independence hypothesis is added to the construction.
-/
theorem sameCartierGermUnitIff (x : X) (f g : X.functionFieldˣ)
    (hfg : quotientGerm X x f = quotientGerm X x g) (q : X.functionField) :
    RegularUnitValue X x ((f : X.functionField) * q) ↔
      RegularUnitValue X x ((g : X.functionField) * q) := by
  obtain ⟨v, hv⟩ := (QuotientGroup.eq_iff_div_mem).mp hfg
  have heq : f = stalkUnitMap X x v * g := by
    rw [hv]
    exact (div_mul_cancel f g).symm
  rw [heq]
  change RegularUnitValue X x
    ((algebraMap (X.presheaf.stalk x) X.functionField (v : X.presheaf.stalk x) *
      (g : X.functionField)) * q) ↔ _
  rw [mul_assoc]
  exact regularUnitValue_mul_iff X x v _

/-- Nonvanishing of an actual global Cartier section at a point.

[source] Stacks01CY; Stacks02AR
[locator] Lemma 17.25.10, tag 01CY; Definition 111.49.1(7), tag 02AR.
[relation] local_equation_implementation
[status] definition
[scope] A local equation is chosen from the actual Cartier local condition. Independence follows from sameCartierGermUnitIff. This is nonvanishing in the line-bundle fiber, not merely a nonzero rational function.
-/
def SectionNonvanishing (D : CartierDivisor X) (s : cartierSections X D ⊤) (x : X) : Prop :=
  RegularUnitValue X x
    (((localEquationAt X D x).equation : X.functionField) * s.val ⟨x, trivial⟩)

/-- The nonvanishing locus as an actual union of basic opens of local regular coefficients.

[source] Stacks01CY; Mathlib401d
[locator] Lemma 17.25.10, tag 01CY; Scheme.basicOpen and complete lattice of opens.
[relation] derived_open_construction
[status] definition
[scope] The union ranges over actual Cartier local equations and the actual restrictions of the supplied global section. Its intrinsic pointwise interpretation is proved below.
-/
def nonvanishingOpen (D : CartierDivisor X) (s : cartierSections X D ⊤) : X.Opens :=
  ⨆ (U : X.Opens) (f : X.functionFieldˣ) (hf : RepresentsOn X D U f),
    X.basicOpen (localCoefficientEquiv X D U f hf
      (cartierRestriction X D (homOfLE le_top) s))

/-- The constructed open is exactly the local-unit nonvanishing locus.

[source] Stacks01CY; Stacks02AR; Mathlib401d
[locator] Lemma 17.25.10, tag 01CY; Definition 111.49.1(7), tag 02AR; Scheme.mem_basicOpen.
[relation] proved_integral_Cartier_specialization
[status] proved
[scope] Establishes actual openness and representative independence without assuming a comparison with sheaf tensor powers.
-/
theorem mem_nonvanishingOpen_iff (D : CartierDivisor X)
    (s : cartierSections X D ⊤) (x : X) :
    x ∈ nonvanishingOpen X D s ↔ SectionNonvanishing X D s x := by
  simp only [nonvanishingOpen, Opens.mem_iSup]
  constructor
  · rintro ⟨U, f, hf, hx⟩
    have hxU : x ∈ U := X.basicOpen_le _ hx
    have hr := (regularUnitValue_germ_iff X U
      (localCoefficientEquiv X D U f hf
        (cartierRestriction X D (homOfLE le_top) s)) ⟨x, hxU⟩).mpr hx
    rw [localCoefficient_germ] at hr
    exact (sameCartierGermUnitIff X x f (localEquationAt X D x).equation
      ((hf x hxU).trans ((localEquationAt X D x).represents x
        (localEquationAt X D x).mem).symm) _).mp hr
  · intro hx
    let e := localEquationAt X D x
    refine ⟨e.neighborhood, e.equation, e.represents, ?_⟩
    apply (regularUnitValue_germ_iff X e.neighborhood _ ⟨x, e.mem⟩).mp
    rw [localCoefficient_germ]
    exact hx

/-- Global generation has the expected pointwise nonvanishing criterion for O(D).

[source] Stacks01AN; Stacks01CY; Mathlib401d
[locator] Lemma 17.4.2, tag 01AN; Lemma 17.25.10, tag 01CY; SheafOfModules.GeneratingSections.
[relation] specialized_statement
[status] statement
[scope] The evaluation map and nonvanishing locus are fixed actual constructions. Their epimorphism/stalk comparison remains to be proved; it is not made an input to those constructions.
-/
def globalGenerationNonvanishingStatement (D : CartierDivisor X) : Prop :=
  GloballyGenerated X (cartierSheaf X D) ↔
    ∀ x : X, ∃ s : cartierSections X D ⊤, x ∈ nonvanishingOpen X D s

/-- The actual sheaf of the n-th Cartier multiple.

[source] Stacks01PS; Stacks02AR
[locator] Definition 28.27.1, tag 01PS; Definition 111.49.1(7), tag 02AR.
[relation] Cartier_multiple_construction
[status] definition
[scope] This is O(nD) constructed from the actual Cartier group. Its identification with O(D) tensor-power n is not silently assumed.
-/
def cartierMultipleSheaf (D : CartierDivisor X) (n : ℕ) : X.Modules :=
  cartierSheaf X (n • D)

/-- The concrete affine nonvanishing-cover condition for positive Cartier multiples.

[source] Stacks01PS
[locator] Definition 28.27.1, tag 01PS, conditions (1)-(2).
[relation] Cartier_form_pending_tensor_comparison
[status] definition
[scope] Quasi-compactness is explicit as CompactSpace X. The sections belong to actual O(nD), n positive. This project predicate is not declared equivalent to an existing generic IsAmple class.
-/
def CartierAffineCoverAmple (D : CartierDivisor X) : Prop :=
  CompactSpace X ∧ ∀ x : X, ∃ (n : ℕ) (_ : 0 < n)
    (s : cartierSections X (n • D) ⊤),
    x ∈ nonvanishingOpen X (n • D) s ∧ IsAffineOpen (nonvanishingOpen X (n • D) s)

/-- The family of actual affine nonvanishing opens from positive Cartier multiples.

[source] Stacks01Q3; Stacks01CY
[locator] Proposition 28.27.13(4), tag 01Q3; Lemma 17.25.10, tag 01CY.
[relation] Cartier_form_pending_tensor_comparison
[status] definition
[scope] Each family member is an actual open subscheme with an IsAffineOpen condition; arbitrary abstract sets are not substituted.
-/
def affineNonvanishingFamily (D : CartierDivisor X) : Set (Set X) :=
  {V | ∃ (n : ℕ) (_ : 0 < n) (s : cartierSections X (n • D) ⊤),
    IsAffineOpen (nonvanishingOpen X (n • D) s) ∧
      V = (nonvanishingOpen X (n • D) s : Set X)}

/-- Cartier ampleness in the affine-basis formulation.

[source] Stacks01Q3
[locator] Proposition 28.27.13(1) and (4), tag 01Q3.
[relation] Cartier_form_pending_tensor_comparison
[status] definition
[scope] The source assumes quasi-compact X, retained here. No quasi-separatedness hypothesis is silently dropped from the different eventual-global-generation criteria (7)-(9).
-/
def CartierAffineBasisAmple (D : CartierDivisor X) : Prop :=
  CompactSpace X ∧ IsTopologicalBasis (affineNonvanishingFamily X D)

/-- Every member of the displayed family is genuinely open.

[source] Stacks01CY; Mathlib401d
[locator] Lemma 17.25.10, tag 01CY; TopologicalSpace.Opens.isOpen.
[relation] auxiliary_verification
[status] proved
[scope] This is a consequence of the concrete open construction and does not prove ampleness.
-/
theorem affineNonvanishingFamily_isOpen (D : CartierDivisor X)
    (V : Set X) (hV : V ∈ affineNonvanishingFamily X D) : IsOpen V := by
  obtain ⟨n, hn, s, ha, rfl⟩ := hV
  exact (nonvanishingOpen X (n • D) s).isOpen

/-- The Cartier affine-cover and affine-basis criteria should coincide.

[source] Stacks01Q3; Stacks01PS
[locator] Proposition 28.27.13(1) and (4), tag 01Q3; Definition 28.27.1, tag 01PS.
[relation] specialized_statement
[status] statement
[scope] This target concerns the two concrete Cartier predicates above. The source uses tensor powers; importing that theorem requires the separate multiplicative/tensor comparison. No such comparison is asserted proved here.
-/
def cartierAmpleCoverBasisStatement (D : CartierDivisor X) : Prop :=
  CartierAffineCoverAmple X D ↔ CartierAffineBasisAmple X D

/-- The affine-basis condition already implies the concrete affine-cover condition.

[source] Stacks01Q3; Mathlib401d
[locator] Proposition 28.27.13(4) implies (1), tag 01Q3; IsTopologicalBasis.exists_subset_of_mem_open.
[relation] elementary_topological_direction
[status] proved
[scope] This direction uses only the definitions of the actual opens and topological basis. It does not need a tensor-power comparison or quasi-separatedness.
-/
theorem cartierAffineBasisAmple_implies_cover (D : CartierDivisor X)
    (hD : CartierAffineBasisAmple X D) : CartierAffineCoverAmple X D := by
  refine ⟨hD.1, fun x => ?_⟩
  obtain ⟨V, hV, hx, hsub⟩ := hD.2.exists_subset_of_mem_open
    (show x ∈ (Set.univ : Set X) from trivial) isOpen_univ
  obtain ⟨n, hn, s, ha, rfl⟩ := hV
  exact ⟨n, hn, s, hx, ha⟩

/-- Actual Cartier sections multiply as rational functions into O(D+E).

[source] Stacks02AR; Stacks01X5
[locator] Definition 111.49.1(7), tag 02AR, multiplication in the meromorphic-unit quotient; Lemma 31.26.3, tag 01X5.
[relation] derived_multiplicative_construction
[status] definition
[scope] Local equations are extracted from the Cartier condition, and regularity of the product is proved in each actual local ring. This is the concrete multiplication preceding a sheaf tensor-product comparison.
-/
def cartierSectionProduct (D E : CartierDivisor X) (U : X.Opens)
    (s : cartierSections X D U) (t : cartierSections X E U) :
    cartierSections X (D + E) U :=
  ⟨fun x => s.val x * t.val x, by
    refine ⟨fun x y => congrArg₂ (· * ·) (s.property.1 x y) (t.property.1 x y), ?_⟩
    intro x f hf
    let d := localEquationAt X D x.val
    let e := localEquationAt X E x.val
    have hd := d.represents x.val d.mem
    have he := e.represents x.val e.mem
    have hde : quotientGerm X x.val (d.equation * e.equation) =
        cartierGerm X (D + E) x.val := by
      change quotientGerm X x.val (d.equation * e.equation) =
        cartierGerm X D x.val * cartierGerm X E x.val
      rw [map_mul, hd, he]
    apply (sameCartierGermRegularIff X x.val f (d.equation * e.equation)
      (hf.trans hde.symm) (s.val x * t.val x)).mpr
    change ((d.equation : X.functionField) * (e.equation : X.functionField)) *
      (s.val x * t.val x) ∈ regularGermRange X x.val
    rw [mul_mul_mul_comm]
    exact (regularGermRange X x.val).mul_mem (s.property.2 x d.equation hd)
      (t.property.2 x e.equation he)⟩

/-- The actual section product is bilinear over the structure ring of the same open.

[source] Stacks02AR; Stacks01X5; Mathlib401d
[locator] Definition 111.49.1(7), tag 02AR; Lemma 31.26.3, tag 01X5; LinearMap.
[relation] derived_bilinear_construction
[status] definition
[scope] The scalar action is the existing action through actual regular germs. No independent scalar structure is introduced to force the formula.
-/
def cartierSectionProductBilinear (D E : CartierDivisor X) (U : X.Opens) :
    cartierSections X D U →ₗ[Γ(X, U)]
      cartierSections X E U →ₗ[Γ(X, U)] cartierSections X (D + E) U where
  toFun s := {
    toFun := cartierSectionProduct X D E U s
    map_add' t v := by apply Subtype.ext; funext x; exact mul_add _ _ _
    map_smul' r t := by
      apply Subtype.ext
      funext x
      exact mul_left_comm _ _ _ }
  map_add' s t := by ext v; exact add_mul _ _ _
  map_smul' r s := by ext t; exact mul_assoc _ _ _

/-- Tensor multiplication of the actual section modules on one open.

[source] Stacks02AR; Stacks01X5; Mathlib401d
[locator] Definition 111.49.1(7), tag 02AR; Lemma 31.26.3, tag 01X5; TensorProduct.lift.
[relation] derived_tensor_linearization
[status] definition
[scope] This is a tensor product of section modules over Γ(U), not a falsely named tensor product of sheaves. On arbitrary opens, section-module tensor products need not compute sheaf tensor products.
-/
def cartierSectionTensorMap (D E : CartierDivisor X) (U : X.Opens) :
    TensorProduct Γ(X, U) (cartierSections X D U) (cartierSections X E U) →ₗ[Γ(X, U)]
      cartierSections X (D + E) U :=
  TensorProduct.lift (cartierSectionProductBilinear X D E U)

/-- The tensor-linearized map retains pointwise rational multiplication.

[source] Stacks02AR; Mathlib401d
[locator] Definition 111.49.1(7), tag 02AR; TensorProduct.lift.tmul.
[relation] auxiliary_verification
[status] proved
[scope] The prescribed multiplication map is verified on actual pure tensors.
-/
theorem cartierSectionTensorMap_tmul (D E : CartierDivisor X) (U : X.Opens)
    (s : cartierSections X D U) (t : cartierSections X E U) :
    cartierSectionTensorMap X D E U (TensorProduct.tmul Γ(X, U) s t) =
      cartierSectionProduct X D E U s t := rfl

/-- Local tensor multiplication should be an isomorphism where both equations are single-valued.

[source] Stacks02AR; Stacks01CY; Mathlib401d
[locator] Definition 111.49.1(7), tag 02AR; Lemma 17.25.10, tag 01CY; localCoefficientEquiv and TensorProduct.lift.
[relation] derived_local_tensor_statement
[status] statement
[scope] The premise supplies actual local Cartier equations, not bijectivity. The conclusion concerns the fixed section-module multiplication map. It is a concrete local step toward O(D+E) versus sheaf tensor product; no global sheaf tensor API is claimed present.
-/
def localCartierTensorComparisonStatement (D E : CartierDivisor X) (U : X.Opens) : Prop :=
  ∀ (f g : X.functionFieldˣ), RepresentsOn X D U f → RepresentsOn X E U g →
    Function.Bijective (cartierSectionTensorMap X D E U)

/-- The product of actual local equations represents the sum Cartier divisor.

[source] Stacks02AR
[locator] Definition 111.49.1(7), tag 02AR, group operation in the quotient of meromorphic units by regular units.
[relation] direct_group_law_verification
[status] proved
[scope] The operation is the existing additive operation of the concrete CartierDivisor group.
-/
theorem representsOn_add (D E : CartierDivisor X) (U : X.Opens)
    (f g : X.functionFieldˣ) (hf : RepresentsOn X D U f) (hg : RepresentsOn X E U g) :
    RepresentsOn X (D + E) U (f * g) := by
  intro x hx
  change quotientGerm X x (f * g) = cartierGerm X D x * cartierGerm X E x
  rw [map_mul, hf x hx, hg x hx]

/-- Local regular coordinates turn the fixed section product into multiplication.

[source] Stacks02AR; Stacks01CY; Mathlib401d
[locator] Definition 111.49.1(7), tag 02AR; Lemma 17.25.10, tag 01CY; RingHom.map_mul.
[relation] derived_coordinate_identity
[status] proved
[scope] The identity uses the fixed multiplication and the fixed localCoefficientEquiv, which will identify the prescribed tensor map rather than an arbitrary isomorphic module.
-/
theorem localCoefficient_product (D E : CartierDivisor X) (U : X.Opens)
    (f g : X.functionFieldˣ) (hf : RepresentsOn X D U f) (hg : RepresentsOn X E U g)
    (s : cartierSections X D U) (t : cartierSections X E U) :
    localCoefficientEquiv X (D + E) U (f * g) (representsOn_add X D E U f g hf hg)
      (cartierSectionProduct X D E U s t) =
      localCoefficientEquiv X D U f hf s * localCoefficientEquiv X E U g hg t := by
  apply (zeroSectionEquiv X U).injective
  apply Subtype.ext
  funext x
  change sectionGermFunction X U
    (localCoefficientEquiv X (D + E) U (f * g) (representsOn_add X D E U f g hf hg)
      (cartierSectionProduct X D E U s t)) x =
    sectionGermFunction X U
      (localCoefficientEquiv X D U f hf s * localCoefficientEquiv X E U g hg t) x
  rw [localCoefficient_germ, map_mul]
  change ((f : X.functionField) * (g : X.functionField)) * (s.val x * t.val x) =
    sectionGermFunction X U (localCoefficientEquiv X D U f hf s) x *
      sectionGermFunction X U (localCoefficientEquiv X E U g hg t) x
  rw [localCoefficient_germ, localCoefficient_germ, mul_mul_mul_comm]

/-- On an open with two actual Cartier equations, tensor multiplication is bijective.

[source] Stacks02AR; Stacks01CY; Mathlib401d
[locator] Definition 111.49.1(7), tag 02AR; Lemma 17.25.10, tag 01CY; TensorProduct.congr, TensorProduct.lid, and the verified localCoefficient_product.
[relation] derived_local_tensor_proof
[status] proved
[scope] Proves the fixed section-module tensor comparison using actual local equations, not a bijectivity assumption. A global sheaf tensor-product object and its descent comparison remain separate work.
-/
theorem localCartierTensorComparison (D E : CartierDivisor X) (U : X.Opens) :
    localCartierTensorComparisonStatement X D E U := by
  intro f g hf hg
  let eD := localCoefficientEquiv X D U f hf
  let eE := localCoefficientEquiv X E U g hg
  let eDE := localCoefficientEquiv X (D + E) U (f * g)
    (representsOn_add X D E U f g hf hg)
  let e := ((TensorProduct.congr eD eE).trans
    (TensorProduct.lid Γ(X, U) Γ(X, U))).trans eDE.symm
  have heq : e.toLinearMap = cartierSectionTensorMap X D E U := by
    apply TensorProduct.ext'
    intro s t
    apply eDE.injective
    change eDE (eDE.symm (eD s * eE t)) = eDE (cartierSectionProduct X D E U s t)
    rw [eDE.apply_symm_apply]
    exact (localCoefficient_product X D E U f g hf hg s t).symm
  rw [← heq]
  exact e.bijective

/-- The zero-Cartier nonvanishing open is the ordinary basic open of the regular section.

[source] Stacks01CY; Mathlib401d
[locator] Lemma 17.25.10, tag 01CY; Scheme.mem_basicOpen_top and the proved O(0) comparison.
[relation] verified_special_case
[status] proved
[scope] This identifies the newly constructed open with an existing geometric open on the same scheme.
-/
theorem nonvanishingOpen_zeroSection (r : Γ(X, ⊤)) :
    nonvanishingOpen X 0 (structureSectionToZero X ⊤ r) = X.basicOpen r := by
  ext x
  refine (mem_nonvanishingOpen_iff X 0 (structureSectionToZero X ⊤ r) x).trans ?_
  let e := localEquationAt X 0 x
  have hq : quotientGerm X x e.equation = quotientGerm X x 1 :=
    (e.represents x e.mem).trans ((quotientGerm X x).map_one).symm
  change RegularUnitValue X x
    ((e.equation : X.functionField) * (structureSectionToZero X ⊤ r).val ⟨x, trivial⟩) ↔ _
  rw [sameCartierGermUnitIff X x e.equation 1 hq]
  change RegularUnitValue X x (1 * sectionGermFunction X ⊤ r ⟨x, trivial⟩) ↔ _
  rw [one_mul]
  exact regularUnitValue_germ_iff X ⊤ r ⟨x, trivial⟩

/-- On an affine integral scheme the zero Cartier divisor satisfies the affine-basis condition.

[source] Stacks01PS; Stacks01Q3; Mathlib401d
[locator] Definition 28.27.1, tag 01PS; Proposition 28.27.13(4), tag 01Q3; AlgebraicGeometry.isBasis_basicOpen and IsAffineOpen.basicOpen.
[relation] derived_affine_special_case
[status] proved
[scope] Gives a non-vacuous verified example of the concrete Cartier predicate. The proof is directly by actual principal affine opens and does not use an unproved general tensor-power comparison.
-/
theorem zeroCartierAffineBasisAmple [IsAffine X] : CartierAffineBasisAmple X 0 := by
  refine ⟨inferInstance, isTopologicalBasis_of_isOpen_of_nhds
    (affineNonvanishingFamily_isOpen X 0) ?_⟩
  intro x V hx hV
  obtain ⟨W, ⟨r, rfl⟩, hxr, hrV⟩ :=
    Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen X) (U := ⟨V, hV⟩) hx
  refine ⟨(X.basicOpen r : Set X), ?_, hxr, hrV⟩
  refine ⟨1, zero_lt_one, ?_⟩
  rw [nsmul_zero]
  refine ⟨structureSectionToZero X ⊤ r, ?_, ?_⟩
  · rw [nonvanishingOpen_zeroSection]
    exact (isAffineOpen_top X).basicOpen r
  · exact congrArg (fun U : X.Opens => (U : Set X)) (nonvanishingOpen_zeroSection X r).symm

end Toric.CartierAmplenessStatements
