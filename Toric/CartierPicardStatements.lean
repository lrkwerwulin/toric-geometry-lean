module
public import Toric.CartierTensorStatements
public import Mathlib.Data.Quot

/-!
# Actual invertible-sheaf classes and the Cartier–Picard comparison

PicardClass is the quotient of actual invertible module sheaves by actual
sheaf isomorphism. Its binary operation is descended from the previously
constructed sheaf tensor product, conditional on named closure and quotient
compatibility obligations. The fixed Cartier map sends D to [O(D)].

The quotient descent, bijectivity and group compatibility targets are
separate proposition definitions. No Picard group instance, arbitrary
equivalence, or new axiom is postulated. On an integral scheme every
invertible sheaf has a regular meromorphic section, without a Noetherian or
normality assumption; this is the generality used for the representation
target, extending the normal-variety formulation in Cox–Little–Schenck.
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry

namespace Toric.CartierPicardStatements
open CartierDivisorStatements CartierSheafStatements CartierTensorStatements

universe u
variable (X : Scheme.{u})

/-- Actual module sheaves together with the local rank-one condition.

[source] Stacks01CR
[locator] Section 17.25, Definition 17.25.1 and Lemma 17.25.4.
[relation] scheme_local_rank_one_implementation
[source] ToricContinuation20261128
[locator] Toric/CartierTensorStatements.lean, IsInvertibleSheaf.
[relation] existing_definition_reuse
[status] definition
[scope] The underlying object is an actual X.Modules object, not a Cartier class renamed as a line bundle.
-/
abbrev InvertibleSheaf := {M : X.Modules // IsInvertibleSheaf X M}

/-- Equivalence of actual invertible sheaves by actual sheaf isomorphism.

[source] Stacks01CX
[locator] Definition 17.25.9, isomorphism classes of invertible sheaves.
[relation] actual_setoid_implementation
[source] Mathlib401d
[locator] CategoryTheory.Iso.refl, Iso.symm and Iso.trans; Setoid.
[relation] existing_definition_reuse
[status] definition
[scope] Reflexivity, symmetry and transitivity are supplied by actual categorical isomorphisms.
-/
def invertibleSheafIsoSetoid : Setoid (InvertibleSheaf X) where
  r M N := Nonempty (M.val ≅ N.val)
  iseqv := ⟨fun M => ⟨Iso.refl M.val⟩,
    fun {_ _} h => ⟨(Classical.choice h).symm⟩,
    fun {_ _ _} h₁ h₂ => ⟨Classical.choice h₁ ≪≫ Classical.choice h₂⟩⟩

/-- The actual quotient type of invertible-sheaf isomorphism classes.

[source] Stacks01CX
[locator] Definition 17.25.9.
[relation] underlying_Picard_class_type_implementation
[source] Mathlib401d
[locator] Quotient.
[relation] existing_definition_reuse
[status] definition
[scope] This is the class type underlying Pic(X). Its tensor operation and group laws are handled separately below.
-/
abbrev PicardClass := Quotient (invertibleSheafIsoSetoid X)

/-- The class of a specified actual invertible sheaf.

[source] Stacks01CX
[locator] Definition 17.25.9.
[relation] quotient_class_construction
[source] Mathlib401d
[locator] Quotient.mk.
[relation] existing_definition_reuse
[status] definition
[scope] The quotient relation is the actual isomorphism relation above.
-/
def picardClass (M : InvertibleSheaf X) : PicardClass X :=
  Quotient.mk (invertibleSheafIsoSetoid X) M

/-- Two representatives have equal classes exactly when their actual sheaves are isomorphic.

[source] Stacks01CX
[locator] Definition 17.25.9.
[relation] quotient_exactness_statement
[source] Mathlib401d
[locator] Mathlib/Data/Quot.lean, Quotient.eq.
[relation] existing_theorem_specialization_target
[status] statement
[scope] Equality is in the actual sheaf quotient and the right side is an actual categorical isomorphism type.
-/
def picardClassEqualityStatement (M N : InvertibleSheaf X) : Prop :=
  picardClass X M = picardClass X N ↔ Nonempty (M.val ≅ N.val)

/-- The actual structure-module sheaf as an invertible sheaf.

[source] Stacks01CT
[locator] Lemma 17.25.5, tensor unit among invertible modules.
[relation] actual_unit_construction
[source] Mathlib401d
[locator] Mathlib/Algebra/Category/ModuleCat/Sheaf.lean, SheafOfModules.unit; CategoryTheory.Iso.refl.
[relation] existing_definition_reuse
[status] definition
[scope] A local rank-one witness is supplied on the top open for every point.
-/
def unitInvertibleSheaf : InvertibleSheaf X :=
  ⟨SheafOfModules.unit X.ringCatSheaf,
    fun _ => ⟨⊤, trivial, ⟨Iso.refl _⟩⟩⟩

/-- The fixed unit class represented by the structure-module sheaf.

[source] Stacks01CX
[locator] Definition 17.25.9, tensor unit class.
[relation] actual_identity_class_construction
[status] definition
[scope] Does not assume any group structure on PicardClass.
-/
def unitPicardClass : PicardClass X := picardClass X (unitInvertibleSheaf X)

/-- Tensoring actual invertible sheaves, conditional only on the named closure theorem.

[source] Stacks01CT
[locator] Lemma 17.25.5(1).
[relation] conditional_tensor_closure_construction
[source] ToricContinuation20261128
[locator] Toric/CartierTensorStatements.lean, tensorSheaf and tensorInvertibleStatement.
[relation] existing_definition_reuse
[status] definition
[scope] The proof input supplies local rank one of the fixed tensor object and contains no quotient law or Cartier comparison.
-/
def tensorInvertibleSheaf
    (ht : ∀ M N : X.Modules, tensorInvertibleStatement X M N)
    (M N : InvertibleSheaf X) : InvertibleSheaf X :=
  ⟨tensorSheaf X M.val N.val, ht M.val N.val M.property N.property⟩

/-- The fixed tensor operation respects the actual isomorphism quotient.

[source] Stacks01CT
[locator] Lemma 17.25.5(1), functorial tensor products.
[relation] quotient_operation_well_definedness_statement
[source] Stacks01CX
[locator] Definition 17.25.9.
[relation] actual_class_operation_formulation
[status] statement
[scope] The hypotheses are actual isomorphisms of the factors. This named obligation is supplied explicitly to the quotient-operation constructor.
-/
def tensorClassWellDefinedStatement
    (ht : ∀ M N : X.Modules, tensorInvertibleStatement X M N) : Prop :=
  ∀ M N M' N' : InvertibleSheaf X,
    Nonempty (M.val ≅ M'.val) → Nonempty (N.val ≅ N'.val) →
      picardClass X (tensorInvertibleSheaf X ht M N) =
        picardClass X (tensorInvertibleSheaf X ht M' N')

/-- The quotient binary operation induced by the actual sheaf tensor product.

[source] Stacks01CX
[locator] Definition 17.25.9.
[relation] quotient_tensor_operation_construction
[source] Mathlib401d
[locator] Mathlib/Data/Quot.lean, Quotient.liftOn₂'.
[relation] existing_definition_reuse
[status] definition
[scope] Both closure and quotient compatibility are named proof inputs. No arbitrary multiplication is passed as data.
-/
def picardTensor
    (ht : ∀ M N : X.Modules, tensorInvertibleStatement X M N)
    (hw : tensorClassWellDefinedStatement X ht) (p q : PicardClass X) : PicardClass X :=
  Quotient.liftOn₂' p q
    (fun M N => picardClass X (tensorInvertibleSheaf X ht M N))
    (fun M N M' N' hM hN => hw M N M' N' hM hN)

/-- Evaluation on representatives is the class of the actual tensor sheaf.

[source] Stacks01CX
[locator] Definition 17.25.9.
[relation] quotient_operation_evaluation_statement
[source] Mathlib401d
[locator] Mathlib/Data/Quot.lean, Quotient.liftOn₂'_mk.
[relation] existing_theorem_specialization_target
[status] statement
[scope] This fixes the relation between the quotient operation and actual sheaf representatives.
-/
def picardTensorRepresentativeStatement
    (ht : ∀ M N : X.Modules, tensorInvertibleStatement X M N)
    (hw : tensorClassWellDefinedStatement X ht) (M N : InvertibleSheaf X) : Prop :=
  picardTensor X ht hw (picardClass X M) (picardClass X N) =
    picardClass X (tensorInvertibleSheaf X ht M N)

/-- The specified operation obeys the abelian-group laws at the class level.

[source] Stacks01CT
[locator] Lemma 17.25.5(1)-(2), tensor products and tensor inverses.
[relation] class_level_group_laws_statement
[source] Stacks01CX
[locator] Definition 17.25.9.
[relation] actual_class_operation_formulation
[status] statement
[scope] Associativity, commutativity, the structure-sheaf unit and existence of inverses are conclusions. No group instance or dual sheaf is postulated by this declaration.
-/
def picardTensorLawsStatement
    (ht : ∀ M N : X.Modules, tensorInvertibleStatement X M N)
    (hw : tensorClassWellDefinedStatement X ht) : Prop :=
  (∀ p q r : PicardClass X,
    picardTensor X ht hw (picardTensor X ht hw p q) r =
      picardTensor X ht hw p (picardTensor X ht hw q r)) ∧
  (∀ p q : PicardClass X, picardTensor X ht hw p q = picardTensor X ht hw q p) ∧
  (∀ p : PicardClass X, picardTensor X ht hw (unitPicardClass X) p = p) ∧
  (∀ p : PicardClass X, ∃ q : PicardClass X,
    picardTensor X ht hw p q = unitPicardClass X)

variable [IsIntegral X]

/-- The actual Cartier sheaf with the already proved local-equation trivializations.

[source] CLS2011
[locator] Theorem 6.0.18, p.253.
[relation] integral_scheme_generalization
[source] ToricBaseline20261125
[locator] Toric/CartierSheafStatements.lean, cartierLocalSheafIso; Toric/CartierDivisorStatements.lean, localEquationAt.
[relation] existing_theorem_reuse
[status] definition
[scope] The rank-one witness is constructed from actual local Cartier equations, not supplied as an unproved parameter.
-/
def cartierInvertibleSheaf (D : CartierDivisor X) : InvertibleSheaf X :=
  ⟨cartierSheaf X D, fun x => by
    let e := localEquationAt X D x
    exact ⟨e.neighborhood, e.mem,
      ⟨cartierLocalSheafIso X D e.neighborhood e.equation e.represents⟩⟩⟩

/-- The fixed map sending an actual Cartier divisor to the class of O(D).

[source] CLS2011
[locator] Proposition 6.0.22 and the Picard-group discussion, pp.256-257.
[relation] specified_Cartier_to_sheaf_class_map
[source] Stacks01CX
[locator] Definition 17.25.9.
[relation] actual_target_quotient
[status] definition
[scope] This is a map from actual Cartier divisors; descent to Cartier classes is a separate obligation.
-/
def cartierToPicard (D : CartierDivisor X) : PicardClass X :=
  picardClass X (cartierInvertibleSheaf X D)

/-- Principal Cartier divisors map to the structure-sheaf class.

[source] CLS2011
[locator] Proposition 6.0.22, p.256.
[relation] principal_class_vanishing_statement
[source] ToricBaseline20261125
[locator] Toric/CartierSheafStatements.lean, principalCartierSheafIso.
[relation] existing_isomorphism_reuse_target
[status] statement
[scope] The principal divisor and its trivializing isomorphism are actual baseline constructions.
-/
def principalCartierPicardStatement (f : X.functionFieldˣ) : Prop :=
  cartierToPicard X (principalCartier X f) = unitPicardClass X

/-- Two Cartier sheaves are isomorphic exactly when their Cartier divisors differ principally.

[source] CLS2011
[locator] Proposition 6.0.22, p.256.
[relation] integral_scheme_isomorphism_criterion_statement
[source] Stacks02OZ
[locator] Lemma 31.26.4(1), regular meromorphic sections on integral schemes.
[relation] integral_scheme_generality_support
[status] statement
[scope] The rational witness is a genuine unit of the function field. No Noetherian or normality hypothesis is silently used.
-/
def cartierSheafIsoCriterionStatement (D E : CartierDivisor X) : Prop :=
  Nonempty (cartierSheaf X D ≅ cartierSheaf X E) ↔
    ∃ f : X.functionFieldˣ, D - E = principalCartier X f

/-- Every actual invertible sheaf on an integral scheme has a Cartier representation.

[source] CLS2011
[locator] Theorem 6.0.20(a), pp.254-255.
[relation] integral_scheme_generalization_statement
[source] Stacks02OZ
[locator] Lemma 31.26.4(1).
[relation] regular_meromorphic_section_existence_input
[status] statement
[scope] The source book treats normal varieties. The all-integral-schemes formulation uses the cited Stacks meromorphic-section theorem and actual local equations.
-/
def cartierSheafRepresentationStatement (M : InvertibleSheaf X) : Prop :=
  ∃ D : CartierDivisor X, Nonempty (cartierSheaf X D ≅ M.val)

/-- The fixed Cartier map is constant on the actual Cartier quotient relation.

[source] CLS2011
[locator] Proposition 6.0.22 and Picard-group discussion, pp.256-257.
[relation] quotient_descent_well_definedness_statement
[source] ToricBaseline20261125
[locator] Toric/CartierDivisorStatements.lean, CartierClassGroup and cartierClassMap.
[relation] existing_definition_reuse
[status] statement
[scope] This is the explicit named input for constructing the quotient map, not a conclusion hidden in its definition.
-/
def cartierToPicardDescentStatement : Prop :=
  ∀ D E : CartierDivisor X,
    cartierClassMap X D = cartierClassMap X E → cartierToPicard X D = cartierToPicard X E

/-- The actual Cartier-class to sheaf-class map, conditional on the named descent target.

[source] CLS2011
[locator] Proposition 6.0.22, pp.256-257.
[relation] conditional_quotient_map_construction
[source] Mathlib401d
[locator] Mathlib/Data/Quot.lean, Quotient.liftOn'; Quotient.sound.
[relation] existing_definition_reuse
[status] definition
[scope] The representative function is exactly D ↦ [O(D)]; no arbitrary class map is supplied.
-/
def cartierClassToPicard (hd : cartierToPicardDescentStatement X)
    (c : CartierClassGroup X) : PicardClass X :=
  Quotient.liftOn' c (cartierToPicard X)
    (fun D E hDE => hd D E (Quotient.sound hDE))

/-- The descended map has the prescribed value on each actual Cartier divisor class.

[source] CLS2011
[locator] Proposition 6.0.22, p.256.
[relation] specified_map_evaluation_statement
[source] Mathlib401d
[locator] Mathlib/Data/Quot.lean, Quotient.liftOn'_mk.
[relation] existing_theorem_specialization_target
[status] statement
[scope] Checks the already fixed quotient map on representatives.
-/
def cartierClassToPicardEvaluationStatement (hd : cartierToPicardDescentStatement X)
    (D : CartierDivisor X) : Prop :=
  cartierClassToPicard X hd (cartierClassMap X D) = cartierToPicard X D

/-- The fixed descended map is injective.

[source] CLS2011
[locator] Proposition 6.0.22, p.256.
[relation] fixed_map_injectivity_statement
[status] statement
[scope] No injectivity certificate is included in hd, which only supplies well-definedness.
-/
def cartierClassToPicardInjectiveStatement (hd : cartierToPicardDescentStatement X) : Prop :=
  Function.Injective (cartierClassToPicard X hd)

/-- The fixed descended map is surjective onto actual invertible-sheaf classes.

[source] CLS2011
[locator] Theorem 6.0.20(a), pp.254-255.
[relation] integral_scheme_fixed_map_surjectivity_statement
[source] Stacks02OZ
[locator] Lemma 31.26.4(1).
[relation] integral_scheme_generality_support
[status] statement
[scope] Surjectivity concerns the independently defined sheaf quotient and is not part of the descent input.
-/
def cartierClassToPicardSurjectiveStatement (hd : cartierToPicardDescentStatement X) : Prop :=
  Function.Surjective (cartierClassToPicard X hd)

/-- The fixed Cartier-to-Picard class map is bijective.

[source] CLS2011
[locator] Theorem 6.0.20(a), pp.254-255; Proposition 6.0.22, p.256.
[relation] fixed_map_bijectivity_statement
[source] Stacks02OZ
[locator] Lemma 31.26.4(1).
[relation] integral_scheme_generality_support
[status] statement
[scope] Named obligation for the conditional type equivalence below.
-/
def cartierClassToPicardBijectiveStatement (hd : cartierToPicardDescentStatement X) : Prop :=
  Function.Bijective (cartierClassToPicard X hd)

/-- The Cartier-to-Picard comparison including existence of its descent proof.

[source] CLS2011
[locator] Theorem 6.0.20(a), pp.254-255; Proposition 6.0.22, p.256.
[relation] unconditional_integral_scheme_comparison_target
[source] Stacks02OZ
[locator] Lemma 31.26.4(1).
[relation] integral_scheme_generality_support
[status] statement
[scope] This target does not assume well-definedness of the class map; it asserts it together with bijectivity.
-/
def cartierPicardComparisonStatement : Prop :=
  ∃ hd : cartierToPicardDescentStatement X, cartierClassToPicardBijectiveStatement X hd

/-- The actual type equivalence conditional on the two named theorem inputs.

[source] CLS2011
[locator] Theorem 6.0.20(a), pp.254-255; Proposition 6.0.22, p.256.
[relation] conditional_equivalence_construction
[source] Mathlib401d
[locator] Mathlib/Logic/Equiv/Defs.lean, Equiv.ofBijective.
[relation] existing_definition_reuse
[status] definition
[scope] Its forward map is exactly cartierClassToPicard. This is not an unproved AddEquiv or a renamed Cartier quotient.
-/
def cartierPicardEquiv (hd : cartierToPicardDescentStatement X)
    (hb : cartierClassToPicardBijectiveStatement X hd) : CartierClassGroup X ≃ PicardClass X :=
  Equiv.ofBijective (cartierClassToPicard X hd) hb

/-- Cartier addition corresponds to the specified tensor operation on actual sheaf classes.

[source] CLS2011
[locator] Equation (6.0.3) and Picard-group discussion, pp.255-257.
[relation] fixed_map_multiplicativity_statement
[source] Stacks01CX
[locator] Definition 17.25.9.
[relation] actual_tensor_class_operation
[status] statement
[scope] The multiplication and class map have already been specified. Their compatibility is not part of their construction inputs.
-/
def cartierPicardTensorCompatibilityStatement
    (ht : ∀ M N : X.Modules, tensorInvertibleStatement X M N)
    (hw : tensorClassWellDefinedStatement X ht) (hd : cartierToPicardDescentStatement X) : Prop :=
  ∀ c d : CartierClassGroup X,
    cartierClassToPicard X hd (c + d) =
      picardTensor X ht hw (cartierClassToPicard X hd c) (cartierClassToPicard X hd d)

/-- The zero Cartier class maps to the actual structure-sheaf class.

[source] CLS2011
[locator] Proposition 6.0.22, p.256.
[relation] fixed_map_identity_statement
[source] ToricBaseline20261125
[locator] Toric/CartierSheafStatements.lean, zeroCartierSheafIso.
[relation] existing_isomorphism_reuse_target
[status] statement
[scope] The fixed unit class was constructed independently of Cartier classes.
-/
def cartierPicardZeroStatement (hd : cartierToPicardDescentStatement X) : Prop :=
  cartierClassToPicard X hd 0 = unitPicardClass X

/-- Cartier negation yields a tensor inverse in the actual Picard class quotient.

[source] CLS2011
[locator] Equation (6.0.3) and Picard-group discussion, pp.255-257.
[relation] fixed_map_inverse_compatibility_statement
[source] Stacks01CT
[locator] Lemma 17.25.5(2), tensor inverses.
[relation] inverse_class_interpretation
[status] statement
[scope] Uses the actual negative Cartier class and tensor operation, without an unconstructed dual sheaf or assumed Picard negation function.
-/
def cartierPicardNegationStatement
    (ht : ∀ M N : X.Modules, tensorInvertibleStatement X M N)
    (hw : tensorClassWellDefinedStatement X ht) (hd : cartierToPicardDescentStatement X) : Prop :=
  ∀ c : CartierClassGroup X,
    picardTensor X ht hw (cartierClassToPicard X hd c) (cartierClassToPicard X hd (-c)) =
      unitPicardClass X

end Toric.CartierPicardStatements
