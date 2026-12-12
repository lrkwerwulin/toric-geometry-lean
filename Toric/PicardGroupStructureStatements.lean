module
public import Toric.CartierPicardStatements
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The actual Picard group and the Cartier comparison

This module packages the existing named tensor-law obligations into an actual
AddCommGroup structure on the independently constructed invertible-sheaf
quotient. Its addition remains the descended actual sheaf tensor product.
Its inverse is selected from the already stated inverse-existence obligation.

The Cartier comparison is then a genuine additive equivalence with the fixed
forward map [D] ↦ [O(D)]. All mathematical inputs are explicit proof parameters;
this module only assembles structure fields and installs no global instance.

The group and additive-equivalence interfaces were read from the native pinned
mathlib checkout at commit 401d9e68527fed51af2f621b4464319fb87137be,
using Lean 4.36.0-rc2. This records API inspection, not compiler acceptance.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry

namespace Toric.PicardGroupStructureStatements
open CartierDivisorStatements CartierTensorStatements CartierPicardStatements

universe u
variable (X : Scheme.{u})

/-- A tensor inverse selected from the existing class-level existence target.

[source] Stacks01CT
[locator] Lemma 17.25.5(2), existence of tensor inverses of invertible modules.
[relation] conditional_inverse_class_construction
[source] ToricContinuation20261128
[locator] Toric/CartierPicardStatements.lean, picardTensorLawsStatement, fourth conjunct.
[relation] named_existence_obligation_reuse
[status] definition
[scope] Classical choice selects an inverse class only after its existence proof is supplied; no dual sheaf or new existence axiom is postulated.
-/
def picardInverse
    (ht : ∀ M N : X.Modules, tensorInvertibleStatement X M N)
    (hw : tensorClassWellDefinedStatement X ht)
    (hl : picardTensorLawsStatement X ht hw) (p : PicardClass X) : PicardClass X :=
  Classical.choose (hl.2.2.2 p)

/-- The actual Picard abelian group, conditional on the named tensor obligations.

[source] Stacks01CX
[locator] Definition 17.25.9, the abelian group of invertible-sheaf isomorphism classes.
[relation] conditional_group_structure_implementation
[source] ToricContinuation20261128
[locator] Toric/CartierPicardStatements.lean, PicardClass, picardTensor, unitPicardClass and picardTensorLawsStatement.
[relation] existing_quotient_operation_and_named_laws_reuse
[source] Mathlib401d
[locator] Mathlib/Algebra/Group/Defs.lean, AddCommGroup; Mathlib/Algebra/Group/Monoid.lean, AddMonoid; Mathlib/Algebra/Group/DivInvMonoid.lean, SubNegMonoid and zsmulRec; commit 401d9e68527fed51af2f621b4464319fb87137be.
[relation] pinned_structure_constructor_reuse
[status] definition
[scope] Applies to any scheme. The four supplied class laws give associativity, commutativity, a left unit and right inverses; symmetry of addition supplies the other unit and inverse sides. Natural and integer scalar multiplication use the standard recursive constructors. No mathematical tensor law is proved here and no global instance is installed.
-/
@[instance_reducible] def picardAddCommGroup
    (ht : ∀ M N : X.Modules, tensorInvertibleStatement X M N)
    (hw : tensorClassWellDefinedStatement X ht)
    (hl : picardTensorLawsStatement X ht hw) : AddCommGroup (PicardClass X) := by
  letI : Zero (PicardClass X) := ⟨unitPicardClass X⟩
  letI : Add (PicardClass X) := ⟨picardTensor X ht hw⟩
  letI : Neg (PicardClass X) := ⟨picardInverse X ht hw hl⟩
  have hleft : ∀ p : PicardClass X, -p + p = 0 := fun p =>
    (hl.2.1 (picardInverse X ht hw hl p) p).trans
      (Classical.choose_spec (hl.2.2.2 p))
  exact { AddGroup.ofLeftAxioms hl.1 hl.2.2.1 hleft with add_comm := hl.2.1 }

variable [IsIntegral X]

/-- The fixed Cartier-to-Picard map as a genuine additive group equivalence.

[source] CLS2011
[locator] Theorem 6.0.20(a), pp.254-255; Proposition 6.0.22 and Picard-group discussion, pp.256-257; equation (6.0.3).
[relation] conditional_Cartier_Picard_group_comparison_construction
[source] Stacks02OZ
[locator] Lemma 31.26.4(1), the integral-scheme generality supporting the existing Cartier-representation target.
[relation] existing_named_target_generality_support
[source] ToricContinuation20261128
[locator] Toric/CartierPicardStatements.lean, cartierPicardEquiv, cartierToPicardDescentStatement, cartierClassToPicardBijectiveStatement and cartierPicardTensorCompatibilityStatement.
[relation] fixed_map_and_named_comparison_obligations_reuse
[source] Mathlib401d
[locator] Mathlib/Algebra/Group/Equiv/Defs.lean, AddEquiv; commit 401d9e68527fed51af2f621b4464319fb87137be.
[relation] pinned_bundled_additive_equivalence_constructor_reuse
[status] definition
[scope] Requires an integral scheme and explicit proofs of the already named closure, descent, group-law, bijectivity and addition-compatibility targets. The target uses exactly picardAddCommGroup as a local instance. The forward map remains cartierClassToPicard; no arbitrary equivalence or additional mathematical premise is introduced.
-/
def cartierPicardAddEquiv
    (ht : ∀ M N : X.Modules, tensorInvertibleStatement X M N)
    (hw : tensorClassWellDefinedStatement X ht)
    (hl : picardTensorLawsStatement X ht hw)
    (hd : cartierToPicardDescentStatement X)
    (hb : cartierClassToPicardBijectiveStatement X hd)
    (hc : cartierPicardTensorCompatibilityStatement X ht hw hd) :
    letI := picardAddCommGroup X ht hw hl
    CartierClassGroup X ≃+ PicardClass X := by
  letI := picardAddCommGroup X ht hw hl
  exact { cartierPicardEquiv X hd hb with
    map_add' := fun c d => hc c d }

end Toric.PicardGroupStructureStatements
