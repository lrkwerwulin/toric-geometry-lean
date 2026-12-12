module

public import Toric.FullBook.ConeQuotientPairing
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Algebra.Module.NatInt

/-! # Lemma3.2.4(b): the SPECIFIED tensor evaluation and natural group isomorphism

C-star is written additively ONLY to form its Z tensor product. The
character group is the ACTUAL original OrbitCharacterTorus, not an
unconstrained replacement. Every pure tensor is evaluated by the ORIGINAL
pairing and its integer power; the inverse iso uses THIS fixed map.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric
open Toric.FanoMirrorStatements
open scoped TensorProduct

namespace Toric.FullBook.QuotientTensorTorus

open ConeQuotientPairing

variable {n r : ℕ} (C : Cone n)

/-- [source] CLS2011 [locator] EXACT T_N(sigma)=N(sigma) tensor_Z C-star inLemma3.2.4(b).
[relation] ACTUAL Z tensor of the LITERAL original quotient and complex units.
[status] construction [scope] additive type tag encodes the multiplicative abelian group C-star; not a complex vector-space tensor. -/
abbrev TensorTorus := QuotientLattice C ⊗[ℤ] Additive ℂˣ

/-- [source] CLS2011 [locator] EXACT Hom_Z(sigma-perp intersect M,C-star) inLemma3.2.4(b).
[relation] ACTUAL original native multiplicative character group, written additively for its Z-module structure.
[status] construction reuse [scope] same OrbitCharacterTorus used by actual orbit point constructions; no abstract cardinality-equivalent group. -/
abbrev Characters := Additive (OrbitConeStatements.OrbitCharacterTorus ℂ C)

/-- [source] Mathlib401d [locator] additive structure of actual multiplicative character group used inLemma3.2.4(b).
[relation] coherent native additive monoid inherited from the SAME actual character commutative group.
[status] proved instance [scope] aligns the native Z-module and group structures; no new character elements or operations. -/
instance charactersAddCommMonoid : AddCommMonoid (Characters C) :=
  (inferInstance : AddCommGroup (Characters C)).toAddCommMonoid

/-- [source] Mathlib401d; CLS2011 [locator] integer-power structure of the abelian character group inLemma3.2.4(b).
[relation] native Z-module structure of the ACTUAL multiplicative character group written additively.
[status] proved instance [scope] canonical integer powers, not extra complex-linear structure. -/
instance charactersModule : Module ℤ (Characters C) := AddCommGroup.toIntModule _

/-- [source] CLS2011 [locator] pairing-induced evaluation underlying natural iso inLemma3.2.4(b).
[relation] original q and complex unit z give ACTUAL character m maps to z raised to ORIGINAL quotient-pairing value.
[status] construction [scope] every original character prescribed, not selected coordinate characters only. -/
def pureCharacter (q : QuotientLattice C) (z : Additive ℂˣ) :
    OrbitConeStatements.OrbitCharacterTorus ℂ C where
  toFun m := z.toMul ^ value C m.toAdd q
  map_one' := by simp [value]
  map_mul' m m' := by simp [value,zpow_add]

/-- [source] CLS2011 [locator] the ACTUAL Z-bilinear pairing-induced map inLemma3.2.4(b).
[relation] BOTH original quotient addition/scalars and complex-unit multiplication/powers give actual native bilinearity.
[status] construction [scope] all bilinear laws PROVED, with C-star retained through additive type tags. -/
def evaluationBilinear : QuotientLattice C →ₗ[ℤ] Additive ℂˣ →ₗ[ℤ] Characters C where
  toFun q :=
    { toFun := fun z => Additive.ofMul (pureCharacter C q z)
      map_add' z w := by
        change pureCharacter C q (z+w) = pureCharacter C q z * pureCharacter C q w
        apply MonoidHom.ext
        intro m
        simp [pureCharacter,mul_zpow]
      map_smul' a z := by
        change pureCharacter C q (a • z) = pureCharacter C q z ^ a
        apply MonoidHom.ext
        intro m
        simp [pureCharacter,← zpow_mul,mul_comm] }
  map_add' q q' := by
    apply LinearMap.ext
    intro z
    change pureCharacter C (q+q') z = pureCharacter C q z * pureCharacter C q' z
    apply MonoidHom.ext
    intro m
    simp [pureCharacter,value,zpow_add]
  map_smul' a q := by
    apply LinearMap.ext
    intro z
    change pureCharacter C (a • q) z = pureCharacter C q z ^ a
    apply MonoidHom.ext
    intro m
    simp [pureCharacter,value,map_zsmul,← zpow_mul,mul_comm]

/-- [source] CLS2011 [locator] canonical map T_N(sigma) toHom_Z(sigma-perp intersect M,C-star) inLemma3.2.4(b).
[relation] ACTUAL tensor universal-property lift of the SPECIFIED ORIGINAL pairing-induced bilinear map.
[status] construction [scope] defined before any desired bijectivity or isomorphism proof. -/
def evaluation : TensorTorus C →ₗ[ℤ] Characters C := TensorProduct.lift (evaluationBilinear C)

/-- [source] CLS2011 [locator] natural pairing-induced map inLemma3.2.4(b).
[relation] EVERY actual pure tensor has EXACT prescribed original character.
[status] proved [scope] tensor universal property, not an assumed pure-tensor comparison. -/
@[simp] theorem evaluation_tmul (q : QuotientLattice C) (z : Additive ℂˣ) :
    evaluation C (q ⊗ₜ[ℤ] z) = Additive.ofMul (pureCharacter C q z) := by
  simp [evaluation,evaluationBilinear]

/-- [source] CLS2011 [locator] ORIGINAL pairing exponent determining natural iso inLemma3.2.4(b).
[relation] EVERY original character m evaluates EVERY pure tensor q tensor z as EXACT z^pairing(m,q).
[status] proved [scope] actual complex units and all literal quotient classes. -/
@[simp] theorem evaluation_tmul_apply (q : QuotientLattice C) (z : ℂˣ) (m : CharacterLattice C) :
    (evaluation C (q ⊗ₜ[ℤ] Additive.ofMul z)).toMul (Multiplicative.ofAdd m) =
      z ^ value C m q := by simp [pureCharacter]

/-- [source] CLS2011 [locator] natural Hom-to-tensor isomorphism inLemma3.2.4(b).
[relation] inverse of THIS specified actual evaluation map, using only its bijectivity PROOF.
[status] construction conditional on proof [scope] bijectivity is an existential OUTPUT of source statement, never a supplied main theorem hypothesis; no arbitrary abstract group equivalence. -/
def characterTorusEquiv (h : Function.Bijective (evaluation C)) : Characters C ≃+ TensorTorus C :=
  (LinearEquiv.ofBijective (evaluation C) h).toAddEquiv.symm

/-- [source] CLS2011 [locator] specified natural iso inLemma3.2.4(b).
[relation] inverse iso is EXACT constructed original tensor evaluation on EVERY tensor.
[status] proved [scope] conditional constructor formula; main bijectivity remains a separate target. -/
@[simp] theorem characterTorusEquiv_symm_apply (h : Function.Bijective (evaluation C))
    (x : TensorTorus C) : (characterTorusEquiv C h).symm x = evaluation C x := rfl

/-- [source] CLS2011 [locator] BOTH inverse identities of natural iso inLemma3.2.4(b).
[relation] constructed inverse evaluation actually recovers EVERY original character.
[status] proved [scope] conditional on bijectivity proof, not an extra assumed inverse equation. -/
@[simp] theorem evaluation_equiv (h : Function.Bijective (evaluation C)) (χ : Characters C) :
    evaluation C (characterTorusEquiv C h χ) = χ :=
  (LinearEquiv.ofBijective (evaluation C) h).apply_symm_apply χ

variable (D : Cone r)

/-- [source] CLS2011 [locator] naturality of pairing-induced iso inLemma3.2.4(b).
[relation] actual tensor functor map induced by a prescribed original quotient homomorphism and IDENTITY on complex units.
[status] construction [scope] no arbitrary tensor-group map. -/
def tensorMap (f : QuotientLattice C →+ QuotientLattice D) : TensorTorus C →ₗ[ℤ] TensorTorus D :=
  TensorProduct.map f.toIntLinearMap (LinearMap.id : Additive ℂˣ →ₗ[ℤ] Additive ℂˣ)

/-- [source] CLS2011 [locator] actual character restriction in naturality ofLemma3.2.4(b).
[relation] precompose actual original multiplicative characters with the prescribed dual character-lattice homomorphism.
[status] construction [scope] canonical original precomposition, not an assumed commuting square. -/
def characterPullbackAdd (g : CharacterLattice D →+ CharacterLattice C) : Characters C →+ Characters D where
  toFun χ := Additive.ofMul (χ.toMul.comp g.toMultiplicative)
  map_zero' := by
    change (1 : OrbitConeStatements.OrbitCharacterTorus ℂ C).comp g.toMultiplicative = 1
    apply MonoidHom.ext
    intro m
    rfl
  map_add' χ ψ := by
    change (χ.toMul * ψ.toMul).comp g.toMultiplicative =
      χ.toMul.comp g.toMultiplicative * ψ.toMul.comp g.toMultiplicative
    apply MonoidHom.ext
    intro m
    rfl

/-- [source] CLS2011 [locator] Z-linearity of original character pullback inLemma3.2.4(b).
[relation] SAME actual character precomposition as its native Z-linear map.
[status] construction [scope] no extra linear structure on C-star beyond its abelian group. -/
def characterPullback (g : CharacterLattice D →+ CharacterLattice C) : Characters C →ₗ[ℤ] Characters D :=
  (characterPullbackAdd C D g).toIntLinearMap

/-- [source] CLS2011 [locator] NATURAL pairing-induced map inLemma3.2.4(b).
[relation] for EVERY pair of original pairing-compatible lattice homomorphisms the ACTUAL tensor/character evaluation square commutes on EVERY tensor.
[status] proved [scope] only original INTEGER pairing compatibility is a premise, not the desired tensor square or isomorphism. No rationality or bijectivity needed for this universal-property fact. -/
theorem evaluation_natural (f : QuotientLattice C →+ QuotientLattice D)
    (g : CharacterLattice D →+ CharacterLattice C)
    (h : ∀ m q, value D m (f q) = value C (g m) q) (x : TensorTorus C) :
    evaluation D (tensorMap C D f x) = characterPullback C D g (evaluation C x) := by
  induction x using TensorProduct.inductionOn with
  | tmul q z =>
    simp only [tensorMap,TensorProduct.map_tmul]
    change evaluation D ((f q) ⊗ₜ[ℤ] z) =
      Additive.ofMul ((evaluation C (q ⊗ₜ[ℤ] z)).toMul.comp g.toMultiplicative)
    rw [evaluation_tmul,evaluation_tmul]
    change pureCharacter D (f q) z = (pureCharacter C q z).comp g.toMultiplicative
    apply MonoidHom.ext
    intro m
    change z.toMul ^ value D m.toAdd (f q) = z.toMul ^ value C (g m.toAdd) q
    rw [h]
  | add x y hx hy => simp only [map_add,hx,hy]

/-- [source] CLS2011 [locator] NATURAL isomorphism inLemma3.2.4(b).
[relation] the SPECIFIED inverse isomorphisms commute with EVERY pairing-compatible quotient and dual-character map.
[status] proved [scope] conditional only on the TWO evaluation bijectivity proofs; no arbitrary iso or naturality proof is a premise. -/
theorem equivalence_natural (hC : Function.Bijective (evaluation C))
    (hD : Function.Bijective (evaluation D)) (f : QuotientLattice C →+ QuotientLattice D)
    (g : CharacterLattice D →+ CharacterLattice C)
    (h : ∀ m q, value D m (f q) = value C (g m) q) (χ : Characters C) :
    tensorMap C D f (characterTorusEquiv C hC χ) =
      characterTorusEquiv D hD (characterPullback C D g χ) := by
  apply hD.1
  rw [evaluation_natural C D f g h,evaluation_equiv,evaluation_equiv]

/-- [source] CLS2011 [locator] FULLLemma3.2.4(a),(b), including specified pairing-induced natural iso.
[relation] strongly convex rational original cone has BOTH actual perfect-pairing maps, literal/span quotient comparison and ACTUAL bijective specified tensor evaluation; its inverse ACTUAL group equivalence has EVERY prescribed original pure-tensor evaluation.
[status] statement; unproved [scope] all desired bijectivity/isomorphism proof witnesses are existential CONCLUSIONS. Pairing/bilinearity/evaluation/naturality maps and conditional actual inverse formulas are constructed/proved separately; no free perfect-pairing or iso certificate is an input. -/
def originalInputStatement : Prop := StronglyConvex C → RationalPolyhedral C →
  ConeSpanQuotient.generatedLattice C = ConeSpanQuotient.spanLattice C ∧
  Function.Bijective (spanComparison C) ∧ IsPerfect C ∧
  ∃ h : Function.Bijective (evaluation C),
    ∀ (q : QuotientLattice C) (z : ℂˣ) (m : CharacterLattice C),
      ((characterTorusEquiv C h).symm (q ⊗ₜ[ℤ] Additive.ofMul z)).toMul
        (Multiplicative.ofAdd m) = z ^ value C m q

end Toric.FullBook.QuotientTensorTorus
