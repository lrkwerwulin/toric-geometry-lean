module

public import Toric.FullBook.QuotientTensorTorus
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Group.TransferInstance

/-! # Lemma3.2.5: ACTUAL orbit, character torus, tensor torus and affine scheme

The orbit is defined by the ORIGINAL ambient torus action, not by a
nonvanishing predicate. The affine scheme comparison comes from the ACTUAL
original self-face semigroup and its prescribed group-algebra equivalence.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.ConeMorphismStatements
open scoped TensorProduct

namespace Toric.FullBook.ConeOrbitTensorIdentification

open ConeQuotientPairing QuotientTensorTorus

variable {n : ℕ} (C : Cone n)

/-- [source] CLS2011 [locator] ORIGINAL O(sigma) inLemma3.2.5.
[relation] ACTUAL original torus-action orbit of the native zero/one distinguished affine point.
[status] construction reuse [scope] not defined by the desired nonzero iff annihilator criterion. -/
def orbit : Set (SemigroupPoint ℂ (dualSemigroup C)) :=
  OrbitConeStatements.orbitPointSet ℂ (C := C) (F := C) le_rfl

/-- [source] CLS2011 [locator] original orbit points inLemma3.2.5.
[relation] actual subtype of points belonging to the ORIGINAL action orbit.
[status] construction [scope] no arbitrary point-set model. -/
abbrev OrbitPoints := {p : SemigroupPoint ℂ (dualSemigroup C) // p ∈ orbit C}

/-- [source] CLS2011 [locator] EXACT nonzero criterion inLemma3.2.5.
[relation] EVERY original dual-semigroup monomial evaluates nonzero iff its original exponent annihilates the real cone.
[status] definition [scope] actual original monoid point and entire original integral annihilator lattice. -/
def NonzeroCriterion (p : SemigroupPoint ℂ (dualSemigroup C)) : Prop :=
  ∀ u : dualSemigroup C,
    p (Multiplicative.ofAdd u) ≠ 0 ↔ (u : Lattice n) ∈ CharacterLattice C

/-- [source] CLS2011 [locator] original extension-by-ZERO character parametrization inLemma3.2.5.
[relation] SAME native orbitPointOfCharacter from actual original annihilator character.
[status] construction [scope] original values vanish outside the original annihilator; orbit membership/image are separate targets. -/
def parameter (χ : Characters C) : SemigroupPoint ℂ (dualSemigroup C) :=
  OrbitConeStatements.orbitPointOfCharacter ℂ (C := C) (F := C) le_rfl χ.toMul

/-- [source] CLS2011 [locator] O(sigma) identified withT_N(sigma) inLemma3.2.5.
[relation] ACTUAL original literal quotient tensor is evaluated by specified original pairing, then extended byZERO by the SAME original orbit parametrization.
[status] construction [scope] no arbitrary tensor-to-point equivalence selected. -/
def tensorParameter (x : TensorTorus C) : SemigroupPoint ℂ (dualSemigroup C) :=
  parameter C (evaluation C x)

/-- [source] CLS2011 [locator] original quotient torus map inLemma3.2.5 proof following(3.2.6).
[relation] ACTUAL original ambient torus point restricts by EVERY original annihilator monomial character.
[status] construction [scope] fixed original integer-character restriction,not an arbitrary abstract homomorphism of complex torus points. -/
def ambientRestriction : Torus ℂ n →* OrbitConeStatements.OrbitCharacterTorus ℂ C where
  toFun t :=
    { toFun := fun m => Toric.character m.toAdd.val t
      map_one' := by simp
      map_mul' m m' := by
        change Toric.character (m.toAdd.val + m'.toAdd.val) t = _
        exact Toric.character_add m.toAdd.val m'.toAdd.val t }
  map_one' := by
    apply MonoidHom.ext
    intro m
    exact (Toric.character m.toAdd.val).map_one
  map_mul' t s := by
    apply MonoidHom.ext
    intro m
    exact (Toric.character m.toAdd.val).map_mul t s

/-- [source] CLS2011 [locator] original quotient map tensored withC-star inLemma3.2.5 proof.
[relation] EVERY original one-parameter point gives EXACT original quotient-pairing power on EVERY original annihilator character.
[status] proved [scope] fixes original quotient projection/sign and agrees with specified tensor evaluation,without a chosen coordinate-torus iso. -/
@[simp] theorem ambientRestriction_oneParameter (u : Lattice n) (z : ℂˣ) (m : CharacterLattice C) :
    ambientRestriction C (Toric.oneParameter u z) (Multiplicative.ofAdd m) =
      z ^ value C m (projection C u) := by
  exact Toric.character_oneParameter m.val u z

/-- [source] CLS2011 [locator] compatibility with ORIGINAL T_N action inLemma3.2.5 proof.
[relation] original torus action on ACTUAL zero-extension points equals multiplication by ACTUAL original ambient restriction character before the SAME parameter.
[status] statement; unproved [scope] original monomial action and map fixed,not an arbitrary equivariance predicate or freely chosen surjection. -/
def actionCompatibilityStatement : Prop :=
  ∀ (t : Torus ℂ n) (χ : Characters C),
    Toric.torusAction (dualSemigroup C) t (parameter C χ) =
      parameter C (Additive.ofMul (ambientRestriction C t * χ.toMul))

/-- [source] CLS2011 [locator] original sigma-dual intersect sigma-perp inLemma3.2.5.
[relation] ACTUAL self-face orbit semigroup is the ENTIRE original annihilator group, with EVERY exponent preserved.
[status] proved construction [scope] inverse nonnegativity follows from actual zero pairing on the whole cone; no rationality/strong-convexity certificate needed. -/
def semigroupEquiv : OrbitConeStatements.orbitClosureSemigroup C C ≃+ CharacterLattice C where
  toFun u := ⟨u.val,u.property.2⟩
  invFun m := ⟨m.val, by
    constructor
    · intro x hx
      change 0 ≤ realPairing x (realize m.val)
      simpa only [m.property x hx] using (le_rfl : (0 : ℝ) ≤ 0)
    · exact m.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- [source] CLS2011; Stacks group algebras [locator] actual affine torus coordinate ring forLemma3.2.5.
[relation] SPECIFIED original exponent-preserving COMPLEX ALGEBRA equivalence from self-face orbit algebra to original annihilator group algebra.
[status] proved construction [scope] fixes EVERY scalar and original exponent; no arbitrary abstract ring isomorphism. -/
def algebraEquiv : AddMonoidAlgebra ℂ (OrbitConeStatements.orbitClosureSemigroup C C) ≃ₐ[ℂ]
    AddMonoidAlgebra ℂ (CharacterLattice C) := AddMonoidAlgebra.domCongr ℂ ℂ (semigroupEquiv C)

/-- [source] CLS2011 [locator] original character coordinates of actual orbit torus inLemma3.2.5.
[relation] EVERY original monomial is sent to EXACT same original annihilator exponent.
[status] proved [scope] actual algebra map formula, not dimension-only or point-cardinality comparison. -/
@[simp] theorem algebraEquiv_chi (u : OrbitConeStatements.orbitClosureSemigroup C C) :
    algebraEquiv C (chi u) = chi (semigroupEquiv C u) := by simp [algebraEquiv,chi]

/-- [source] CLS2011 [locator] original affine orbit scheme ofLemma3.2.5 inU_sigma.
[relation] ACTUAL spectrum of the ORIGINAL self-face orbit semigroup algebra.
[status] construction reuse [scope] actual orbit/point identification is separately required below. -/
abbrev orbitScheme : Scheme := OrbitConeStatements.orbitClosureScheme ℂ C C

/-- [source] CLS2011 [locator] algebraic torus with ORIGINAL character lattice sigma-perp intersect M.
[relation] ACTUAL spectrum of COMPLEX group algebra of the ENTIRE original annihilator lattice.
[status] construction [scope] not an arbitrary scheme with isomorphic complex point set. -/
abbrev characterScheme : Scheme := Spec (CommRingCat.of (AddMonoidAlgebra ℂ (CharacterLattice C)))

/-- [source] CLS2011 [locator] actual affine torus comparison inLemma3.2.5.
[relation] ACTUAL Spec isomorphism induced by the prescribed original exponent/scalar algebra equivalence.
[status] proved construction [scope] affine scheme structures and complex coefficients retained. -/
def schemeEquiv : orbitScheme C ≅ characterScheme C :=
  (Scheme.Spec.mapIso (algebraEquiv C).toRingEquiv.toCommRingCatIso.op).symm

/-- [source] CLS2011 [locator] ORIGINAL orbit embedding intoU_sigma inLemma3.2.5.
[relation] actual original group-algebra torus mapped through constructed original affine self-face orbit scheme into ORIGINAL U_sigma.
[status] construction [scope] actual scheme map is fixed before closed-immersion/orbit-image targets. -/
def torusInclusion (hC : RationalPolyhedral C) : characterScheme C ⟶ coneScheme ℂ hC :=
  (schemeEquiv C).inv ≫ OrbitConeStatements.orbitClosureInclusion ℂ hC (F := C) le_rfl

/-- [source] CLS2011 [locator] actual character point of original group-algebra torus inLemma3.2.5.
[relation] canonical COMPLEX algebra evaluation by the SAME original annihilator character.
[status] construction [scope] all scalar/exponent evaluations fixed by the group-algebra universal property. -/
def characterEvaluation (χ : Characters C) : AddMonoidAlgebra ℂ (CharacterLattice C) →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (CharacterLattice C) ((Units.coeHom ℂ).comp χ.toMul)

/-- [source] CLS2011 [locator] actual complex point of the ORIGINAL affine character torus inLemma3.2.5.
[relation] ACTUAL Spec evaluation morphism fromSpecC,not an arbitrary set point.
[status] construction [scope] same actual algebra character used by parameter below. -/
def characterPoint (χ : Characters C) : Spec (CommRingCat.of ℂ) ⟶ characterScheme C :=
  Spec.map (CommRingCat.ofHom (characterEvaluation C χ).toRingHom)

/-- [source] CLS2011 [locator] ALL original zero-extension monomial values inLemma3.2.5.
[relation] actual original parameter has EXACT supplied character value on annihilator exponents andZERO on EVERY other original dual-semigroup exponent.
[status] statement; unproved [scope] actual specified map,not a freely chosen parametrization or only a nonzero support condition. -/
def parameterFormulaStatement : Prop :=
  letI := Classical.propDecidable
  ∀ (χ : Characters C) (u : dualSemigroup C),
    parameter C χ (Multiplicative.ofAdd u) =
      if h : (u : Lattice n) ∈ CharacterLattice C then
        (χ.toMul (Multiplicative.ofAdd ⟨u.val,h⟩) : ℂ) else 0

/-- [source] CLS2011 [locator] actual orbit/character scheme identification inLemma3.2.5.
[relation] EVERY actual Spec character point maps under constructed original torus inclusion to EXACT same original semigroup-point evaluation morphism.
[status] statement; unproved [scope] fixes full original affine scheme and complex-point compatibility,not merely an unrelated point bijection. -/
def pointComparisonStatement (hC : RationalPolyhedral C) : Prop :=
  ∀ χ : Characters C, characterPoint C χ ≫ torusInclusion C hC =
    Spec.map (CommRingCat.ofHom (pointEquiv (parameter C χ)).toRingHom)

/-- [source] CLS2011; Mathlib group algebras [locator] actual orbit-point equivalence inLemma3.2.5.
[relation] exact original image equality identifies range points with ORIGINAL orbit points, preserving EVERY underlying original point.
[status] proved construction conditional on equality [scope] canonical subtype transport only,not an arbitrary orbit point equivalence. -/
def rangeOrbitEquiv (hr : Set.range (parameter C) = orbit C) : Set.range (parameter C) ≃ OrbitPoints C where
  toFun p := ⟨p.val,hr ▸ p.property⟩
  invFun p := ⟨p.val,hr.symm ▸ p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- [source] CLS2011 [locator] actual O(sigma) tooriginal character group equivalence inLemma3.2.5.
[relation] inverse/forward point equivalence built from THIS specified actual parameter,its injection and EXACT original orbit image proofs.
[status] construction conditional on proofs [scope] both proof witnesses are existential OUTPUTS in source statement,not supplied desired parametrization inputs. -/
def characterOrbitEquiv (hi : Function.Injective (parameter C))
    (hr : Set.range (parameter C) = orbit C) : Characters C ≃ OrbitPoints C :=
  (Equiv.ofInjective (parameter C) hi).trans (rangeOrbitEquiv C hr)

/-- [source] CLS2011 [locator] original orbit/character group structure inLemma3.2.5 andExercise3.2.5(b),(c).
[relation] group on ACTUAL original action orbit transported by THIS fixed zero-extension character parametrization.
[status] construction conditional on proofs [scope] injection/exact image proofs are source OUTPUTS; actual pointwise/identity/inverse formulas are separately required below, not an arbitrary unexplained group structure. -/
@[instance_reducible] def orbitAddCommGroup (hi : Function.Injective (parameter C))
    (hr : Set.range (parameter C) = orbit C) : AddCommGroup (OrbitPoints C) :=
  (characterOrbitEquiv C hi hr).symm.addCommGroup

/-- [source] CLS2011 [locator] ACTUAL group iso O(sigma) with original characters inLemma3.2.5/Exercise3.2.5(c).
[relation] SAME prescribed original point equivalence is an ACTUAL additive-group equivalence for its specified transported group.
[status] proved construction conditional on proofs [scope] original multiplication is encoded additively; no independent abstract group equivalence selected. -/
def characterOrbitAddEquiv (hi : Function.Injective (parameter C))
    (hr : Set.range (parameter C) = orbit C) :
    letI := orbitAddCommGroup C hi hr
    Characters C ≃+ OrbitPoints C := by
  let e := characterOrbitEquiv C hi hr
  letI := orbitAddCommGroup C hi hr
  exact { e with
    map_add' := by
      intro a b
      change e (a+b) = e (e.symm (e a) + e.symm (e b))
      rw [e.symm_apply_apply,e.symm_apply_apply] }

/-- [source] CLS2011 [locator] restriction gamma-hat inLemma3.2.5 proof andExercise3.2.5(a).
[relation] EVERY actual point of the original nonzero-annihilator locus restricts to an ACTUAL original lattice group homomorphism into C-star, with EVERY original annihilator exponent fixed.
[status] statement; unproved [scope] exact restriction values, not arbitrary existence of an unrelated character or preimage. -/
def restrictionExistsStatement : Prop :=
  ∀ p : SemigroupPoint ℂ (dualSemigroup C), NonzeroCriterion C p →
    ∃ χ : Characters C, ∀ m : CharacterLattice C,
      (χ.toMul (Multiplicative.ofAdd m) : ℂ) =
        p (Multiplicative.ofAdd (⟨m.val,((semigroupEquiv C).symm m).property.1⟩ : dualSemigroup C))

/-- [source] CLS2011 [locator] ORIGINAL pointwise orbit group inLemma3.2.5/Exercise3.2.5(b),(c).
[relation] group multiplication is EXACT original monomial-value multiplication; identity is ORIGINAL zero/one distinguished point and inverse is EXACT original field-value inverse,including zero off annihilator.
[status] statement; unproved [scope] native actual orbit subtype with the SPECIFIED character-transport group; not group structure from an arbitrary set equivalence. -/
def groupLawStatement (hi : Function.Injective (parameter C))
    (hr : Set.range (parameter C) = orbit C) : Prop :=
  letI := orbitAddCommGroup C hi hr
  (∀ (p q : OrbitPoints C) (u : dualSemigroup C),
    (p+q).val (Multiplicative.ofAdd u) = p.val (Multiplicative.ofAdd u) * q.val (Multiplicative.ofAdd u)) ∧
  (∀ u : dualSemigroup C, (0 : OrbitPoints C).val (Multiplicative.ofAdd u) =
    OrbitConeStatements.orbitDistinguishedPoint ℂ (C := C) (F := C) le_rfl (Multiplicative.ofAdd u)) ∧
  ∀ (p : OrbitPoints C) (u : dualSemigroup C),
    (-p).val (Multiplicative.ofAdd u) = (p.val (Multiplicative.ofAdd u))⁻¹

/-- [source] CLS2011 [locator] original parameter specifying equivalence inLemma3.2.5.
[relation] underlying point of the ACTUAL constructed equivalence is EXACT original zero-extension parameter.
[status] proved [scope] conditional constructor beta formula,not an assumed original orbit equality. -/
@[simp] theorem characterOrbitEquiv_apply (hi : Function.Injective (parameter C))
    (hr : Set.range (parameter C) = orbit C) (χ : Characters C) :
    (characterOrbitEquiv C hi hr χ).val = parameter C χ := rfl

/-- [source] CLS2011 [locator] original tensor torus identification ofO(sigma) inLemma3.2.5.
[relation] ACTUAL equivalence uses ONLY specified tensor evaluation and specified original zero-extension parameter.
[status] construction conditional on proofs [scope] no arbitrary orbit/tensor bijection; all three existence proof witnesses are source CONCLUSIONS. -/
def tensorOrbitEquiv (he : Function.Bijective (evaluation C)) (hi : Function.Injective (parameter C))
    (hr : Set.range (parameter C) = orbit C) : TensorTorus C ≃ OrbitPoints C :=
  (characterTorusEquiv C he).symm.toEquiv.trans (characterOrbitEquiv C hi hr)

/-- [source] CLS2011 [locator] tensor/orbit maps inLemma3.2.5.
[relation] EVERY original tensor maps to EXACT specified evaluation followed by original orbit parameter.
[status] proved [scope] actual composite formula,not independent point-equivalence data. -/
@[simp] theorem tensorOrbitEquiv_apply (he : Function.Bijective (evaluation C))
    (hi : Function.Injective (parameter C)) (hr : Set.range (parameter C) = orbit C)
    (x : TensorTorus C) : (tensorOrbitEquiv C he hi hr x).val = tensorParameter C x := rfl

/-- [source] CLS2011 [locator] FULLLemma3.2.5 with natural3.2.4 tensor/character identification and original affine scheme comparison.
[relation] ACTUAL original action orbit equals EXACT nonzero-annihilator locus,actual zero-extension character parameter is injective with EXACT orbit image,ORIGINAL character lattice finite free,canonical tensor/character/orbit equivalences exist with their prescribed maps,and constructed affine group-algebra torus has original closed embedding/complex-point compatibility.
[status] statement; unproved [scope] source strongly-convex/rational hypotheses retained. ALL injection/image/evaluation-bijectivity/geometry proof witnesses are CONCLUSIONS. Algebra/Spec isos are already constructed preserving every original scalar/exponent; no set-only substitute for the affine torus structure. -/
def originalInputStatement : Prop := StronglyConvex C → RationalPolyhedral C →
  parameterFormulaStatement C ∧ restrictionExistsStatement C ∧
  Function.Surjective (ambientRestriction C) ∧ actionCompatibilityStatement C ∧
  (∀ p : SemigroupPoint ℂ (dualSemigroup C), p ∈ orbit C ↔ NonzeroCriterion C p) ∧
  Module.Finite ℤ (CharacterLattice C) ∧ Module.Free ℤ (CharacterLattice C) ∧
  Function.Bijective (characterEvaluation C) ∧
  (∀ hC : RationalPolyhedral C, IsClosedImmersion (torusInclusion C hC) ∧ pointComparisonStatement C hC) ∧
  ∃ (he : Function.Bijective (evaluation C)) (hi : Function.Injective (parameter C))
    (hr : Set.range (parameter C) = orbit C),
    groupLawStatement C hi hr ∧
    (∀ χ : Characters C, (characterOrbitEquiv C hi hr χ).val = parameter C χ) ∧
    ∀ x : TensorTorus C, (tensorOrbitEquiv C he hi hr x).val = tensorParameter C x

end Toric.FullBook.ConeOrbitTensorIdentification
