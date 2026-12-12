module
public import Toric.ProjectiveLineLGAlgebraStatements

/-!
# The verified quadratic presentation of the algebraic P1 potential

For every commutative ring k and every unit q, the previously specified maps
between k[t][x]/(x^2-t*x+q) and k[z,z^{-1}] are proved inverse. They give an
actual k[t]-algebra equivalence, with t acting on the Laurent side by z+q/z,
and an actual scheme isomorphism over the potential target. The Laurent
potential map is proved finite and flat. Its coordinate map with generators
1,z is proved bijective, and an actual linear equivalence is constructed.

All eight Prop targets in ProjectiveLineLGAlgebraStatements are discharged
by named theorems in this file; their statement definitions remain in the
original module. No hypothesis supplies any of those eight conclusions.
The two-element basis itself is displayed for nontrivial k. The coordinate
bijection also treats the zero-ring case, so no numerical rank assertion
is inferred from a non-invariant basis cardinality over the zero ring.

Scalar structures are explicit: both potentialAlgebra and its Algebra.toModule
are installed wherever needed. LaurentPolynomial also has an independent
Module k[t] instance with t acting by z; changing only the Algebra instance
would leave that default module action available. The final scalar-action
lemma checks the specified multiplication formula directly.

This is the whole algebraic Laurent source. The earlier annulus restriction
is not asserted finite as an analytic map, and no critical-locus, properness,
disc-count, Fano, or geometric mirror-equivalence assertion is added here.

Sources are the explicit algebraic consequences of Auroux2007 Proposition 4.3,
equation (4.2), p.15; the monic-quotient basis fact recalled in the proof of
Stacks Lemma 10.29.9 (00FD); and the pinned Mathlib universal quotient,
localization, basis-transport and affine-scheme APIs. The arbitrary-ring
extension and the quadratic presentation are labeled derived consequences.
-/

open CategoryTheory AlgebraicGeometry
open scoped Polynomial LaurentPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
@[expose] public noncomputable section
namespace Toric.ProjectiveLineLGPresentationStatements
open Toric.ProjectiveLineLGAlgebraStatements
universe u
variable (k : Type u) [CommRing k]

/-- The inverse Laurent coordinate maps to the explicitly constructed inverse quotient root.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived algebraic rank-one consequence; arbitrary commutative coefficient rings are an explicit generalization
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial.eval₂_T, eval₂_C and isLocalization.
[relation] existing actual Laurent evaluation and localization
[status] proved
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis.
-/
theorem laurentToQuadratic_inverseCoordinate (q : kˣ) :
    laurentToQuadratic k q (inverseCoordinate k) = quadraticRootInverse k q := by
  change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T (-1 : ℤ)) = _
  rw [LaurentPolynomial.eval₂_T]
  simp [quadraticRootUnit]

/-- The reverse Laurent map sends the potential to the quotient base coordinate t.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived algebraic rank-one consequence; arbitrary commutative coefficient rings are an explicit generalization
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial.eval₂_T, eval₂_C and isLocalization.
[relation] existing actual Laurent evaluation and localization
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot.ringHom_ext and liftAlgHom_root/of; Mathlib/Algebra/Polynomial/Monomial.lean, Polynomial.ringHom_ext.
[relation] universal-property verification of the prescribed quotient map
[status] proved
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis.
-/
theorem laurentToQuadratic_potential (q : kˣ) :
    laurentToQuadratic k q (potential k (q : k)) =
      algebraMap (Polynomial k) (QuadraticAlgebra k (q : k)) Polynomial.X := by
  rw [potential, map_add, map_mul, laurentToQuadratic_coordinate,
    laurentToQuadratic_C, laurentToQuadratic_inverseCoordinate]
  unfold quadraticRootInverse
  rw [← mul_assoc, ← map_mul]
  simp

/-- The reverse map respects every polynomial in the base coordinate under the prescribed potential action.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived algebraic rank-one consequence; arbitrary commutative coefficient rings are an explicit generalization
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot.ringHom_ext and liftAlgHom_root/of; Mathlib/Algebra/Polynomial/Monomial.lean, Polynomial.ringHom_ext.
[relation] universal-property verification of the prescribed quotient map
[status] proved
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis.
-/
theorem laurentToQuadratic_potentialHom (q : kˣ) (p : Polynomial k) :
    laurentToQuadratic k q (potentialHom k (q : k) p) =
      algebraMap (Polynomial k) (QuadraticAlgebra k (q : k)) p := by
  have h : (laurentToQuadratic k q).comp (potentialHom k (q : k)).toRingHom =
      algebraMap (Polynomial k) (QuadraticAlgebra k (q : k)) := by
    apply Polynomial.ringHom_ext
    · intro r
      change laurentToQuadratic k q (potentialHom k (q : k) (Polynomial.C r)) = _
      rw [potentialHom_C, laurentToQuadratic_C]
      rfl
    · change laurentToQuadratic k q (potentialHom k (q : k) Polynomial.X) = _
      rw [potentialHom_X, laurentToQuadratic_potential]
  exact RingHom.congr_fun h p

/-- The prescribed quotient-to-Laurent map followed by the reverse map is the identity.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived algebraic rank-one consequence; arbitrary commutative coefficient rings are an explicit generalization
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot.ringHom_ext and liftAlgHom_root/of; Mathlib/Algebra/Polynomial/Monomial.lean, Polynomial.ringHom_ext.
[relation] universal-property verification of the prescribed quotient map
[status] proved
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis.
-/
theorem presentation_left_inverse (q : kˣ) :
    Function.LeftInverse (laurentToQuadratic k q) (quadraticToLaurent k (q : k)) := by
  have h : (laurentToQuadratic k q).comp (quadraticToLaurent k (q : k)).toRingHom =
      RingHom.id (QuadraticAlgebra k (q : k)) := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro p
      change laurentToQuadratic k q
        (quadraticToLaurent k (q : k)
          (algebraMap (Polynomial k) (QuadraticAlgebra k (q : k)) p)) = _
      rw [quadraticToLaurent_base, laurentToQuadratic_potentialHom]
      rfl
    · change laurentToQuadratic k q
        (quadraticToLaurent k (q : k) (quadraticRoot k (q : k))) = _
      rw [quadraticToLaurent_root, laurentToQuadratic_coordinate]
      rfl
  intro x
  exact RingHom.congr_fun h x

/-- The prescribed reverse map followed by the quotient comparison is the identity on the actual Laurent ring.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived algebraic rank-one consequence; arbitrary commutative coefficient rings are an explicit generalization
[source] Mathlib401d
[locator] Mathlib/RingTheory/Localization/Defs.lean, IsLocalization.ringHom_ext; Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial.isLocalization; Mathlib/Algebra/Polynomial/Monomial.lean, Polynomial.ringHom_ext.
[relation] verification through the actual polynomial localization
[status] proved
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis.
-/
theorem presentation_right_inverse (q : kˣ) :
    Function.RightInverse (laurentToQuadratic k q) (quadraticToLaurent k (q : k)) := by
  have h : (quadraticToLaurent k (q : k)).toRingHom.comp (laurentToQuadratic k q) =
      RingHom.id (LaurentCoordinateAlgebra k) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial k))
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, RingHom.id_apply,
        LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C]
      change quadraticToLaurent k (q : k)
        (laurentToQuadratic k q (LaurentPolynomial.C r)) = LaurentPolynomial.C r
      rw [laurentToQuadratic_C]
      exact (quadraticToLaurent k (q : k)).commutes r
    · simp only [RingHom.comp_apply, RingHom.id_apply,
        LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
      change quadraticToLaurent k (q : k)
        (laurentToQuadratic k q (coordinate k)) = coordinate k
      rw [laurentToQuadratic_coordinate, quadraticToLaurent_root]
  intro x
  exact RingHom.congr_fun h x

/-- The two specified comparison maps satisfy the original two-sided inverse target.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived algebraic rank-one consequence; arbitrary commutative coefficient rings are an explicit generalization
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot.ringHom_ext and liftAlgHom_root/of; Mathlib/Algebra/Polynomial/Monomial.lean, Polynomial.ringHom_ext.
[relation] universal-property verification of the prescribed quotient map
[source] Mathlib401d
[locator] Mathlib/RingTheory/Localization/Defs.lean, IsLocalization.ringHom_ext; Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial.isLocalization; Mathlib/Algebra/Polynomial/Monomial.lean, Polynomial.ringHom_ext.
[relation] verification through the actual polynomial localization
[status] proved
[proves] Toric.ProjectiveLineLGAlgebraStatements.presentationInverseStatement
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis.
-/
theorem presentationInverse (q : kˣ) : presentationInverseStatement k q :=
  ⟨presentation_left_inverse k q, presentation_right_inverse k q⟩

/-- The original quotient-to-Laurent comparison is bijective.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived algebraic rank-one consequence; arbitrary commutative coefficient rings are an explicit generalization
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot.ringHom_ext and liftAlgHom_root/of; Mathlib/Algebra/Polynomial/Monomial.lean, Polynomial.ringHom_ext.
[relation] universal-property verification of the prescribed quotient map
[source] Mathlib401d
[locator] Mathlib/RingTheory/Localization/Defs.lean, IsLocalization.ringHom_ext; Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial.isLocalization; Mathlib/Algebra/Polynomial/Monomial.lean, Polynomial.ringHom_ext.
[relation] verification through the actual polynomial localization
[status] proved
[proves] Toric.ProjectiveLineLGAlgebraStatements.quadraticPresentationStatement
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis.
-/
theorem quadraticPresentation (q : kˣ) : quadraticPresentationStatement k q :=
  ⟨(presentation_left_inverse k q).injective,
   (presentation_right_inverse k q).surjective⟩


/-- The prescribed comparison as an actual algebra homomorphism over k[t] acting by the potential.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived algebraic rank-one consequence; arbitrary commutative coefficient rings are an explicit generalization
[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Equiv.lean, AlgEquiv.ofBijective, toLinearEquiv and toRingEquiv; Mathlib/Algebra/Algebra/Defs.lean, Algebra.toModule.
[relation] actual equivalence and explicit module structure
[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Defs.lean, Algebra.toModule and RingHom.toAlgebra; Mathlib/Algebra/Polynomial/Laurent.lean, the independent polynomial Module instance.
[relation] explicit scalar-instance comparison and multiplication law
[status] definition
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis. Both the potential Algebra structure and its Algebra.toModule are explicit when used; the independent default Laurent polynomial Module instance must not substitute for t acting by W.
-/
def presentationAlgHom (q : kˣ) :
    letI := potentialAlgebra k (q : k)
    QuadraticAlgebra k (q : k) →ₐ[Polynomial k] LaurentCoordinateAlgebra k := by
  letI := potentialAlgebra k (q : k)
  exact { (quadraticToLaurent k (q : k)).toRingHom with
    commutes' := quadraticToLaurent_base k (q : k) }

/-- The actual k[t]-algebra equivalence between the quadratic quotient and the Laurent potential algebra.

[source] Auroux2007
[locator] Proposition 4.3 and equation (4.2), p.15; restricted-domain discussion, p.17.
[relation] derived algebraic rank-one consequence; arbitrary commutative coefficient rings are an explicit generalization
[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Equiv.lean, AlgEquiv.ofBijective, toLinearEquiv and toRingEquiv; Mathlib/Algebra/Algebra/Defs.lean, Algebra.toModule.
[relation] actual equivalence and explicit module structure
[status] definition
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis. Both the potential Algebra structure and its Algebra.toModule are explicit when used; the independent default Laurent polynomial Module instance must not substitute for t acting by W.
-/
def presentationAlgEquiv (q : kˣ) :
    letI := potentialAlgebra k (q : k)
    QuadraticAlgebra k (q : k) ≃ₐ[Polynomial k] LaurentCoordinateAlgebra k := by
  letI := potentialAlgebra k (q : k)
  exact AlgEquiv.ofBijective (presentationAlgHom k q) (quadraticPresentation k q)

/-- The constructed algebra equivalence uses the prescribed quotient comparison as its forward map.

[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Equiv.lean, AlgEquiv.ofBijective, toLinearEquiv and toRingEquiv; Mathlib/Algebra/Algebra/Defs.lean, Algebra.toModule.
[relation] actual equivalence and explicit module structure
[status] proved
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis.
-/
theorem presentationAlgEquiv_apply (q : kˣ) (x : QuadraticAlgebra k (q : k)) :
    presentationAlgEquiv k q x = quadraticToLaurent k (q : k) x := rfl

/-- The inverse of the constructed algebra equivalence is the prescribed Laurent evaluation map.

[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Equiv.lean, AlgEquiv.ofBijective, toLinearEquiv and toRingEquiv; Mathlib/Algebra/Algebra/Defs.lean, Algebra.toModule.
[relation] actual equivalence and explicit module structure
[source] Mathlib401d
[locator] Mathlib/Algebra/Polynomial/Laurent.lean, LaurentPolynomial.eval₂_T, eval₂_C and isLocalization.
[relation] existing actual Laurent evaluation and localization
[status] proved
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis.
-/
theorem presentationAlgEquiv_symm_apply (q : kˣ) (x : LaurentCoordinateAlgebra k) :
    letI := potentialAlgebra k (q : k)
    (presentationAlgEquiv k q).symm x = laurentToQuadratic k q x := by
  let := potentialAlgebra k (q : k)
  apply (presentationAlgEquiv k q).injective
  rw [AlgEquiv.apply_symm_apply, presentationAlgEquiv_apply]
  exact (presentation_right_inverse k q x).symm

/-- The potential ring map is finite, discharging the original finiteness target.

[source] Stacks00FD
[locator] Lemma 10.29.9, first paragraph of proof: power basis of the quotient by a polynomial with unit leading coefficient.
[relation] transport of the recalled monic-quotient basis fact; not a restatement of the lemma's image theorem
[source] Mathlib401d
[locator] Mathlib/RingTheory/Finiteness/Basic.lean, Module.Finite.equiv; Mathlib/RingTheory/Finiteness/Defs.lean, RingHom.Finite.
[relation] transfer of module finiteness along an actual linear equivalence
[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Defs.lean, Algebra.toModule and RingHom.toAlgebra; Mathlib/Algebra/Polynomial/Laurent.lean, the independent polynomial Module instance.
[relation] explicit scalar-instance comparison and multiplication law
[status] proved
[proves] Toric.ProjectiveLineLGAlgebraStatements.potentialFiniteModuleStatement
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis. Both the potential Algebra structure and its Algebra.toModule are explicit when used; the independent default Laurent polynomial Module instance must not substitute for t acting by W.
-/
theorem potentialFiniteModule (q : kˣ) : potentialFiniteModuleStatement k q := by
  let := potentialAlgebra k (q : k)
  let : Module (Polynomial k) (LaurentCoordinateAlgebra k) :=
    (potentialAlgebra k (q : k)).toModule
  let := quadraticFinite k (q : k)
  change Module.Finite (Polynomial k) (LaurentCoordinateAlgebra k)
  exact Module.Finite.equiv (presentationAlgEquiv k q).toLinearEquiv

/-- The Laurent ring is free for the explicitly selected potential k[t]-module structure.

[source] Stacks00FD
[locator] Lemma 10.29.9, first paragraph of proof: power basis of the quotient by a polynomial with unit leading coefficient.
[relation] transport of the recalled monic-quotient basis fact; not a restatement of the lemma's image theorem
[source] Mathlib401d
[locator] Mathlib/LinearAlgebra/FreeModule/Basic.lean, Module.Free.of_equiv; Mathlib/Algebra/Algebra/Defs.lean, Algebra.toModule.
[relation] transfer of freeness for the explicitly selected potential module structure
[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Defs.lean, Algebra.toModule and RingHom.toAlgebra; Mathlib/Algebra/Polynomial/Laurent.lean, the independent polynomial Module instance.
[relation] explicit scalar-instance comparison and multiplication law
[status] proved
[proves] Toric.ProjectiveLineLGAlgebraStatements.potentialFreeModuleStatement
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis. Both the potential Algebra structure and its Algebra.toModule are explicit when used; the independent default Laurent polynomial Module instance must not substitute for t acting by W.
-/
theorem potentialFreeModule (q : kˣ) : potentialFreeModuleStatement k q := by
  let := potentialAlgebra k (q : k)
  let : Module (Polynomial k) (LaurentCoordinateAlgebra k) :=
    (potentialAlgebra k (q : k)).toModule
  let := quadraticFree k (q : k)
  exact Module.Free.of_equiv (presentationAlgEquiv k q).toLinearEquiv

/-- The actual potential ring map is flat.

[source] Stacks00FD
[locator] Lemma 10.29.9, first paragraph of proof: power basis of the quotient by a polynomial with unit leading coefficient.
[relation] transport of the recalled monic-quotient basis fact; not a restatement of the lemma's image theorem
[source] Mathlib401d
[locator] Mathlib/RingTheory/Flat/Basic.lean, Module.Flat.of_free; Mathlib/RingTheory/RingHom/Flat.lean, RingHom.Flat.
[relation] flatness of the proved free potential module
[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Defs.lean, Algebra.toModule and RingHom.toAlgebra; Mathlib/Algebra/Polynomial/Laurent.lean, the independent polynomial Module instance.
[relation] explicit scalar-instance comparison and multiplication law
[status] proved
[proves] Toric.ProjectiveLineLGAlgebraStatements.potentialFlatModuleStatement
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis. Both the potential Algebra structure and its Algebra.toModule are explicit when used; the independent default Laurent polynomial Module instance must not substitute for t acting by W.
-/
theorem potentialFlatModule (q : kˣ) : potentialFlatModuleStatement k q := by
  let := potentialAlgebra k (q : k)
  let : Module (Polynomial k) (LaurentCoordinateAlgebra k) :=
    (potentialAlgebra k (q : k)).toModule
  let : Module.Free (Polynomial k) (LaurentCoordinateAlgebra k) := potentialFreeModule k q
  change Module.Flat (Polynomial k) (LaurentCoordinateAlgebra k)
  infer_instance

/-- The algebraic Landau-Ginzburg scheme morphism on the whole torus is finite.

[source] Stacks01WH
[locator] Definition 29.45.1(2); Lemma 29.45.3, tag 01WG.
[relation] finite morphism and its affine-local algebra criterion
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Morphisms/Finite.lean, IsFinite.SpecMap_iff.
[relation] affine ring-map to scheme-map finiteness comparison
[source] Mathlib401d
[locator] Mathlib/RingTheory/Finiteness/Basic.lean, Module.Finite.equiv; Mathlib/RingTheory/Finiteness/Defs.lean, RingHom.Finite.
[relation] transfer of module finiteness along an actual linear equivalence
[status] proved
[proves] Toric.ProjectiveLineLGAlgebraStatements.potentialFiniteMorphismStatement
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis. This concerns the whole algebraic scheme source, not the analytic annulus restriction.
-/
theorem potentialFiniteMorphism (q : kˣ) : potentialFiniteMorphismStatement k q := by
  apply (IsFinite.SpecMap_iff _).mpr
  exact potentialFiniteModule k q

/-- The algebraic Landau-Ginzburg scheme morphism on the whole torus is flat.

[source] Stacks02KB
[locator] Lemma 29.49.2, finite locally free versus finite, flat and locally of finite presentation.
[relation] finite free affine algebra implies the proved geometric properties
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Morphisms/Flat.lean, Flat.SpecMap_iff.
[relation] affine ring-map to scheme-map flatness comparison
[source] Mathlib401d
[locator] Mathlib/RingTheory/Flat/Basic.lean, Module.Flat.of_free; Mathlib/RingTheory/RingHom/Flat.lean, RingHom.Flat.
[relation] flatness of the proved free potential module
[status] proved
[proves] Toric.ProjectiveLineLGAlgebraStatements.potentialFlatMorphismStatement
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis. This concerns the whole algebraic scheme source, not the analytic annulus restriction.
-/
theorem potentialFlatMorphism (q : kˣ) : potentialFlatMorphismStatement k q := by
  apply Flat.SpecMap_iff.mpr
  exact potentialFlatModule k q

/-- The transported actual basis indexed by Fin 2 for the nontrivial coefficient-ring case.

[source] Stacks00FD
[locator] Lemma 10.29.9, first paragraph of proof: power basis of the quotient by a polynomial with unit leading coefficient.
[relation] transport of the recalled monic-quotient basis fact; not a restatement of the lemma's image theorem
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot.powerBasis'; Mathlib/LinearAlgebra/Basis/Defs.lean, Module.Basis.map, reindex_apply and coe_repr_symm.
[relation] actual power-basis transport and coordinate map
[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Defs.lean, Algebra.toModule and RingHom.toAlgebra; Mathlib/Algebra/Polynomial/Laurent.lean, the independent polynomial Module instance.
[relation] explicit scalar-instance comparison and multiplication law
[status] definition
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis. Both the potential Algebra structure and its Algebra.toModule are explicit when used; the independent default Laurent polynomial Module instance must not substitute for t acting by W. The displayed two-element basis assumes Nontrivial k.
-/
def potentialBasis [Nontrivial k] (q : kˣ) :
    letI := potentialAlgebra k (q : k)
    letI : Module (Polynomial k) (LaurentCoordinateAlgebra k) :=
      (potentialAlgebra k (q : k)).toModule
    Module.Basis (Fin 2) (Polynomial k) (LaurentCoordinateAlgebra k) := by
  letI := potentialAlgebra k (q : k)
  letI : Module (Polynomial k) (LaurentCoordinateAlgebra k) :=
    (potentialAlgebra k (q : k)).toModule
  exact (quadraticBasis k (q : k)).map (presentationAlgEquiv k q).toLinearEquiv

/-- The transported basis vector at i is the i-th power of the Laurent coordinate.

[source] Stacks00FD
[locator] Lemma 10.29.9, first paragraph of proof: power basis of the quotient by a polynomial with unit leading coefficient.
[relation] transport of the recalled monic-quotient basis fact; not a restatement of the lemma's image theorem
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot.powerBasis'; Mathlib/LinearAlgebra/Basis/Defs.lean, Module.Basis.map, reindex_apply and coe_repr_symm.
[relation] actual power-basis transport and coordinate map
[status] proved
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis. The displayed two-element basis assumes Nontrivial k.
-/
theorem potentialBasis_apply [Nontrivial k] (q : kˣ) (i : Fin 2) :
    potentialBasis k q i = coordinate k ^ (i : ℕ) := by
  let := potentialAlgebra k (q : k)
  let : Module (Polynomial k) (LaurentCoordinateAlgebra k) :=
    (potentialAlgebra k (q : k)).toModule
  rw [potentialBasis, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply,
    presentationAlgEquiv_apply, quadraticBasis, Module.Basis.reindex_apply,
    (AdjoinRoot.powerBasis' (quadraticPolynomial_monic k (q : k))).basis_eq_pow]
  change quadraticToLaurent k (q : k) (quadraticRoot k (q : k) ^ (i : ℕ)) = _
  rw [map_pow, quadraticToLaurent_root]

/-- The actual transported basis consists of 1 and z in that order.

[source] Stacks00FD
[locator] Lemma 10.29.9, first paragraph of proof: power basis of the quotient by a polynomial with unit leading coefficient.
[relation] transport of the recalled monic-quotient basis fact; not a restatement of the lemma's image theorem
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot.powerBasis'; Mathlib/LinearAlgebra/Basis/Defs.lean, Module.Basis.map, reindex_apply and coe_repr_symm.
[relation] actual power-basis transport and coordinate map
[status] proved
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis. The displayed two-element basis assumes Nontrivial k.
-/
theorem potentialBasis_eq [Nontrivial k] (q : kˣ) :
    (potentialBasis k q : Fin 2 → LaurentCoordinateAlgebra k) = ![1, coordinate k] := by
  funext i
  rw [potentialBasis_apply]
  fin_cases i <;> simp

/-- The original two-coordinate linear map is bijective, including the zero-ring case.

[source] Stacks00FD
[locator] Lemma 10.29.9, first paragraph of proof: power basis of the quotient by a polynomial with unit leading coefficient.
[relation] transport of the recalled monic-quotient basis fact; not a restatement of the lemma's image theorem
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot.powerBasis'; Mathlib/LinearAlgebra/Basis/Defs.lean, Module.Basis.map, reindex_apply and coe_repr_symm.
[relation] actual power-basis transport and coordinate map
[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Defs.lean, Algebra.toModule and RingHom.toAlgebra; Mathlib/Algebra/Polynomial/Laurent.lean, the independent polynomial Module instance.
[relation] explicit scalar-instance comparison and multiplication law
[status] proved
[proves] Toric.ProjectiveLineLGAlgebraStatements.potentialRankTwoStatement
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis. Both the potential Algebra structure and its Algebra.toModule are explicit when used; the independent default Laurent polynomial Module instance must not substitute for t acting by W. The zero-ring case is handled as a bijection between subsingleton types, without asserting invariant numerical rank two.
-/
theorem potentialRankTwo (q : kˣ) : potentialRankTwoStatement k q := by
  cases subsingleton_or_nontrivial k with
  | inl h =>
    let := h
    exact Function.bijective_of_subsingleton' _
  | inr h =>
    let := h
    let := potentialAlgebra k (q : k)
    let : Module (Polynomial k) (LaurentCoordinateAlgebra k) :=
      (potentialAlgebra k (q : k)).toModule
    change Function.Bijective (Finsupp.linearCombination (Polynomial k) ![1, coordinate k])
    rw [← potentialBasis_eq k q, ← Module.Basis.coe_repr_symm]
    exact (potentialBasis k q).repr.symm.bijective


/-- The actual scheme isomorphism from the Laurent mirror source to its quadratic presentation.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Scheme.lean, Scheme.Spec and Spec.map; Mathlib/Algebra/Category/Ring/Basic.lean, RingEquiv.toCommRingCatIso; Mathlib/CategoryTheory/Iso.lean, Functor.mapIso.
[relation] actual spectrum isomorphism induced by the proved ring equivalence
[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Equiv.lean, AlgEquiv.ofBijective, toLinearEquiv and toRingEquiv; Mathlib/Algebra/Algebra/Defs.lean, Algebra.toModule.
[relation] actual equivalence and explicit module structure
[status] definition
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis. This concerns the whole algebraic scheme source, not the analytic annulus restriction.
-/
def presentationSchemeIso (q : kˣ) :
    mirrorScheme k ≅ quadraticScheme k (q : k) := by
  letI := potentialAlgebra k (q : k)
  exact Scheme.Spec.mapIso ((presentationAlgEquiv k q).toRingEquiv.toCommRingCatIso).op

/-- The scheme isomorphism has exactly the already prescribed presentation morphism as its forward map.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Scheme.lean, Scheme.Spec and Spec.map; Mathlib/Algebra/Category/Ring/Basic.lean, RingEquiv.toCommRingCatIso; Mathlib/CategoryTheory/Iso.lean, Functor.mapIso.
[relation] actual spectrum isomorphism induced by the proved ring equivalence
[status] proved
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis. This concerns the whole algebraic scheme source, not the analytic annulus restriction.
-/
theorem presentationSchemeIso_hom (q : kˣ) :
    (presentationSchemeIso k q).hom = presentationMorphism k (q : k) := rfl

/-- The original presentation scheme morphism is an isomorphism.

[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Scheme.lean, Scheme.Spec and Spec.map; Mathlib/Algebra/Category/Ring/Basic.lean, RingEquiv.toCommRingCatIso; Mathlib/CategoryTheory/Iso.lean, Functor.mapIso.
[relation] actual spectrum isomorphism induced by the proved ring equivalence
[status] proved
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis. This concerns the whole algebraic scheme source, not the analytic annulus restriction.
-/
theorem presentationMorphism_isIso (q : kˣ) :
    IsIso (presentationMorphism k (q : k)) := by
  rw [← presentationSchemeIso_hom k q]
  infer_instance

/-- The actual linear equivalence defined by the two-coordinate map for the potential module action.

[source] Mathlib401d
[locator] Mathlib/Algebra/Module/Submodule/Equiv.lean, LinearEquiv.ofBijective; Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean, Finsupp.linearCombination.
[relation] actual coordinate linear equivalence
[source] Mathlib401d
[locator] Mathlib/RingTheory/AdjoinRoot.lean, AdjoinRoot.powerBasis'; Mathlib/LinearAlgebra/Basis/Defs.lean, Module.Basis.map, reindex_apply and coe_repr_symm.
[relation] actual power-basis transport and coordinate map
[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Defs.lean, Algebra.toModule and RingHom.toAlgebra; Mathlib/Algebra/Polynomial/Laurent.lean, the independent polynomial Module instance.
[relation] explicit scalar-instance comparison and multiplication law
[status] definition
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis. Both the potential Algebra structure and its Algebra.toModule are explicit when used; the independent default Laurent polynomial Module instance must not substitute for t acting by W. The zero-ring case is handled as a bijection between subsingleton types, without asserting invariant numerical rank two.
-/
def rankTwoCoordinatesEquiv (q : kˣ) :
    letI := potentialAlgebra k (q : k)
    letI : Module (Polynomial k) (LaurentCoordinateAlgebra k) :=
      (potentialAlgebra k (q : k)).toModule
    (Fin 2 →₀ Polynomial k) ≃ₗ[Polynomial k] LaurentCoordinateAlgebra k := by
  letI := potentialAlgebra k (q : k)
  letI : Module (Polynomial k) (LaurentCoordinateAlgebra k) :=
    (potentialAlgebra k (q : k)).toModule
  exact LinearEquiv.ofBijective (rankTwoCoordinates k (q : k)) (potentialRankTwo k q)


/-- The explicitly selected scalar action multiplies by the prescribed image p(W).

[source] Mathlib401d
[locator] Mathlib/Algebra/Algebra/Defs.lean, Algebra.toModule and RingHom.toAlgebra; Mathlib/Algebra/Polynomial/Laurent.lean, the independent polynomial Module instance.
[relation] explicit scalar-instance comparison and multiplication law
[status] proved
[scope] All coefficient rings are commutative and q is a unit where the presentation equivalence requires it. This is a derived algebraic construction, not an additional mirror-symmetry hypothesis. Both the potential Algebra structure and its Algebra.toModule are explicit when used; the independent default Laurent polynomial Module instance must not substitute for t acting by W.
-/
theorem potentialScalarAction (q : k) (p : Polynomial k) (a : LaurentCoordinateAlgebra k) :
    letI := potentialAlgebra k q
    letI : Module (Polynomial k) (LaurentCoordinateAlgebra k) :=
      (potentialAlgebra k q).toModule
    p • a = potentialHom k q p * a := rfl

end Toric.ProjectiveLineLGPresentationStatements
