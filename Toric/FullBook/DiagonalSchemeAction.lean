module

public import Toric.FullBook.GITSectionRing
public import Toric.FullBook.InvariantAlgebra
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.CharZero.Infinite

/-!
# The diagonal action on the affine coordinate ring and scheme

The polynomial substitution maps, inverse substitutions and resulting
scheme automorphisms are constructed. This provides the actual ambient
action required for a future categorical-quotient statement on the
semistable open; no quotient map is postulated here.
-/

@[expose] public noncomputable section
namespace Toric.FullBook.DiagonalSchemeAction

open AlgebraicGeometry CategoryTheory DiagonalGIT
universe u
variable {A : Type u} [AddCommGroup A] {r : ℕ}

/-- [source] CLS2011 [locator] §14.1, polynomial pullback of the diagonal action.
[status] definition [scope] sends x_i to g(weight_i) x_i as an actual algebra homomorphism. -/
def rescale (δ : (Fin r → ℤ) →+ A) (g : DiagonalGroup A) :
    CoordinateRing r →ₐ[ℂ] CoordinateRing r :=
  MvPolynomial.aeval (fun i =>
    MvPolynomial.C (g (Multiplicative.ofAdd (coordinateWeight δ i)) : ℂ) * MvPolynomial.X i)

theorem rescale_one (δ : (Fin r → ℤ) →+ A) : rescale δ 1 = AlgHom.id ℂ _ := by
  ext i
  simp [rescale]

theorem rescale_comp (δ : (Fin r → ℤ) →+ A) (g h : DiagonalGroup A) :
    (rescale δ g).comp (rescale δ h) = rescale δ (g * h) := by
  ext i
  simp [rescale, mul_comm, mul_left_comm]

/-- [source] CLS2011 [locator] §14.1, algebra automorphism induced by g.
[status] definition [scope] the inverse is the actual inverse-character substitution. -/
def rescaleEquiv (δ : (Fin r → ℤ) →+ A) (g : DiagonalGroup A) :
    CoordinateRing r ≃ₐ[ℂ] CoordinateRing r :=
  AlgEquiv.ofAlgHom (rescale δ g) (rescale δ g⁻¹)
    (by
      have h : g * g⁻¹ = 1 := mul_inv_cancel g
      rw [rescale_comp, h, rescale_one])
    (by
      have h : g⁻¹ * g = 1 := inv_mul_cancel g
      rw [rescale_comp, h, rescale_one])

/-- [source] CLS2011 [locator] §14.1, action on polynomial functions.
[status] definition [scope] contragredient action F(p) maps to F(g^-1 p),
with identity and multiplication laws proved. -/
def polynomialAction (δ : (Fin r → ℤ) →+ A) :
    InvariantAlgebra.AlgebraAction (k := ℂ) (A := CoordinateRing r) (G := DiagonalGroup A) where
  toFun g := rescaleEquiv δ g⁻¹
  map_one' := by
    apply AlgEquiv.coe_toAlgHom_injective
    exact rescale_one δ
  map_mul' g h := by
    apply AlgEquiv.coe_toAlgHom_injective
    change rescale δ (g * h)⁻¹ = (rescale δ g⁻¹).comp (rescale δ h⁻¹)
    rw [rescale_comp]
    have hinv : (g * h)⁻¹ = h⁻¹ * g⁻¹ := mul_inv_rev g h
    rw [hinv, mul_comm h⁻¹ g⁻¹]

/-- [source] CLS2011 [locator] Lemma 14.1.1, evaluation formula.
[status] proved [scope] substitution agrees with the previously constructed
action on complex points, for every polynomial. -/
theorem eval_rescale (δ : (Fin r → ℤ) →+ A) (g : DiagonalGroup A)
    (p : AffineSpace r) (F : CoordinateRing r) :
    MvPolynomial.eval p (rescale δ g F) = MvPolynomial.eval (act δ g p) F := by
  have h : (MvPolynomial.aeval p).comp (rescale δ g) = MvPolynomial.aeval (act δ g p) := by
    ext i
    simp [rescale, act]
  exact AlgHom.congr_fun h F

/-- [source] CLS2011 [locator] §14.1, the fixed polynomial algebra.
[status] proved [scope] equality with the previously constructed degree-zero
invariant algebra; invariance is not a new unrelated predicate. -/
theorem fixedAlgebra_eq_zeroAlgebra (δ : (Fin r → ℤ) →+ A) (χ : A) :
    InvariantAlgebra.fixedAlgebra (polynomialAction δ) = GITSectionRing.zeroAlgebra δ χ := by
  ext F
  rw [GITSectionRing.mem_zeroAlgebra]
  change (∀ g, rescale δ g⁻¹ F = F) ↔ IsSemiInvariant δ 0 F
  constructor
  · intro h g p
    have hg := congrArg (MvPolynomial.eval p) (h g⁻¹)
    have hinv : g⁻¹⁻¹ = g := inv_inv g
    rw [hinv] at hg
    simpa [eval_rescale, characterValue] using hg
  · intro h g
    apply MvPolynomial.funext
    intro p
    simpa [eval_rescale, characterValue] using h g⁻¹ p

/-- [source] CLS2011 [locator] §14.1, ambient affine space.
[status] definition [scope] actual affine scheme Spec(C[x_1,...,x_r]). -/
abbrev affineSpaceScheme : Scheme := Spec (CommRingCat.of (CoordinateRing r))

/-- [source] CLS2011 [locator] §14.1, action on affine space as a scheme.
[status] definition [scope] the actual scheme automorphism induced by
the coordinate substitution for g. -/
def schemeEquiv (δ : (Fin r → ℤ) →+ A) (g : DiagonalGroup A) :
    affineSpaceScheme (r := r) ≅ affineSpaceScheme (r := r) :=
  Scheme.Spec.mapIso ((rescaleEquiv δ g).toRingEquiv.toCommRingCatIso).op

/-- [source] CLS2011 [locator] §14.1, complex points of affine space.
[status] definition [scope] the actual prime kernel of polynomial evaluation. -/
def point (p : AffineSpace r) : affineSpaceScheme (r := r) :=
  ⟨RingHom.ker (MvPolynomial.eval p), RingHom.ker_isPrime (MvPolynomial.eval p)⟩

theorem point_mem_basicOpen (p : AffineSpace r) (F : CoordinateRing r) :
    point p ∈ PrimeSpectrum.basicOpen F ↔ MvPolynomial.eval p F ≠ 0 := Iff.rfl

/-- [source] CLS2011 [locator] §14.1, compatibility of the scheme action.
[status] proved [scope] the scheme automorphism sends evaluation points
by precisely the previously defined diagonal action, with no inverse-sign ambiguity. -/
theorem schemeEquiv_point (δ : (Fin r → ℤ) →+ A) (g : DiagonalGroup A)
    (p : AffineSpace r) :
    (schemeEquiv δ g).hom (point p) = point (act δ g p) := by
  change (Spec.map (CommRingCat.ofHom (rescale δ g).toRingHom)) (point p) = _
  rw [Spec.map_apply]
  apply PrimeSpectrum.ext
  ext F
  change MvPolynomial.eval p (rescale δ g F) = 0 ↔ _
  rw [eval_rescale]
  rfl

/-- [source] CLS2011 [locator] Definition 14.1.6(c), semistable open.
[status] definition [scope] actual union of principal opens defined by
all positive-degree semi-invariant polynomial sections. -/
def semistableOpen (δ : (Fin r → ℤ) →+ A) (χ : A) : (affineSpaceScheme (r := r)).Opens :=
  ⨆ (d : ℕ) (_ : 0 < d) (F : GITSectionRing.semiInvariantModule δ χ d),
    PrimeSpectrum.basicOpen (F : CoordinateRing r)

/-- [source] CLS2011 [locator] Definition 14.1.6(c), semistable variety.
[status] definition [scope] the actual open subscheme of affine space. -/
def semistableScheme (δ : (Fin r → ℤ) →+ A) (χ : A) : Scheme :=
  (semistableOpen δ χ).toScheme

/-- [source] CLS2011 [locator] Definition 14.1.6(c).
[status] proved [scope] the open subscheme has exactly the already defined
semistable complex points; no separate locus is silently substituted. -/
theorem point_mem_semistableOpen (δ : (Fin r → ℤ) →+ A) (χ : A) (p : AffineSpace r) :
    point p ∈ semistableOpen δ χ ↔ IsSemistable δ χ p := by
  constructor
  · intro hp
    obtain ⟨d, hp⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
    obtain ⟨hd, hp⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
    obtain ⟨F, hF⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
    exact ⟨d, hd, F.val, F.property, (point_mem_basicOpen p F).mp hF⟩
  · rintro ⟨d, hd, F, hF, hp⟩
    apply TopologicalSpace.Opens.mem_iSup.mpr
    refine ⟨d, TopologicalSpace.Opens.mem_iSup.mpr ⟨hd, ?_⟩⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨⟨F, hF⟩, (point_mem_basicOpen p F).mpr hp⟩

/-- [source] CLS2011 [locator] §14.1, invariance of the semistable locus.
[status] statement [scope] invariance on the entire scheme, including
nonclosed prime points, under the actual scheme automorphism. -/
def semistableOpenInvarianceStatement (δ : (Fin r → ℤ) →+ A) (χ : A) : Prop :=
  ∀ g : DiagonalGroup A,
    (schemeEquiv δ g).hom ⁻¹ᵁ semistableOpen δ χ = semistableOpen δ χ

end Toric.FullBook.DiagonalSchemeAction
