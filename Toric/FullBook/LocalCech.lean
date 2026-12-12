module

public import Toric.FullBook.OrderedCechComplex
public import Toric.FullBook.GeneratorPowerExt
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.DirectSum.Module

/-!
# The local Cech complex of a finite generating family

The positive-degree terms are sections of the actual associated module sheaf
on intersections of principal opens. The identification of each such open
with the principal open of the product, and the localization property of its
canonical map from M, are proved below. Degree zero is M itself. All maps
are R-linear, with the ordinary alternating signs.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Toric.FullBook.LocalCech

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite OrderedCech
open scoped BigOperators DirectSum
universe u
variable {R : CommRingCat.{u}} {r : ℕ} (f : Fin r → R) (M : ModuleCat.{u} R)

/-- [source] CLS2011 [locator] Definition 9.5.1, principal opens of the generators.
[status] definition [scope] actual opens of Spec R; they need not cover Spec R. -/
def opens : Fin r → (Spec R).Opens := fun i => PrimeSpectrum.basicOpen (f i)

/-- [source] CLS2011 [locator] Definition 9.5.1, the product of selected generators.
[status] definition [scope] the product has one factor for each entry of the increasing tuple. -/
def product {p : ℕ} (I : Simplex r p) : R := ∏ j, f (I j)

/-- [source] CLS2011 [locator] Definition 9.5.1, localization at the product.
[status] proved [scope] the intersection of principal opens is exactly D(product). -/
theorem intersection_eq_basicOpen {p : ℕ} (I : Simplex r p) :
    intersection (opens f) I = PrimeSpectrum.basicOpen (product f I) := by
  classical
  change (⨅ j, PrimeSpectrum.basicOpen (f (I j)) :
    TopologicalSpace.Opens (PrimeSpectrum R)) = _
  have h (s : Finset (Fin (p + 1))) :
      PrimeSpectrum.basicOpen (∏ j ∈ s, f (I j)) =
        ⨅ j ∈ s, PrimeSpectrum.basicOpen (f (I j)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, PrimeSpectrum.basicOpen_mul, ih]
      rw [Finset.iInf_insert]
  simpa [product] using (h Finset.univ).symm

/-- [source] CLS2011 [locator] Definition 9.5.1, M localized at a product.
[status] proved [scope] the canonical map to the actual section module satisfies
the universal localization property, rather than merely naming the term a localization. -/
theorem section_isLocalized {p : ℕ} (I : Simplex r p) :
    IsLocalizedModule.Away (product f I)
      (tilde.toOpen M (intersection (opens f) I)).hom := by
  rw [intersection_eq_basicOpen]
  infer_instance

/-- [source] CLS2011 [locator] Definition 9.5.1, each localization summand.
[status] proved construction [scope] an actual R-linear equivalence from the
standard fraction localization to the section module used in the complex. -/
def localizationEquiv {p : ℕ} (I : Simplex r p) :
    LocalizedModule (Submonoid.powers (product f I)) M ≃ₗ[R]
      Γ(tilde M, intersection (opens f) I) := by
  letI := section_isLocalized f M I
  exact IsLocalizedModule.iso _ (tilde.toOpen M (intersection (opens f) I)).hom

@[simp] theorem localizationEquiv_mk_one {p : ℕ} (I : Simplex r p) (m : M) :
    localizationEquiv f M I (LocalizedModule.mk m 1) =
      tilde.toOpen M (intersection (opens f) I) m := by
  let _ := section_isLocalized f M I
  exact IsLocalizedModule.iso_mk_one _ _ m

/-- [source] CLS2011 [locator] Definition 9.5.1, localization transition maps.
[status] definition [scope] the actual restriction map transported through
the two canonical localization equivalences. -/
def localizationTransition {p : ℕ} (J : Simplex r (p + 1)) (k : Fin (p + 2)) :
    LocalizedModule (Submonoid.powers (product f (deleteIndex J k))) M →ₗ[R]
      LocalizedModule (Submonoid.powers (product f J)) M :=
  (localizationEquiv f M J).symm.toLinearMap.comp
    (((modulesSpecToSheaf.obj (tilde M)).presheaf.map
      (homOfLE (intersection_le_omit (opens f) J k)).op).hom.comp
      (localizationEquiv f M (deleteIndex J k)).toLinearMap)

/-- [source] CLS2011 [locator] Definition 9.5.1, canonical transition property.
[status] proved [scope] transition preserves m/1; no unrelated maps between
the localization modules are supplied as input. -/
theorem localizationTransition_mk_one {p : ℕ} (J : Simplex r (p + 1))
    (k : Fin (p + 2)) (m : M) :
    localizationTransition f M J k (LocalizedModule.mk m 1) = LocalizedModule.mk m 1 := by
  apply (localizationEquiv f M J).injective
  simp only [localizationTransition, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, localizationEquiv_mk_one]
  change ((modulesSpecToSheaf.obj (tilde M)).presheaf.map
    (homOfLE (intersection_le_omit (opens f) J k)).op).hom
      (localizationEquiv f M (deleteIndex J k) (LocalizedModule.mk m 1)) = _
  rw [localizationEquiv_mk_one]
  exact congrArg (fun g => g m) (tilde.toOpen_res M
    (intersection (opens f) (deleteIndex J k)) (intersection (opens f) J)
    (homOfLE (intersection_le_omit (opens f) J k)))

/-- [source] CLS2011 [locator] Definition 9.5.1, positive-degree terms.
[status] definition [scope] finite families of the actual localized modules,
with their canonical R-module structures. -/
abbrev positiveTerm (p : ℕ) := cochains (opens f) (tilde M) p

/-- [source] CLS2011 [locator] Definition 9.5.1, finite direct sums.
[status] proved construction [scope] the finite section-family term is
canonically R-linearly equivalent to the book's direct sum of localizations. -/
def directSumEquiv (p : ℕ) :
    (⨁ I : Simplex r p, Γ(tilde M, intersection (opens f) I)) ≃ₗ[R]
      positiveTerm f M p := by
  classical
  letI := Fintype.ofFinite (Simplex r p)
  exact DirectSum.linearEquivFunOnFintype R _ _

/-- [source] CLS2011 [locator] Definition 9.5.1, augmentation from M.
[status] definition [scope] the actual localization maps into every one-generator term. -/
def augmentation : M →ₗ[R] positiveTerm f M 0 where
  toFun m I := tilde.toOpen M (intersection (opens f) I) m
  map_add' x y := by funext I; exact map_add _ x y
  map_smul' a x := by funext I; exact map_smul _ a x

/-- [source] CLS2011 [locator] Definition 9.5.1, R-linear alternating differential.
[status] proved construction [scope] the same signed restriction formula as
the ordered sheaf complex, now bundled with the actual R-linearity proof. -/
def positiveDifferential (p : ℕ) : positiveTerm f M p →ₗ[R] positiveTerm f M (p + 1) where
  toFun := OrderedCech.differential (opens f) (tilde M) p
  map_add' x y := by
    funext J
    simp [OrderedCech.differential, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    funext J
    change (∑ k : Fin (p + 2), (-1 : ℤ) ^ k.val •
      (Scheme.Modules.presheaf (tilde M)).map
        (homOfLE (intersection_le_omit (opens f) J k)).op
        (a • x (deleteIndex J k))) =
      a • ∑ k : Fin (p + 2), (-1 : ℤ) ^ k.val •
        (Scheme.Modules.presheaf (tilde M)).map
          (homOfLE (intersection_le_omit (opens f) J k)).op (x (deleteIndex J k))
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Scheme.Modules.map_smul_Spec, smul_comm]

theorem augmentation_squared :
    (positiveDifferential f M 0).comp (augmentation f M) = 0 := by
  apply LinearMap.ext
  intro m
  funext J
  change OrderedCech.differential (opens f) (tilde M) 0 (augmentation f M m) J = 0
  have h (k : Fin 2) :
      (Scheme.Modules.presheaf (tilde M)).map
        (homOfLE (intersection_le_omit (opens f) J k)).op
        (tilde.toOpen M (intersection (opens f) (deleteIndex J k)) m) =
      tilde.toOpen M (intersection (opens f) J) m := by
    exact congrArg (fun g => g m) (tilde.toOpen_res M
      (intersection (opens f) (deleteIndex J k)) (intersection (opens f) J)
      (homOfLE (intersection_le_omit (opens f) J k)))
  change (∑ k : Fin 2, (-1 : ℤ) ^ k.val •
    (Scheme.Modules.presheaf (tilde M)).map
      (homOfLE (intersection_le_omit (opens f) J k)).op
      (tilde.toOpen M (intersection (opens f) (deleteIndex J k)) m)) = 0
  simp only [h, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul,
    Fin.val_one, pow_one, neg_smul, add_neg_cancel]

/-- [source] CLS2011 [locator] Definition 9.5.1, all terms including M in degree zero.
[status] definition [scope] an explicit nonnegative grading with the source convention. -/
def term : ℕ → ModuleCat.{u} R
  | 0 => M
  | p + 1 => ModuleCat.of R (positiveTerm f M p)

/-- [source] CLS2011 [locator] Definition 9.5.1, all differentials.
[status] definition [scope] the first differential is localization; subsequent
differentials are the alternating R-linear restriction maps. -/
def differential : ∀ p, term f M p ⟶ term f M (p + 1)
  | 0 => ModuleCat.ofHom (augmentation f M)
  | p + 1 => ModuleCat.ofHom (positiveDifferential f M p)

/-- [source] CLS2011 [locator] Definition 9.5.1, square-zero assertion.
[status] proved [scope] includes the augmentation and all positive degrees. -/
theorem differential_squared (p : ℕ) :
    differential f M p ≫ differential f M (p + 1) = 0 := by
  cases p with
  | zero =>
    apply ModuleCat.hom_ext
    exact augmentation_squared f M
  | succ p =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact OrderedCechComplex.differentialSquareZero (opens f) (tilde M) p a

/-- [source] CLS2011 [locator] Definition 9.5.1.
[status] proved construction [scope] the actual local Cech cochain complex of
R-modules, not an arbitrary complex supplied as a parameter. -/
def complex : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of (term f M) (differential f M) (differential_squared f M)

/-- [source] CLS2011 [locator] Theorem 9.5.2, right-hand side.
[status] definition [scope] actual homology of the constructed R-linear complex. -/
def cohomology (p : ℕ) : ModuleCat.{u} R := (complex f M).homology p

/-- [source] CLS2011 [locator] Definition 9.5.1, length of the local complex.
[status] proved [scope] the term in degree p+1 vanishes whenever r<=p,
so the complex terminates after the number of generators. -/
theorem highDegreeVanishing (p : ℕ) (hp : r ≤ p) :
    Subsingleton (term f M (p + 1)) :=
  OrderedCechComplex.highDegreeVanishing (opens f) (tilde M) p hp

/-- [source] CLS2011 [locator] Theorem 9.5.2, functoriality of localization terms.
[status] definition [scope] the actual map induced by a module homomorphism. -/
def positiveMap {M N : ModuleCat.{u} R} (g : M ⟶ N) (p : ℕ) :
    positiveTerm f M p →ₗ[R] positiveTerm f N p where
  toFun a I := ((modulesSpecToSheaf.map (tilde.map g)).hom.app
    (op (intersection (opens f) I))) (a I)
  map_add' a b := by
    funext I
    exact ((modulesSpecToSheaf.map (tilde.map g)).hom.app _).hom.map_add _ _
  map_smul' a b := by
    funext I
    exact ((modulesSpecToSheaf.map (tilde.map g)).hom.app _).hom.map_smul _ _

theorem positiveMap_comm {M N : ModuleCat.{u} R} (g : M ⟶ N) (p : ℕ) :
    (positiveDifferential f N p).comp (positiveMap f g p) =
      (positiveMap f g (p + 1)).comp (positiveDifferential f M p) := by
  apply LinearMap.ext
  intro a
  funext J
  change (∑ k : Fin (p + 2), (-1 : ℤ) ^ k.val •
    (Scheme.Modules.presheaf (tilde N)).map
      (homOfLE (intersection_le_omit (opens f) J k)).op
      (((modulesSpecToSheaf.map (tilde.map g)).hom.app _)
        (a (deleteIndex J k)))) =
    ((modulesSpecToSheaf.map (tilde.map g)).hom.app _) (∑ k : Fin (p + 2),
      (-1 : ℤ) ^ k.val • (Scheme.Modules.presheaf (tilde M)).map
        (homOfLE (intersection_le_omit (opens f) J k)).op (a (deleteIndex J k)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul]
  congr 1

theorem augmentation_comm {M N : ModuleCat.{u} R} (g : M ⟶ N) :
    (augmentation f N).comp g.hom = (positiveMap f g 0).comp (augmentation f M) := by
  apply LinearMap.ext
  intro m
  funext I
  exact (congrArg (fun t => t m)
    (tilde.toOpen_map_app g (intersection (opens f) I))).symm

/-- [source] CLS2011 [locator] Theorem 9.5.2, naturality.
[status] definition [scope] degree zero is the original homomorphism;
positive degrees are the induced localization homomorphisms. -/
def termMap {M N : ModuleCat.{u} R} (g : M ⟶ N) :
    ∀ p, term f M p ⟶ term f N p
  | 0 => g
  | p + 1 => ModuleCat.ofHom (positiveMap f g p)

/-- [source] CLS2011 [locator] Theorem 9.5.2, naturality.
[status] proved construction [scope] an actual cochain map with all squares verified. -/
def complexMap {M N : ModuleCat.{u} R} (g : M ⟶ N) : complex f M ⟶ complex f N where
  f := termMap f g
  comm' p q hpq := by
    obtain rfl : p + 1 = q := hpq
    simp only [complex, CochainComplex.of_d]
    apply ModuleCat.hom_ext
    cases p with
    | zero => exact augmentation_comm f g
    | succ p => exact positiveMap_comm f g p

theorem positiveMap_id (p : ℕ) : positiveMap f (𝟙 M) p = LinearMap.id := by
  ext a I
  simp [positiveMap, tilde.map_id]

theorem positiveMap_comp {M N P : ModuleCat.{u} R} (g : M ⟶ N) (h : N ⟶ P) (p : ℕ) :
    positiveMap f (g ≫ h) p = (positiveMap f h p).comp (positiveMap f g p) := by
  ext a I
  simp [positiveMap, tilde.map_comp]

/-- [source] CLS2011 [locator] Theorem 9.5.2, natural cohomology functor.
[status] proved construction [scope] the local Cech construction on modules
and module maps, including identity and composition laws. -/
def complexFunctor : ModuleCat.{u} R ⥤ CochainComplex (ModuleCat.{u} R) ℕ where
  obj := complex f
  map := complexMap f
  map_id M := by
    apply HomologicalComplex.Hom.ext
    funext p
    cases p with
    | zero => rfl
    | succ p =>
      apply ModuleCat.hom_ext
      exact positiveMap_id f M p
  map_comp g h := by
    apply HomologicalComplex.Hom.ext
    funext p
    cases p with
    | zero => rfl
    | succ p =>
      apply ModuleCat.hom_ext
      exact positiveMap_comp f g h p

/-- [source] CLS2011 [locator] Theorem 9.5.2, naturality in M.
[status] definition [scope] cohomology is taken by Mathlib's actual homology functor. -/
def cohomologyFunctor (p : ℕ) : ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  complexFunctor f ⋙ HomologicalComplex.homologyFunctor _ _ p

/-- [source] CLS2011; Stacks dualizing.tex, lemma-compute-local-cohomology-noetherian.
[locator] Theorem 9.5.2.
[status] statement [scope] the full R-linear natural-isomorphism formulation
between derived ideal torsion and the constructed local Cech cohomology.
The book's finite-type complex-algebra hypothesis implies the stated Noetherian hypothesis. -/
def localCohomologyComparisonStatement : Prop :=
  IsNoetherianRing R → ∀ p : ℕ,
    Nonempty (IdealTorsion.derivedTorsion (GeneratorPowerExt.generatedIdeal f) p ≅
      cohomologyFunctor f p)

end Toric.FullBook.LocalCech
