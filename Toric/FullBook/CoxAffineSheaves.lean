module

public import Toric.FullBook.CoxLocalizationFunctor
public import Toric.FullBook.AffineSheafExactness
public import Toric.FullBook.CoherentSheaves

/-!
# Affine pieces of the sheaf associated to a graded Cox module

These are genuine tilde sheaves on Spec((S_xhat)_0). Identifying these
affine spectra with the fan charts and gluing over the toric variety are
separate geometric comparison obligations.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry
open Toric.FanoMirrorStatements

namespace Toric.FullBook.CoxAffineSheaves

variable {n : ℕ} {fan : FiniteRationalFan n} (R : RayEnumeration fan) (σ : Toric.Cone n)

/-- [source] CLS2011 [locator] equation (5.3.1), affine scalar ring.
[relation] the actual degree-zero localization at the complement monomial of sigma.
[status] construction [scope] not silently identified with the semigroup coordinate ring. -/
abbrev ChartRing := CoxLocalization.ZeroRing R (CoxRing.complementMonomial R σ)

/-- [source] CLS2011 [locator] Proposition 5.3.3, affine degree-zero module.
[relation] actual homogeneous fractions of degree zero at x-hat-sigma.
[status] construction [scope] homogeneity of the denominator is the proved CoxGrading.complement_homogeneous. -/
abbrev ChartModule (M : CoxGradedModules.Data R) :=
  CoxLocalization.degreeZero R (CoxRing.complementMonomial R σ) (CoxGrading.complementDegree R σ)
    (CoxGrading.complement_homogeneous R σ) M

/-- [source] CLS2011 [locator] Proposition 5.3.3, affine sheaf construction.
[relation] the actual composite of the degree-zero localization functor and the affine tilde functor.
[status] construction [scope] the target is the spectrum of the constructed degree-zero ring; fan-chart identification and global gluing are not assumed. -/
abbrev affineFunctor : CoxGradedModules.Data R ⥤ (Spec (CommRingCat.of (ChartRing R σ))).Modules :=
  CoxLocalizationFunctor.componentFunctor R (CoxRing.complementMonomial R σ)
    (CoxGrading.complementDegree R σ) (CoxGrading.complement_homogeneous R σ) 0 ⋙
      tilde.functor (CommRingCat.of (ChartRing R σ))

instance affineFunctor_preservesZero : (affineFunctor R σ).PreservesZeroMorphisms where
  map_zero M N := by
    dsimp only [affineFunctor, Functor.comp_map]
    rw [Functor.map_zero]
    exact tilde.map_zero

/-- [source] CLS2011 [locator] Proposition 5.3.3, local associated sheaf.
[relation] the genuine affine module sheaf of the localized degree-zero Cox module.
[status] construction [scope] no globally glued toric sheaf is chosen here. -/
abbrev associated (M : CoxGradedModules.Data R) := (affineFunctor R σ).obj M

/-- [source] CLS2011 [locator] Proposition 5.3.3, local quasicoherence.
[relation] every affine piece of the construction is quasicoherent.
[status] proved [scope] arbitrary graded modules are allowed. -/
theorem associated_quasicoherent (M : CoxGradedModules.Data R) :
    (associated R σ M).IsQuasicoherent := by
  change (tilde _).IsQuasicoherent
  infer_instance

/-- [source] CLS2011 [locator] Lemma 5.3.5.
[relation] each homogeneous localized piece of S is finite over the degree-zero localized ring.
[status] statement; unproved [scope] S is represented by its actual regular graded module; the ring/localized-regular-module comparison is not used as an axiom. -/
def finiteRingPieceStatement (a : CoxRing.DegreeGroup R) : Prop :=
  Module.Finite (ChartRing R σ)
    (CoxLocalization.component R (CoxRing.complementMonomial R σ)
      (CoxGrading.complementDegree R σ) (CoxGrading.complement_homogeneous R σ)
        (CoxGradedModules.regular R) a)

/-- [source] CLS2011 [locator] Proposition 5.3.6, local finite-generation step.
[relation] a finite graded S-module has a finite localized degree-zero module.
[status] statement; unproved [scope] uses the actual module-finiteness predicates on the two different scalar rings. -/
def finiteModuleStatement (M : CoxGradedModules.Data R) : Prop :=
  Module.Finite (CoxRing.Ring R) M.carrier → Module.Finite (ChartRing R σ) (ChartModule R σ M)

/-- [source] CLS2011 [locator] Proposition 5.3.6, affine coherence.
[relation] the actual affine sheaf of a finite graded S-module is coherent.
[status] statement; unproved [scope] CoherentSheaves.IsCoherent includes local Noetherianity and finite-type quasicoherence; this is not a claim that global gluing has already been constructed. -/
def coherenceStatement (M : CoxGradedModules.Data R) : Prop :=
  Module.Finite (CoxRing.Ring R) M.carrier →
    CoherentSheaves.IsCoherent (Spec (CommRingCat.of (ChartRing R σ))) (associated R σ M)

/-- [source] CLS2011 [locator] Example 6.0.10, exactness on affine toric charts.
[relation] short exact graded module complexes induce short exact complexes of the actual affine associated sheaves.
[status] statement; unproved [scope] the complex is mapped by the actual composite functor; transfer to fan charts and global exactness remain separate. -/
def shortExactStatement (S : ShortComplex (CoxGradedModules.Data R)) : Prop :=
  CoxGradedModules.IsShortExact S → (S.map (affineFunctor R σ)).ShortExact

end Toric.FullBook.CoxAffineSheaves
