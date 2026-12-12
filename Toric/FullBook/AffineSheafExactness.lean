module

public import Toric.FullBook.SheafFoundations
public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! # CLS 6.0.9: affine module sheaves and exactness -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Toric.FullBook.AffineSheafExactness

variable (R : CommRingCat) (M : ModuleCat R)

/-- [source] CLS2011; Mathlib401d [locator] Example 6.0.9; Modules/Tilde.
[relation] the actual quasicoherent module sheaf associated to an R-module.
[status] construction [scope] the sheaf is built from local fractions on Spec R. -/
abbrev associatedSheaf : (Spec R).Modules := tilde M

/-- [source] CLS2011 [locator] Example 6.0.9.
[relation] the constructed affine module sheaf is quasicoherent.
[status] proved [scope] no finite-generation assumption on M is needed. -/
theorem associatedSheaf_quasicoherent : (associatedSheaf R M).IsQuasicoherent := inferInstance

/-- [source] CLS2011; Mathlib401d [locator] Example 6.0.9 and the affine sheaf construction; tilde.isoTop.
[relation] the original module is naturally isomorphic to the actual global-section module of its associated sheaf.
[status] construction [scope] preserves the R-module structure, not only the underlying abelian group. -/
def globalSectionsIso : M ≅ moduleSpecΓFunctor.obj (associatedSheaf R M) := tilde.isoTop M

/-- [source] CLS2011 [locator] Example 6.0.9 and localization of the module sheaf.
[relation] the actual map from M to sections on the principal open D(f).
[status] construction [scope] this is the map used in the localization universal property. -/
def principalMap (f : R) :
    M ⟶ (modulesSpecToSheaf.obj (associatedSheaf R M)).presheaf.obj
      (Opposite.op (PrimeSpectrum.basicOpen f)) := tilde.toOpen M _

/-- [source] CLS2011; Mathlib401d [locator] Example 6.0.9; tilde.toOpen localization instance.
[relation] sections on D(f) are the actual localization of M at powers of f.
[status] proved [scope] includes f=0 and f=1 and uses the specified localization map. -/
theorem principalMap_isLocalization (f : R) :
    IsLocalizedModule.Away f (principalMap R M f).hom := by
  change IsLocalizedModule.Away f (tilde.toOpen M (PrimeSpectrum.basicOpen f)).hom
  infer_instance

/-- [source] CLS2011 [locator] Example 6.0.9, the sequence of associated sheaves.
[relation] the actual tilde functor sends the given short complex to a sheaf short complex.
[status] construction [scope] the zero-composite condition is transported by the genuine functor. -/
def associatedComplex (S : ShortComplex (ModuleCat R)) : ShortComplex (Spec R).Modules :=
  S.map (tilde.functor R)

/-- [source] CLS2011 [locator] Example 6.0.9.
[relation] the affine tilde functor preserves short exact sequences.
[status] statement; unproved [scope] all three maps and the monomorphism/epimorphism requirements belong to the actual mapped complex. -/
def shortExactStatement (S : ShortComplex (ModuleCat R)) : Prop :=
  S.ShortExact → (associatedComplex R S).ShortExact

end Toric.FullBook.AffineSheafExactness
