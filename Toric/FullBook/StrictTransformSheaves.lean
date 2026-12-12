module

public import Toric.FullBook.AffineStrictTransform
public import Toric.FullBook.CoherentSheaves

/-! # Strict transforms of module sheaves over an affine blowup base

Sections supported on the exceptional locus form the kernel of the
actual restriction adjunction unit. The strict transform is the quotient
by that kernel. This constructs the sheaf and the strict-transform scheme
for arbitrary morphisms to the affine base, in addition to closed subschemes.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace Toric.FullBook.StrictTransformSheaves

universe u
variable {Y : Scheme.{u}} (U : Y.Opens) (F : Y.Modules)

/-- [source] Stacks, divisors.tex [locator] sections supported on the complement in definition-strict-transform.
[relation] the actual adjunction-unit map from a module sheaf to its restriction followed by pushforward.
[status] construction [scope] no pointwise-function replacement of the module sheaf is used. -/
def restrictionUnit : F ⟶ (Scheme.Modules.pushforward U.ι).obj ((Scheme.Modules.pullback U.ι).obj F) :=
  (Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app F

/-- [source] Stacks, divisors.tex [locator] supported sections in definition-strict-transform.
[relation] the actual module-sheaf kernel of restriction to U.
[status] construction [scope] support lies in the complement of U in the sheaf-theoretic sense. -/
def supportedSubsheaf : Y.Modules := kernel (restrictionUnit U F)

/-- [source] Stacks, divisors.tex [locator] quotient by sections supported on the exceptional locus.
[relation] the actual cokernel of the supported-subsheaf inclusion.
[status] construction [scope] quotient is taken in the abelian category of module sheaves. -/
def quotient : Y.Modules := cokernel (kernel.ι (restrictionUnit U F))

/-- [source] Stacks, divisors.tex [locator] the strict-transform quotient map.
[relation] the canonical module-sheaf epimorphism to the constructed quotient.
[status] construction [scope] its kernel contains the supported subsheaf by the cokernel law. -/
def quotientMap : F ⟶ quotient U F := cokernel.π (kernel.ι (restrictionUnit U F))

/-- [source] Stacks, divisors.tex [locator] quotient by the supported subsheaf.
[relation] the supported inclusion followed by the actual quotient map is zero.
[status] proved [scope] the construction uses the categorical cokernel identity. -/
theorem killsSupported : kernel.ι (restrictionUnit U F) ≫ quotientMap U F = 0 :=
  cokernel.condition _

/-- [source] Stacks, divisors.tex [locator] sections supported on a closed complement.
[relation] sections of the kernel are exactly sections whose restriction to V intersect U is zero.
[status] statement; unproved [scope] the inclusion and restriction maps are the actual module-sheaf maps on each open V. -/
def supportedSectionsStatement : Prop :=
  ∀ V : Y.Opens, Set.range ((kernel.ι (restrictionUnit U F)).app V) =
    {s : Γ(F, V) | F.presheaf.map (homOfLE (show V ⊓ U ≤ V from inf_le_left)).op s = 0}

variable {R : Type u} [CommRing R] (I : Ideal R)
variable {X : Scheme.{u}} (f : X ⟶ AffineBlowup.Base R)

/-- [source] Stacks, divisors.tex [locator] ambient fiber product in definition-strict-transform.
[relation] the actual base change of the affine blowup along f.
[status] construction [scope] X may be arbitrary over the affine base. -/
abbrev ambient := pullback f (AffineBlowup.projection I)

/-- [source] Stacks, divisors.tex [locator] complement of the pulled-back exceptional divisor.
[relation] the actual open in the fiber product lying over the nonexceptional part of the blowup.
[status] construction [scope] this fixes the locus on which supported sections vanish. -/
def away : (ambient I f).Opens :=
  pullback.snd f (AffineBlowup.projection I) ⁻¹ᵁ AffineStrictTransform.awayOpen I

/-- [source] Stacks, divisors.tex [locator] pullback of F before taking its strict transform.
[relation] the actual module-sheaf pullback from X to the fiber product.
[status] construction [scope] no quasicoherence or flatness is assumed for construction. -/
def pulledBack (M : X.Modules) : (ambient I f).Modules :=
  (Scheme.Modules.pullback (pullback.fst f (AffineBlowup.projection I))).obj M

/-- [source] Stacks, divisors.tex [locator] definition-strict-transform, first clause.
[relation] the actual pullback module sheaf modulo its subsheaf supported on the exceptional locus.
[status] construction [scope] quasicoherence is a separate target below. -/
def strictModule (M : X.Modules) : (ambient I f).Modules :=
  quotient (away I f) (pulledBack I f M)

/-- [source] Stacks, divisors.tex [locator] definition-strict-transform, second clause.
[relation] the actual ideal kernel defining the scheme-theoretic closure of the nonexceptional open in the fiber product.
[status] construction [scope] retains the scheme structure of the strict transform. -/
def strictIdeal : (ambient I f).IdealSheafData := (away I f).ι.ker

/-- [source] Stacks, divisors.tex [locator] strict transform of X in definition-strict-transform.
[relation] the actual closed subscheme of the base-changed blowup cut out by supported functions.
[status] construction [scope] specializes to the closed-subscheme construction after the comparison below. -/
def strictScheme : Scheme.{u} := (strictIdeal I f).subscheme

/-- [source] Stacks, divisors.tex [locator] closed immersion of the strict transform.
[relation] the canonical inclusion into the fiber-product ambient scheme.
[status] construction [scope] defined by the actual ideal kernel. -/
def strictInclusion : strictScheme I f ⟶ ambient I f := (strictIdeal I f).subschemeι

/-- [source] Stacks, divisors.tex [locator] the strict transform over its original scheme in lemma-strict-transform.
[relation] the actual composite of the strict inclusion and the first fiber-product projection.
[status] construction [scope] this fixes the map along which the original module is pulled back again. -/
def toOriginal : strictScheme I f ⟶ X :=
  strictInclusion I f ≫ pullback.fst f (AffineBlowup.projection I)

/-- [source] Stacks, divisors.tex [locator] the nonexceptional open in the intrinsic strict transform.
[relation] the inverse image of the same nonexceptional locus under the actual strict inclusion.
[status] construction [scope] no unrelated open or alternative center is chosen. -/
def intrinsicAway : (strictScheme I f).Opens := strictInclusion I f ⁻¹ᵁ away I f

/-- [source] Stacks, divisors.tex [locator] intrinsic module strict transform in lemma-strict-transform, second clause.
[relation] the specified pullback to the strict scheme modulo sections supported on its exceptional complement.
[status] construction [scope] this is the fixed comparison object, not an existentially supplied module. -/
def intrinsicStrictModule (M : X.Modules) : (strictScheme I f).Modules :=
  quotient (intrinsicAway I f) ((Scheme.Modules.pullback (toOriginal I f)).obj M)

/-- [source] Stacks, divisors.tex [locator] quasicoherence preceding definition-strict-transform.
[relation] the constructed strict transform of a quasicoherent module is quasicoherent.
[status] statement; unproved [scope] the result applies to the actual quotient module on the actual fiber product. -/
def quasicoherentStatement (M : X.Modules) : Prop :=
  M.IsQuasicoherent → (strictModule I f M).IsQuasicoherent

/-- [source] Stacks, divisors.tex [locator] lemma-strict-transform, second clause.
[relation] the constructed strict module is the pushforward of the specified intrinsic strict module on the actual strict-transform scheme.
[status] statement; unproved [scope] both module objects are fixed before asserting the isomorphism in the ambient module-sheaf category. -/
def moduleOnStrictSchemeStatement (M : X.Modules) : Prop :=
  M.IsQuasicoherent → (intrinsicStrictModule I f M).IsQuasicoherent ∧
    Nonempty ((Scheme.Modules.pushforward (strictInclusion I f)).obj (intrinsicStrictModule I f M) ≅
      strictModule I f M)

/-- [source] Stacks, divisors.tex [locator] definition-strict-transform specialized to a closed affine subscheme.
[relation] the general fiber-product construction agrees with the existing closed-subscheme strict transform, over the actual blowup.
[status] statement; unproved [scope] both sides are independently constructed from actual ideal kernels. -/
def closedCaseComparisonStatement (J : Ideal R) : Prop :=
  ∃ e : strictScheme I (AffineBlowup.centerInclusion J) ≅ AffineStrictTransform.strict I J,
    e.hom ≫ AffineStrictTransform.inclusion I J =
      strictInclusion I (AffineBlowup.centerInclusion J) ≫
        pullback.snd (AffineBlowup.centerInclusion J) (AffineBlowup.projection I)

end Toric.FullBook.StrictTransformSheaves
