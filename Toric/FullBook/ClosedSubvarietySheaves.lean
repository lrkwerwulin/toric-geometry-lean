module

public import Toric.FullBook.SheafFoundations
public import Toric.FullBook.CoherentSheaves
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs

/-!
# CLS 6.0.11: the ideal sheaf and the closed-subvariety exact sequence

The ideal sheaf is an actual kernel in the module-sheaf category. It is
compared with the sectionwise ring kernel and, for reduced source schemes,
the literal residue-field vanishing ideal of the image. Scheme ideal data
alone are not substituted for a module sheaf.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace Toric.FullBook.ClosedSubvarietySheaves

variable {X Y : Scheme} (i : Y ⟶ X)

/-- [source] CLS2011 [locator] Example 6.0.11, structure sheaf as an O_X-module.
[relation] the actual unit module sheaf on the ambient scheme.
[status] construction [scope] multiplication is the actual structure-sheaf action. -/
abbrev structureModule : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- [source] CLS2011 [locator] Example 6.0.11, direct image i_* O_Y.
[relation] the actual module-sheaf pushforward of O_Y.
[status] construction [scope] sections on U are O_Y(i inverse U), with scalars pulled back by i. -/
def directImage : X.Modules :=
  (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Y.ringCatSheaf)

/-- [source] CLS2011 [locator] Example 6.0.11, restriction of regular functions.
[relation] the actual structure-sheaf morphism O_X to i_* O_Y as a module morphism.
[status] construction [scope] its component on every open is i.app U. -/
def restriction : structureModule (X := X) ⟶ directImage i :=
  SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom

/-- [source] CLS2011 [locator] Example 6.0.11, the map O_X(U) to O_Y(i inverse U).
[relation] the constructed module morphism is exactly the actual regular-function pullback on every open.
[status] proved [scope] fixes the map in the short exact sequence, rather than just its source and target. -/
theorem restriction_app (U : X.Opens) (s : Γ(X, U)) :
    (restriction i).app U s = i.app U s := rfl

/-- [source] CLS2011 [locator] Example 6.0.11, ideal sheaf of a closed subvariety.
[relation] the actual kernel module sheaf of restriction to Y.
[status] construction [scope] the comparison with pointwise vanishing uses reducedness explicitly below. -/
abbrev idealSheaf : X.Modules := kernel (restriction i)

/-- [source] CLS2011 [locator] Example 6.0.11, the displayed sequence.
[relation] the actual short complex I_Y to O_X to i_* O_Y.
[status] construction [scope] composition is zero by the actual kernel identity. -/
def complex : ShortComplex X.Modules :=
  ShortComplex.mk (kernel.ι (restriction i)) (restriction i) (kernel.condition _)

/-- [source] CLS2011 [locator] Example 6.0.11, sectionwise ideal.
[relation] the kernel ideal of the actual ring map on U.
[status] construction [scope] no surjectivity on global sections is assumed. -/
def idealSections (U : X.Opens) : Ideal Γ(X, U) := RingHom.ker (i.app U).hom

/-- [source] CLS2011 [locator] Example 6.0.11, sections of I_Y.
[relation] the module-sheaf kernel has the specified sectionwise ring kernel, compatibly with its inclusion.
[status] statement; unproved [scope] the linear equivalence is fixed by the actual kernel inclusion. -/
def kernelSectionsStatement : Prop :=
  ∀ U : X.Opens, ∃ e : Γ(idealSheaf i, U) ≃ₗ[Γ(X, U)] idealSections i U,
    ∀ s, (kernel.ι (restriction i)).app U s = (e s).val

/-- [source] CLS2011 [locator] Example 6.0.11, the literal vanishing condition on Y.
[relation] regular functions vanish in every residue field at points of the image lying in U.
[status] definition [scope] residue values, not membership in an arbitrarily chosen ideal, determine the condition. -/
def VanishesOnImage (U : X.Opens) (s : Γ(X, U)) : Prop :=
  ∀ (y : Y) (hy : i y ∈ U),
    IsLocalRing.residue (X.presheaf.stalk (i y)) (X.presheaf.germ U (i y) hy s) = 0

/-- [source] CLS2011 [locator] Example 6.0.11, I_Y(U) defined by vanishing.
[relation] for a reduced closed subvariety, the actual restriction kernel equals literal pointwise vanishing.
[status] statement; unproved [scope] reducedness excludes nilpotent functions invisible in all residue fields. -/
def vanishingComparisonStatement : Prop :=
  IsClosedImmersion i → IsReduced Y →
    ∀ (U : X.Opens) (s : Γ(X, U)), s ∈ idealSections i U ↔ VanishesOnImage i U s

/-- [source] CLS2011 [locator] Example 6.0.11, displayed short exact sequence.
[relation] restriction to a closed subscheme is surjective as a sheaf map and its kernel is I_Y.
[status] statement; unproved [scope] sheaf epimorphism is not replaced by surjectivity on every open's sections. -/
def shortExactStatement : Prop := IsClosedImmersion i → (complex i).ShortExact

/-- [source] CLS2011 [locator] coherence assertion in Example 6.0.11.
[relation] I_Y, O_X and i_* O_Y are coherent on a locally noetherian ambient scheme.
[status] statement; unproved [scope] closedness is explicit; reducedness is only needed for the separate vanishing interpretation. -/
def coherenceStatement : Prop :=
  IsLocallyNoetherian X → IsClosedImmersion i →
    CoherentSheaves.IsCoherent X (idealSheaf i) ∧
    CoherentSheaves.IsCoherent X (structureModule (X := X)) ∧
    CoherentSheaves.IsCoherent X (directImage i)

end Toric.FullBook.ClosedSubvarietySheaves
