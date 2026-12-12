module

public import Toric.FullBook.SheafFoundations
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.Basic.Complex.Basic

/-!
# CLS 6.0.23--6.0.25: fibers and evaluation of a linear system

The fiber is the actual residue-field tensor product of the stalk. A linear
system is a subspace of the actual complex global-section module. Its source
sheaf is obtained by tilde followed by pullback from Spec C, and evaluation
is constructed from the two genuine adjunctions. It respects the vector-space
relations in W; it is not the free sheaf on the underlying set of W.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open scoped TensorProduct Pointwise

namespace Toric.FullBook.LineBundleSections

variable (X : Scheme)

/-- [source] CLS2011; StacksProject [locator] equation (6.0.4); modules.tex, fibers of module sheaves.
[relation] the residue field of the actual local ring at the point.
[status] construction [scope] at a general scheme point the field need not equal C. -/
abbrev residueField (x : X) := IsLocalRing.ResidueField (X.presheaf.stalk x)

/-- [source] CLS2011; StacksProject [locator] equation (6.0.4); modules.tex, fiber of a sheaf.
[relation] tensor the actual stalk with its residue field.
[status] construction [scope] this algebraic fiber is distinct from the stalk itself. -/
abbrev Fiber (F : X.Modules) (x : X) :=
  residueField X x ⊗[X.presheaf.stalk x] SheafFoundations.stalk X F x

/-- [source] CLS2011 [locator] equation (6.0.4), value of a section in the fiber.
[relation] one tensor the actual germ of the section.
[status] construction [scope] defined on any open containing the point. -/
def fiberValue (F : X.Modules) (U : X.Opens) (x : X) (hx : x ∈ U)
    (s : Γ(F, U)) : Fiber X F x :=
  (1 : residueField X x) ⊗ₜ[X.presheaf.stalk x] SheafFoundations.germ X F U x hx s

/-- [source] CLS2011 [locator] equation (6.0.4), maximal-ideal multiple of the stalk.
[relation] the actual submodule m_x F_x.
[status] construction [scope] the ideal is the maximal ideal of O_(X,x). -/
def maximalPart (F : X.Modules) (x : X) :
    Submodule (X.presheaf.stalk x) (SheafFoundations.stalk X F x) :=
  IsLocalRing.maximalIdeal (X.presheaf.stalk x) • ⊤

/-- [source] CLS2011 [locator] equation (6.0.4) and Exercise 6.0.7.
[relation] a value is nonzero in the fiber exactly when its germ avoids m_x F_x and generates the rank-one stalk.
[status] statement; unproved [scope] local freeness of rank one is the only sheaf hypothesis; all points and opens are explicit. -/
def fiberNonvanishingStatement (F : X.Modules) : Prop :=
  SheafFoundations.Invertible X F →
    ∀ (U : X.Opens) (x : X) (hx : x ∈ U) (s : Γ(F, U)),
      (fiberValue X F U x hx s ≠ 0 ↔
        SheafFoundations.germ X F U x hx s ∉ maximalPart X F x) ∧
      (fiberValue X F U x hx s ≠ 0 ↔
        Submodule.span (X.presheaf.stalk x)
          {SheafFoundations.germ X F U x hx s} = ⊤)

variable (b : X ⟶ Spec (CommRingCat.of ℂ))

/-- [source] CLS2011; Mathlib401d [locator] Definition 6.0.23; tilde-Gamma and pullback-pushforward adjunctions.
[relation] the actual functor W maps to O_X tensor_C W.
[status] construction [scope] uses tilde on Spec C and the given structure morphism of X. -/
def extensionFunctor : ModuleCat ℂ ⥤ X.Modules :=
  tilde.functor (CommRingCat.of ℂ) ⋙ Scheme.Modules.pullback b

/-- [source] CLS2011; Mathlib401d [locator] Definition 6.0.23, complex global-section module.
[relation] actual global sections with the C-module structure induced by b.
[status] construction [scope] the right adjoint uses the structure map, not an arbitrary C-action. -/
def globalFunctor : X.Modules ⥤ ModuleCat ℂ :=
  Scheme.Modules.pushforward b ⋙ moduleSpecΓFunctor

/-- [source] CLS2011; Mathlib401d [locator] evaluation in Proposition 6.0.24; tilde.adjunction and pullbackPushforwardAdjunction.
[relation] the two existing adjunctions give extension of scalars left adjoint to global sections.
[status] proved construction [scope] no evaluation or universal-property axiom is introduced. -/
def extensionAdjunction : extensionFunctor X b ⊣ globalFunctor X b :=
  (tilde.adjunction (R := CommRingCat.of ℂ)).comp (Scheme.Modules.pullbackPushforwardAdjunction b)

/-- [source] CLS2011 [locator] Definition 6.0.23, W subset Gamma(X,F).
[relation] the underlying global-section vector space of the right adjoint.
[status] construction [scope] its top-open transport to Gamma(F,top) is given below. -/
abbrev GlobalSections (F : X.Modules) := (globalFunctor X b).obj F

/-- [source] CLS2011; Mathlib401d [locator] global sections in Definition 6.0.23; pushforward on the top open.
[relation] canonical identity-of-open-sets transport to the original sheaf's global sections.
[status] construction [scope] no section is selected or discarded. -/
def globalSectionEquiv (F : X.Modules) : GlobalSections X b F ≃ Γ(F, ⊤) :=
  Equiv.cast (by rfl)

/-- [source] CLS2011 [locator] W tensor_C O_X in Proposition 6.0.24.
[relation] actual scalar-extension sheaf of the given subspace.
[status] construction [scope] W's linear relations are retained by the tilde and pullback functors. -/
def linearSystemSheaf (F : X.Modules) (W : Submodule ℂ (GlobalSections X b F)) : X.Modules :=
  (extensionFunctor X b).obj (ModuleCat.of ℂ W)

/-- [source] CLS2011 [locator] inclusion of W in global sections, Definition 6.0.23.
[relation] actual complex-linear inclusion of the specified subspace.
[status] construction [scope] its codomain retains the structure-map-induced scalar action. -/
def linearSystemInclusion (F : X.Modules) (W : Submodule ℂ (GlobalSections X b F)) :
    ModuleCat.of ℂ W ⟶ GlobalSections X b F :=
  ModuleCat.ofHom (X := ModuleCat.of ℂ W) (Y := GlobalSections X b F) W.subtype

/-- [source] CLS2011 [locator] Proposition 6.0.24, evaluation s tensor h maps to h*s.
[relation] the actual sheaf morphism adjoint to the inclusion of the global-section subspace.
[status] construction [scope] no basis or unrelated epimorphism is supplied. -/
def evaluation (F : X.Modules) (W : Submodule ℂ (GlobalSections X b F)) :
    linearSystemSheaf X b F W ⟶ F :=
  ((extensionAdjunction X b).homEquiv (ModuleCat.of ℂ W) F).symm
    (linearSystemInclusion X b F W)

/-- [source] CLS2011; Mathlib401d [locator] Proposition 6.0.24; inverse law of the adjunction hom-equivalence.
[relation] the constructed evaluation corresponds exactly to inclusion of W into global sections.
[status] proved [scope] verifies the specified morphism rather than postulating one. -/
theorem evaluation_corresponds (F : X.Modules) (W : Submodule ℂ (GlobalSections X b F)) :
    (extensionAdjunction X b).homEquiv (ModuleCat.of ℂ W) F (evaluation X b F W) =
      linearSystemInclusion X b F W :=
  ((extensionAdjunction X b).homEquiv (ModuleCat.of ℂ W) F).apply_symm_apply _

/-- [source] CLS2011 [locator] Definition 6.0.23.
[relation] some section of the specified subspace has nonzero actual fiber value at each point.
[status] definition [scope] the pointwise choice of section may vary with the point. -/
def NoBasepoints (F : X.Modules) (W : Submodule ℂ (GlobalSections X b F)) : Prop :=
  ∀ x : X, ∃ s : W,
    fiberValue X F ⊤ x (by simp) (globalSectionEquiv X b F s.val) ≠ 0

/-- [source] CLS2011 [locator] Proposition 6.0.24.
[relation] a linear system is basepoint free iff its actual evaluation sheaf map is epimorphic.
[status] statement; unproved [scope] the sheaf is locally free of rank one, and the source is the genuine scalar extension of W. -/
def evaluationSurjectiveStatement (F : X.Modules)
    (W : Submodule ℂ (GlobalSections X b F)) : Prop :=
  SheafFoundations.Invertible X F →
    (NoBasepoints X b F W ↔ Epi (evaluation X b F W))

/-- [source] CLS2011 [locator] Corollary 6.0.25(a),(b).
[relation] generation of every stalk by global sections iff the complete linear system has no basepoint.
[status] statement; unproved [scope] the general invertible-sheaf form contains the Cartier-sheaf case; the divisor-zero-locus clause is separate. -/
def globalGenerationStatement (F : X.Modules) : Prop :=
  SheafFoundations.Invertible X F →
    (SheafFoundations.GeneratedByGlobals X F ↔ NoBasepoints X b F ⊤)

end Toric.FullBook.LineBundleSections
