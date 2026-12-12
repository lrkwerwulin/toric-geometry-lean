module

public import Toric.FullBook.InternalHomCore
public import Toric.FullBook.ExternalAlgebra
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Coherent, dual, reflexive and Cohen--Macaulay sheaves

The internal Hom uses the actual slice-site construction and its gluing
proofs ported in `InternalHomCore`. Reflexivity is tested on the canonical
module evaluation maps on every affine open, in the noetherian coherent
setting. This is not a condition asserting an arbitrary isomorphism with
an arbitrarily supplied double-dual object.
-/

@[expose] public noncomputable section
namespace Toric.FullBook.CoherentSheaves

open CategoryTheory AlgebraicGeometry TopologicalSpace
open InternalHomCore
open scoped TensorProduct

universe u
variable (X : Scheme.{u})

/-- [source] Stacks01BU; CLS2011 [locator] §6.0 and §8.0, coherent module sheaves.
[status] definition [scope] on a locally noetherian scheme, finite-type
quasi-coherent modules are coherent. -/
def IsCoherent (F : X.Modules) : Prop :=
  IsLocallyNoetherian X ∧ F.IsQuasicoherent ∧ F.IsFiniteType

/-- [source] Stacks01CR; CLS2011 [locator] §6.0, line bundles.
[status] definition [scope] the affine-local rank-one definition from the
downloaded Toric.PrzyjalkowskiLineBundleStatements source: actual local
isomorphisms to the structure module. No divisor comparison is assumed. -/
def IsLineBundle (F : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)

/-- [source] Stacks033H; CLS2011 [locator] §8.0, normal varieties.
[status] definition [scope] each actual local ring is an integrally closed
domain. Local noetherianness is supplied by coherence in the uses below. -/
def IsNormalScheme : Prop :=
  ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

/-- [source] Stacks04TT; CLS2011 [locator] §8.0, sheaf Hom.
[status] definition [scope] local module morphisms on the slice site, with the
actual restriction maps and proved gluing law. -/
def homSheaf (F G : X.Modules) : X.Modules where
  val := internalHom X.presheaf F.val G.val
  isSheaf := internalHom_isSheaf X.presheaf F.val G.val G.isSheaf

/-- [source] Stacks04TT; CLS2011 [locator] §8.0, F dual.
[status] definition [scope] Hom over the actual structure sheaf. -/
def dualSheaf (F : X.Modules) : X.Modules :=
  homSheaf X F (SheafOfModules.unit X.ringCatSheaf)

/-- [source] CLS2011 [locator] Proposition 8.0.1(a), reflexive hull.
[status] definition [scope] iterated actual sheaf dual, not an input parameter. -/
def reflexiveHull (F : X.Modules) : X.Modules := dualSheaf X (dualSheaf X F)

/-- [source] Stacks0AVT; CLS2011 [locator] §8.0, reflexive coherent sheaves.
[status] definition [scope] affine-local canonical evaluation criterion; each
affine section module is reflexive over that affine coordinate ring. -/
def IsReflexive (F : X.Modules) : Prop :=
  IsCoherent X F ∧ ∀ U : X.affineOpens,
    Module.IsReflexive Γ(X, U.val) Γ(F, U.val)

/-- [source] Stacks01AM; CLS2011 [locator] §8.0, actual stalk module.
[status] definition [scope] filtered colimit of the given module sheaf, with
the canonical module structure over the actual local ring. -/
abbrev stalk (F : X.Modules) (x : X) := TopCat.Presheaf.stalk F.val.presheaf x

/-- Canonical scalar action induced by the filtered colimits of the ring
and module presheaves. This names Mathlib's existing construction explicitly
because instance search does not recover the commutative ring presheaf from
the underlying `RingCat` presheaf of a scheme module. -/
noncomputable instance stalkModule (F : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) (stalk X F x) :=
  _root_.PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) F.val x

/-- [source] Stacks0AVT; CLS2011 [locator] Definition 8.0.2.
[status] definition [scope] dimension at the generic point after scalar extension
to the actual function field. The conventional rank assertion requires coherence. -/
def genericRank [IsIntegral X] (F : X.Modules) : ℕ :=
  Module.finrank X.functionField
    (X.functionField ⊗[X.presheaf.stalk (genericPoint X)] stalk X F (genericPoint X))

/-- [source] Stacks00N3, Stacks02IO; CLS2011 [locator] §9.2, Cohen--Macaulay sheaves.
[status] definition [scope] finite coherent stalks are tested using the actual
local-ring depth and dimension of their support. Zero stalks are allowed. -/
def IsCohenMacaulay (F : X.Modules) : Prop :=
  IsCoherent X F ∧ ∀ x : X,
    Subsingleton (stalk X F x) ∨
      (ExternalAlgebra.depth (X.presheaf.stalk x) (stalk X F x)
        (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) : WithBot ℕ∞) =
        Module.supportDim (X.presheaf.stalk x) (stalk X F x)

/-- [source] Stacks00NF; CLS2011 [locator] Theorem 9.2.12, MCM sheaves.
[status] definition [scope] maximal depth is the dimension of the local ring,
not the possibly smaller support dimension. The zero sheaf is included explicitly. -/
def IsMaximalCohenMacaulay (F : X.Modules) : Prop :=
  IsCoherent X F ∧ ∀ x : X,
    Subsingleton (stalk X F x) ∨
      (ExternalAlgebra.depth (X.presheaf.stalk x) (stalk X F x)
        (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) : WithBot ℕ∞) =
        ringKrullDim (X.presheaf.stalk x)

/-- [source] Stacks02IO; CLS2011 [locator] Theorem 9.2.9.
[status] definition [scope] all actual local rings, not an opaque scheme predicate. -/
def IsCohenMacaulayScheme : Prop :=
  IsLocallyNoetherian X ∧ ∀ x : X,
    (ExternalAlgebra.depth (X.presheaf.stalk x) (X.presheaf.stalk x)
      (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) : WithBot ℕ∞) =
        ringKrullDim (X.presheaf.stalk x)

/-- [source] CLS2011 [locator] Proposition 8.0.1(a).
[status] statement [scope] normal locally noetherian schemes, using the
constructed dual sheaf and the actual affine-local evaluation criterion. -/
def dualReflexiveStatement (F : X.Modules) : Prop :=
  IsNormalScheme X → IsCoherent X F → IsReflexive X (dualSheaf X F)

/-- [source] CLS2011 [locator] Proposition 8.0.1(a).
[status] statement [scope] double dual is constructed by two sheaf-Hom operations. -/
def hullReflexiveStatement (F : X.Modules) : Prop :=
  IsNormalScheme X → IsCoherent X F → IsReflexive X (reflexiveHull X F)

/-- [source] CLS2011 [locator] Proposition 8.0.3.
[status] statement [scope] smooth integral variety over a field (including
the book's complex case); rank is the actual
generic rank and line bundle means the existing local rank-one condition. -/
def rankOneReflexiveIffLineBundleStatement {k : Type u} [Field k] [IsIntegral X]
    (s : X ⟶ Spec (CommRingCat.of k)) (F : X.Modules) : Prop :=
  Smooth s → IsCoherent X F → genericRank X F = 1 →
    (IsReflexive X F ↔ IsLineBundle X F)

end Toric.FullBook.CoherentSheaves
