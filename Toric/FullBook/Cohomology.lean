module

public import Toric.PrzyjalkowskiSheafCohomologyStatements
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators

/-!
# Actual cohomological objects used by CLS Chapter 9

Sheaf cohomology is the existing derived-global-sections construction.
The Cech model is the unnormalized Cech nerve (all tuples). The book uses
increasing tuples; this standard change of model is explicitly recorded,
and no claim of literal equality of cochain groups is made.

Local cohomology below uses Mathlib's colimit-of-Ext definition. A comparison
with the derived torsion functor is an outstanding external theorem, not a
new axiom and not a silently installed equality.
-/

@[expose] public noncomputable section

namespace Toric.FullBook.Cohomology

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open PrzyjalkowskiSheafCohomologyStatements

universe u
variable {X Y : Scheme.{u}}

/-- [source] CLS2011 [locator] §9.0, sheaves of abelian groups.
[status] definition [scope] forget the scalar action, retaining actual restriction maps. -/
def underlyingAbelianPresheaf (F : X.Modules) : X.Opensᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).obj F.val

/-- [source] CLS2011 [locator] Definitions 9.0.1 and 9.0.2.
[status] definition [scope] unnormalized Cech complex; products of opens are their
intersections. For finite covers, the finite products of groups are also direct sums. -/
def cechComplex {r : ℕ} (U : Fin r → X.Opens) (F : X.Modules) :
    CochainComplex AddCommGrpCat.{u} ℕ :=
  (cechComplexFunctor U).obj (underlyingAbelianPresheaf F)

/-- [source] CLS2011 [locator] Definition 9.0.2.
[status] definition [scope] homology of the actual alternating-coface-map complex. -/
def cechCohomology {r : ℕ} (U : Fin r → X.Opens) (F : X.Modules) (p : ℕ) :
    AddCommGrpCat.{u} := (cechComplex U F).homology p

/-- [source] CLS2011 [locator] §9.0, open cover.
[status] definition [scope] covers every point of the actual underlying scheme. -/
def IsCover {r : ℕ} (U : Fin r → X.Opens) : Prop :=
  ∀ x : X, ∃ i : Fin r, x ∈ U i

/-- [source] CLS2011 [locator] Theorem 9.0.3.
[status] statement [scope] actual derived sheaf cohomology; quasi-coherence is explicit. -/
def affineVanishingStatement {k : Type u} [Field k]
    (s : X ⟶ Spec (.of k)) (F : X.Modules) : Prop :=
  IsAffine X → F.IsQuasicoherent →
    ∀ p : ℕ, 0 < p → Subsingleton (sheafCohomology s F p)

/-- [source] CLS2011 [locator] Theorem 9.0.4.
[status] statement [scope] finite affine cover and separated base morphism; the
Cech side is the unnormalized model, and the scalar action is forgotten only
for the displayed abelian-group comparison. -/
def affineCechComparisonStatement {k : Type u} [Field k]
    (s : X ⟶ Spec (.of k)) {r : ℕ} (U : Fin r → X.Opens) (F : X.Modules) : Prop :=
  IsSeparated s → IsCover U → (∀ i, IsAffineOpen (U i)) → F.IsQuasicoherent →
    ∀ p : ℕ, Nonempty (cechCohomology U F p ≅
      (forget₂ (ModuleCat.{u} k) AddCommGrpCat).obj (sheafCohomology s F p))

/-- [source] CLS2011 [locator] §9.0, higher direct images R^p f_*.
[status] definition [scope] actual right-derived pushforward of module sheaves. -/
def higherDirectImage (f : X ⟶ Y) (F : X.Modules) (p : ℕ) : Y.Modules :=
  ((Scheme.Modules.pushforward f).rightDerived p).obj F

/-- [source] CLS2011 [locator] Proposition 9.0.7(a).
[status] statement [scope] morphisms of finite type separated schemes over a field
supply the usual noetherian/quasi-compact hypotheses. -/
def higherDirectImageQuasicoherentStatement {k : Type u} [Field k]
    (sY : Y ⟶ Spec (.of k)) (f : X ⟶ Y) (F : X.Modules) : Prop :=
  IsSeparated sY → LocallyOfFiniteType sY → QuasiCompact sY →
    LocallyOfFiniteType (f ≫ sY) → QuasiCompact (f ≫ sY) → F.IsQuasicoherent →
    ∀ p : ℕ, (higherDirectImage f F p).IsQuasicoherent

/-- [source] CLS2011 [locator] Proposition 9.0.8.
[status] statement [scope] vanishing of the actual higher direct image sheaves
is a hypothesis, not replaced by vanishing of supplied vector spaces. -/
def lerayCollapseStatement {k : Type u} [Field k]
    (sY : Y ⟶ Spec (.of k)) (f : X ⟶ Y) (F : X.Modules) : Prop :=
  (∀ q : ℕ, 0 < q → IsZero (higherDirectImage f F q)) →
    ∀ p : ℕ, Nonempty
      (sheafCohomology sY ((Scheme.Modules.pushforward f).obj F) p ≅
        sheafCohomology (f ≫ sY) F p)

/-- [source] StacksProject [locator] coherent cohomology finiteness (tag 02O3).
[status] statement [scope] proper over a field is noetherian; finite-type
quasi-coherent sheaves are coherent in this setting. -/
def properCohomologyFiniteStatement {k : Type u} [Field k]
    (s : X ⟶ Spec (.of k)) (F : X.Modules) : Prop :=
  IsProper s → F.IsQuasicoherent → F.IsFiniteType →
    ∀ p : ℕ, Module.Finite k (sheafCohomology s F p)

section Local
variable {R : Type u} [CommRing R]

/-- [source] CLS2011 [locator] §9.5, local cohomology; Theorem 9.5.4.
[status] definition [scope] Mathlib's actual colimit-of-Ext local cohomology module. -/
abbrev localCohomologyModule (I : Ideal R) (M : ModuleCat.{u} R) (p : ℕ) :
    ModuleCat.{u} R := (_root_.localCohomology I p).obj M

/-- [source] CLS2011 [locator] §9.5, I-torsion elements Γ_I(M).
[status] definition [scope] annihilation by an entire ideal power, not by a
single arbitrarily chosen element. -/
def IsTorsionElement (I : Ideal R) (M : ModuleCat.{u} R) (m : M) : Prop :=
  ∃ k : ℕ, ∀ a ∈ I ^ k, a • m = 0

/-- [source] CLS2011 [locator] Theorem 9.5.4, directed system R/I^k.
[status] definition [scope] reuses the actual ideal-power functor, including all transition maps. -/
abbrev idealPowerDiagram (I : Ideal R) := _root_.localCohomology.idealPowersDiagram I

/-- [source] CLS2011 [locator] §9.5, I^[k] preceding Theorem 9.5.5.
[status] definition [scope] powers of a specified finite generating family. -/
def generatorPowerIdeal {r : ℕ} (f : Fin r → R) (k : ℕ) : Ideal R :=
  Ideal.span (Set.range fun i => f i ^ k)

/-- [source] CLS2011 [locator] Theorem 9.5.5, cofinality of powers.
[status] statement [scope] specifies both containment directions for the two
families of actual ideals; positivity avoids I^[0]=(1). -/
def generatorPowersCofinalStatement {r : ℕ} (f : Fin r → R) : Prop :=
  ∀ k : ℕ, 0 < k →
    generatorPowerIdeal f k ≤ (Ideal.span (Set.range f)) ^ k ∧
      ∃ l : ℕ, (Ideal.span (Set.range f)) ^ l ≤ generatorPowerIdeal f k

/-- [source] StacksProject; Mathlib401d [locator] local cohomology depends only
on the radical; Mathlib/Algebra/Homology/LocalCohomology.lean.
[status] statement [scope] Noetherian coefficient ring, actual local
cohomology functors, every module and degree. Noetherianness is needed to
obtain uniform power containment from equality of radicals. -/
def radicalInvarianceStatement (I J : Ideal R) : Prop :=
  IsNoetherianRing R → I.radical = J.radical → ∀ p : ℕ,
    Nonempty (_root_.localCohomology I p ≅ _root_.localCohomology J p)

end Local
end Toric.FullBook.Cohomology
