module

public import Toric.FullBook.OrderedCechComplex
public import Toric.FullBook.Cohomology

/-!
# Naturality of the ordered Cech construction

The book's increasing-index complex is functorial in the actual sheaf.
The comparison target for 9.0.4 is a natural isomorphism on the full
subcategory of quasi-coherent modules, rather than a separate arbitrary
group isomorphism chosen for each object.
-/

@[expose] public noncomputable section
namespace Toric.FullBook.OrderedCechFunctor

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite OrderedCech
open scoped BigOperators
universe u
variable {X : Scheme.{u}} {r : ℕ} (U : Fin r → X.Opens)

/-- [source] CLS2011 [locator] Definitions 9.0.1--9.0.2, functoriality.
[status] definition [scope] apply an actual sheaf morphism to every section. -/
def cochainMap {F G : X.Modules} (g : F ⟶ G) (p : ℕ) :
    cochains U F p →+ cochains U G p where
  toFun a I := g.app (intersection U I) (a I)
  map_zero' := by funext I; exact map_zero _
  map_add' a b := by funext I; exact map_add _ _ _

/-- [source] CLS2011 [locator] Definition 9.0.2, naturality of d.
[status] proved [scope] actual morphisms of sheaves commute with the
alternating restriction differentials. -/
theorem cochainMap_comm {F G : X.Modules} (g : F ⟶ G) (p : ℕ) (a : cochains U F p) :
    OrderedCech.differential U G p (cochainMap U g p a) =
      cochainMap U g (p + 1) (OrderedCech.differential U F p a) := by
  funext J
  change (∑ k : Fin (p + 2), (-1 : ℤ) ^ k.val •
    G.presheaf.map (homOfLE (intersection_le_omit U J k)).op
      (g.app (intersection U (deleteIndex J k)) (a (deleteIndex J k)))) =
    g.app (intersection U J) (∑ k : Fin (p + 2), (-1 : ℤ) ^ k.val •
      F.presheaf.map (homOfLE (intersection_le_omit U J k)).op (a (deleteIndex J k)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul]
  congr 1
  exact (congrArg (fun t => t (a (deleteIndex J k)))
    (g.mapPresheaf.naturality (homOfLE (intersection_le_omit U J k)).op)).symm

/-- [source] CLS2011 [locator] Definition 9.0.2, induced cochain maps.
[status] proved construction [scope] all commutative squares are verified. -/
def complexMap {F G : X.Modules} (g : F ⟶ G) :
    OrderedCechComplex.complex U F ⟶ OrderedCechComplex.complex U G where
  f p := AddCommGrpCat.ofHom (cochainMap U g p)
  comm' p q hpq := by
    obtain rfl : p + 1 = q := hpq
    simp only [OrderedCechComplex.complex, AlternatingCofaces.complex, CochainComplex.of_d]
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    change AlternatingCofaces.differential (OrderedCechComplex.cofaceSystem U G) p
      (cochainMap U g p a) = cochainMap U g (p + 1)
        (AlternatingCofaces.differential (OrderedCechComplex.cofaceSystem U F) p a)
    rw [OrderedCechComplex.differential_apply, OrderedCechComplex.differential_apply]
    exact cochainMap_comm U g p a

/-- [source] CLS2011 [locator] Theorem 9.0.4, ordered Cech functor.
[status] proved construction [scope] objects, maps, identity and composition
are constructed for the literal increasing-index cochain model. -/
def complexFunctor : X.Modules ⥤ CochainComplex AddCommGrpCat.{u} ℕ where
  obj F := OrderedCechComplex.complex U F
  map g := complexMap U g
  map_id F := by
    apply HomologicalComplex.Hom.ext
    funext p
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    funext I
    rfl
  map_comp g h := by
    apply HomologicalComplex.Hom.ext
    funext p
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    funext I
    rfl

/-- [source] CLS2011 [locator] Definition 9.0.2; Theorem 9.0.4.
[status] definition [scope] actual ordered Cech cohomology as a functor of sheaves. -/
def cohomologyFunctor (p : ℕ) : X.Modules ⥤ AddCommGrpCat.{u} :=
  complexFunctor U ⋙ HomologicalComplex.homologyFunctor _ _ p

/-- [source] CLS2011 [locator] §9.0, global sections as abelian groups.
[status] definition [scope] actual evaluation of the underlying sheaf at X. -/
def globalSectionsFunctor : X.Modules ⥤ AddCommGrpCat.{u} :=
  Scheme.Modules.toPresheaf X ⋙ (evaluation _ _).obj (op ⊤)

/-- [source] CLS2011 [locator] after Definition 9.0.2.
[status] statement [scope] for an actual cover, zeroth ordered Cech
cohomology and global sections are naturally isomorphic. -/
def zeroComparisonStatement : Prop :=
  Cohomology.IsCover U → Nonempty (globalSectionsFunctor ≅ cohomologyFunctor U 0)

/-- [source] CLS2011 [locator] Theorem 9.0.4, quasi-coherent input category.
[status] definition [scope] full subcategory of actual quasi-coherent module sheaves. -/
abbrev QuasicoherentModules (X : Scheme.{u}) :=
  ObjectProperty.FullSubcategory (fun F : X.Modules => F.IsQuasicoherent)

def quasicoherentInclusion : QuasicoherentModules X ⥤ X.Modules :=
  ObjectProperty.ι _

/-- [source] CLS2011 [locator] §9.0, actual sheaf cohomology functor.
[status] definition [scope] retains the base-field module before forgetting
to abelian groups for the comparison with the ordered complex. -/
def sheafCohomologyFunctor {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) (p : ℕ) :
    X.Modules ⥤ AddCommGrpCat.{u} :=
  letI : (moduleSpecΓFunctor (R := .of k)).Additive :=
    ⟨by intro M N g h; ext x; rfl⟩
  ((Scheme.Modules.pushforward s) ⋙ moduleSpecΓFunctor).rightDerived p ⋙
    forget₂ (ModuleCat.{u} k) AddCommGrpCat

/-- [source] CLS2011 [locator] Theorem 9.0.4.
[status] statement [scope] natural isomorphism of the actual ordered Cech
and derived cohomology functors on quasi-coherent modules, over a separated
scheme with a finite affine cover. This is an abelian-group formulation. -/
def affineComparisonStatement {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) : Prop :=
  IsSeparated s → Cohomology.IsCover U → (∀ i, IsAffineOpen (U i)) →
    ∀ p : ℕ, Nonempty
      (quasicoherentInclusion ⋙ cohomologyFunctor U p ≅
        quasicoherentInclusion ⋙ sheafCohomologyFunctor s p)

/-- [source] CLS2011 [locator] Definitions 9.0.1--9.0.2, alternative model comparison.
[status] statement [scope] separates the actual all-tuple model in Mathlib
from the ordered model; their homology isomorphism is not silently assumed. -/
def unnormalizedComparisonStatement (F : X.Modules) : Prop :=
  ∀ p : ℕ, Nonempty (OrderedCechComplex.cohomology U F p ≅ Cohomology.cechCohomology U F p)

end Toric.FullBook.OrderedCechFunctor
