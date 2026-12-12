module
public import Toric.PrzyjalkowskiStableMapStatements
public import Toric.GlobalDifferentialStatements
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Actual families and the category of stable maps

This file constructs actual families with scheme total space, their cartesian
morphisms, the category over complex schemes, base change, evaluation functors,
and the pulled-back relative cotangent module at each marking. Geometric-fibre
conditions use all algebraically closed field-valued points and actual curve
cohomology, completed local rings and marked-map automorphisms.

The category of all families of curves may require algebraic-space total spaces
(Stacks 0D4Z). The present scheme-total-space version is an explicit restriction;
for stable maps into a projective target, the relative projectivity comparison
is a remaining theorem obligation. A fibre class beta, fppf descent, a DM atlas,
a Chow theory for that stack, its virtual fundamental class and degree pairing
are not replaced by arbitrary certificates or lists of numbers here.

The cartesian-family design is adapted from AxiomMath/Stacks f56a316,
Quot/CurveFamilies.lean; the fibre-in-groupoids predicate is adapted from the
same commit's StacksCore/CategoryTheory/FiberedInGroupoids.lean (Apache-2.0).
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace Toric.PrzyjalkowskiStableMapFamilyStatements
open PrzyjalkowskiStableMapStatements PrzyjalkowskiSheafCohomologyStatements

/-- The scalar map from a field into actual global sections.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; Fulton--Pandharipande Section 1.1; Stacks 0D4Z and 0E6T
[relation] relative_geometric_construction
[status] definition
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
def fieldGlobalScalarMap {k : Type} [Field k] {C : Scheme.{0}}
    (s : C ⟶ Spec (CommRingCat.of k)) : k →+* Γ(C,⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ s.appTop).hom

/-- The scalar map into the actual local ring.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; Fulton--Pandharipande Section 1.1; Stacks 0D4Z and 0E6T
[relation] relative_geometric_construction
[status] definition
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
def fieldStalkScalarMap {k : Type} [Field k] {C : Scheme.{0}}
    (s : C ⟶ Spec (CommRingCat.of k)) (x : C) : k →+* C.presheaf.stalk x :=
  (C.presheaf.germ ⊤ x (by trivial)).hom.comp (fieldGlobalScalarMap s)

/-- The actual split nodal complete algebra over the geometric residue field.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Stacks 0C46; AxiomMath/Stacks Curves/IsNode.lean
[relation] relative_geometric_construction
[status] definition
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
abbrev FieldSplitNodeRing (k : Type) [Field k] :=
  MvPowerSeries (Fin 2) k ⧸ (Ideal.span
    {MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2)} :
      Ideal (MvPowerSeries (Fin 2) k))

/-- A split node is an algebra isomorphism of completed local rings over k.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Stacks 0C46; AxiomMath/Stacks Curves/IsNode.lean
[relation] relative_geometric_construction
[status] definition
[scope] Used over algebraically closed geometric residue fields, so all nodes split; no algebraic closure is omitted from a non-geometric fibre.
-/
def IsFieldSplitNode {k : Type} [Field k] {C : Scheme.{0}}
    (s : C ⟶ Spec (CommRingCat.of k)) (x : C) : Prop :=
  letI : Algebra k (C.presheaf.stalk x) := (fieldStalkScalarMap s x).toAlgebra
  Nonempty (CompletedLocalRing C x ≃ₐ[k] FieldSplitNodeRing k)

/-- The actual genus-zero prestable geometric curve predicate.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; Fulton--Pandharipande Section 1.1; Stacks 0D4Z and 0E6T
[relation] relative_geometric_construction
[status] definition
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
def IsGeometricGenusZeroCurve {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}}
    (s : C ⟶ Spec (CommRingCat.of k)) : Prop :=
  IsProper s ∧ IsReduced C ∧ ConnectedSpace C ∧
    topologicalKrullDim C = 1 ∧ LocallyOfFinitePresentation s ∧
    Function.Bijective (fieldGlobalScalarMap s) ∧
    Subsingleton (structureModuleCohomology s 1) ∧
    ∀ x : C, IsClosed ({x} : Set C) →
      (s.stalkMap x).hom.FormallySmooth ∨ IsFieldSplitNode s x

/-- An actual marked map over a varying complex base.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; Fulton--Pandharipande Section 1.1; Stacks 0D4Z and 0E6T
[relation] relative_geometric_construction
[status] definition
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
structure MarkedMapFamily {X : Scheme.{0}} (sX : X ⟶ complexBase) (n : ℕ) where
  base : Scheme.{0}
  baseStructure : base ⟶ complexBase
  curve : Scheme.{0}
  projection : curve ⟶ base
  mark : Fin n → (base ⟶ curve)
  mark_section : ∀ i, mark i ≫ projection = 𝟙 base
  map : curve ⟶ X
  map_over : map ≫ sX = projection ≫ baseStructure

/-- The actual base change of a marked map family.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Fulton--Pandharipande Section 1.1; AxiomMath/Stacks Stacks/ModuliEllipticCurves.PointedFamily.pullback
[relation] external_formal_construction_generalization
[status] definition
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
def baseChangeFamily {X : Scheme.{0}} {sX : X ⟶ complexBase} {n : ℕ}
    (F : MarkedMapFamily sX n) {T : Scheme.{0}} (a : T ⟶ F.base) : MarkedMapFamily sX n where
  base := T
  baseStructure := a ≫ F.baseStructure
  curve := pullback F.projection a
  projection := pullback.snd F.projection a
  mark i := pullback.lift (a ≫ F.mark i) (𝟙 T) (by simp [F.mark_section i])
  mark_section i := pullback.lift_snd _ _ _
  map := pullback.fst F.projection a ≫ F.map
  map_over := by rw [Category.assoc, F.map_over, ← Category.assoc, pullback.condition, Category.assoc]

/-- The actual geometric fibre curve.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; Fulton--Pandharipande Section 1.1; Stacks 0D4Z and 0E6T
[relation] relative_geometric_construction
[status] definition
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
abbrev geometricFiber {X : Scheme.{0}} {sX : X ⟶ complexBase} {n : ℕ}
    (F : MarkedMapFamily sX n) {k : Type} [Field k]
    (a : Spec (CommRingCat.of k) ⟶ F.base) : Scheme.{0} :=
  pullback F.projection a

/-- The actual geometric fibre structural morphism.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; Fulton--Pandharipande Section 1.1; Stacks 0D4Z and 0E6T
[relation] relative_geometric_construction
[status] definition
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
def geometricFiberStructure {X : Scheme.{0}} {sX : X ⟶ complexBase} {n : ℕ}
    (F : MarkedMapFamily sX n) {k : Type} [Field k]
    (a : Spec (CommRingCat.of k) ⟶ F.base) : geometricFiber F a ⟶ Spec (CommRingCat.of k) :=
  pullback.snd F.projection a

/-- An actual geometric fibre marking.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; Fulton--Pandharipande Section 1.1; Stacks 0D4Z and 0E6T
[relation] relative_geometric_construction
[status] definition
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
def geometricFiberMark {X : Scheme.{0}} {sX : X ⟶ complexBase} {n : ℕ}
    (F : MarkedMapFamily sX n) {k : Type} [Field k]
    (a : Spec (CommRingCat.of k) ⟶ F.base) (i : Fin n) :
    Spec (CommRingCat.of k) ⟶ geometricFiber F a :=
  (baseChangeFamily F a).mark i

/-- The map from the actual geometric fibre into the target.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; Fulton--Pandharipande Section 1.1; Stacks 0D4Z and 0E6T
[relation] relative_geometric_construction
[status] definition
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
def geometricFiberMap {X : Scheme.{0}} {sX : X ⟶ complexBase} {n : ℕ}
    (F : MarkedMapFamily sX n) {k : Type} [Field k]
    (a : Spec (CommRingCat.of k) ⟶ F.base) : geometricFiber F a ⟶ X :=
  pullback.fst F.projection a ≫ F.map

/-- Actual automorphisms of the geometric fibre map preserve the field and every marking.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; Fulton--Pandharipande Section 1.1; Stacks 0D4Z and 0E6T
[relation] relative_geometric_construction
[status] definition
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
abbrev GeometricFiberAutomorphisms {X : Scheme.{0}} {sX : X ⟶ complexBase} {n : ℕ}
    (F : MarkedMapFamily sX n) {k : Type} [Field k]
    (a : Spec (CommRingCat.of k) ⟶ F.base) :=
  {e : geometricFiber F a ≅ geometricFiber F a //
    e.hom ≫ geometricFiberStructure F a = geometricFiberStructure F a ∧
    e.hom ≫ geometricFiberMap F a = geometricFiberMap F a ∧
    ∀ i, geometricFiberMark F a i ≫ e.hom = geometricFiberMark F a i}

/-- The full geometric-fibre stability predicate.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; Fulton--Pandharipande Section 1.1; Stacks 0D4Z and 0E6T
[relation] relative_geometric_construction
[status] definition
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
def IsStableGeometricFiber {X : Scheme.{0}} {sX : X ⟶ complexBase} {n : ℕ}
    (F : MarkedMapFamily sX n) {k : Type} [Field k] [IsAlgClosed k]
    (a : Spec (CommRingCat.of k) ⟶ F.base) : Prop :=
  IsGeometricGenusZeroCurve (geometricFiberStructure F a) ∧
    Function.Injective (fun i => geometricFiberMark F a i (IsLocalRing.closedPoint k)) ∧
    (∀ i, ((geometricFiberStructure F a).stalkMap
      (geometricFiberMark F a i (IsLocalRing.closedPoint k))).hom.FormallySmooth) ∧
    Finite (GeometricFiberAutomorphisms F a)

/-- A family of genus-zero stable maps, without a fixed curve class beta.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; Fulton--Pandharipande Section 1.1; Stacks 0D4Z and 0E6T
[relation] relative_geometric_construction
[status] definition
[scope] This is the actual stable-map family condition in the scheme-total-space presentation, before imposing homology degree beta. Every geometric fibre is tested.
-/
def IsStableMapFamily {X : Scheme.{0}} {sX : X ⟶ complexBase} {n : ℕ}
    (F : MarkedMapFamily sX n) : Prop :=
  IsProper F.projection ∧ Flat F.projection ∧ LocallyOfFinitePresentation F.projection ∧
    (∀ b : F.base, Function.Injective (fun i => F.mark i b)) ∧
    (∀ i b, (F.projection.stalkMap (F.mark i b)).hom.FormallySmooth) ∧
    ∀ (k : Type) [Field k] [IsAlgClosed k] (a : Spec (CommRingCat.of k) ⟶ F.base),
      IsStableGeometricFiber F a

/-- A cartesian morphism between marked map families.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Fulton--Pandharipande Section 1.1; AxiomMath/Stacks Quot/CurveFamilies.Hom
[relation] external_formal_definition_generalization
[status] definition
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
@[ext] structure FamilyHom {X : Scheme.{0}} {sX : X ⟶ complexBase} {n : ℕ}
    (F G : MarkedMapFamily sX n) where
  baseMap : F.base ⟶ G.base
  base_over : baseMap ≫ G.baseStructure = F.baseStructure
  totalMap : F.curve ⟶ G.curve
  cartesian : IsPullback totalMap F.projection G.projection baseMap
  marks : ∀ i, F.mark i ≫ totalMap = baseMap ≫ G.mark i
  target : totalMap ≫ G.map = F.map

/-- Cartesian marked families form an actual category.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] AxiomMath/Stacks Quot/CurveFamilies.instCategory
[relation] external_formal_construction_generalization
[status] proved construction
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
instance markedFamilyCategory {X : Scheme.{0}} (sX : X ⟶ complexBase) (n : ℕ) :
    Category (MarkedMapFamily sX n) where
  Hom := FamilyHom
  id F := ⟨𝟙 F.base, by simp, 𝟙 F.curve, IsPullback.id_horiz F.projection,
    by intro i; simp, by simp⟩
  comp f g :=
    { baseMap := f.baseMap ≫ g.baseMap
      base_over := by simp [Category.assoc, g.base_over, f.base_over]
      totalMap := f.totalMap ≫ g.totalMap
      cartesian := f.cartesian.paste_horiz g.cartesian
      marks i := by rw [← Category.assoc, f.marks i, Category.assoc, g.marks i, ← Category.assoc]
      target := by simp [Category.assoc, g.target, f.target] }
  id_comp := by intros; ext <;> simp
  comp_id := by intros; ext <;> simp
  assoc := by intros; ext <;> simp [Category.assoc]

/-- The actual projection of the family category to complex base schemes.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; Fulton--Pandharipande Section 1.1; Stacks 0D4Z and 0E6T
[relation] relative_geometric_construction
[status] definition
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
def familyProjection {X : Scheme.{0}} (sX : X ⟶ complexBase) (n : ℕ) :
    MarkedMapFamily sX n ⥤ Over complexBase where
  obj F := Over.mk F.baseStructure
  map f := Over.homMk f.baseMap f.base_over
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The actual stable-family full subcategory.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; Fulton--Pandharipande Section 1.1; Stacks 0D4Z and 0E6T
[relation] relative_geometric_construction
[status] definition
[scope] Objects are actual families satisfying geometric conditions. This full subcategory has not been claimed to be an algebraic stack.
-/
abbrev StableFamilies {X : Scheme.{0}} (sX : X ⟶ complexBase) (n : ℕ) :=
  ObjectProperty.FullSubcategory (IsStableMapFamily (sX := sX) (n := n))

/-- The actual projection of stable families to their complex base schemes.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; Fulton--Pandharipande Section 1.1; Stacks 0D4Z and 0E6T
[relation] relative_geometric_construction
[status] definition
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
def stableFamilyProjection {X : Scheme.{0}} (sX : X ⟶ complexBase) (n : ℕ) :
    StableFamilies sX n ⥤ Over complexBase :=
  ObjectProperty.ι (IsStableMapFamily (sX := sX) (n := n)) ⋙ familyProjection sX n

/-- The literal fibre-in-groupoids condition on a functor.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Stacks Definition 4.35.1 (003S); AxiomMath/Stacks StacksCore/CategoryTheory/FiberedInGroupoids.lean
[relation] external_formal_definition_adaptation
[status] definition
[scope] Both existence of cartesian lifts and unique fill-ins are stated explicitly for the actual functor; the predicate does not supply any geometric objects.
-/
structure IsFiberedInGroupoids {A B : Type*} [Category A] [Category B]
    (p : A ⥤ B) : Prop where
  exists_lift : ∀ {V U : B} (f : V ⟶ U) (x : A), p.obj x = U →
    ∃ (y : A) (φ : y ⟶ x), p.IsHomLift f φ
  unique_lift : ∀ {x y z : A} (φ : y ⟶ x) (ψ : z ⟶ x)
    (f : p.obj z ⟶ p.obj y), f ≫ p.map φ = p.map ψ →
    ∃! χ : z ⟶ y, p.map χ = f ∧ χ ≫ φ = ψ

/-- The stable-family category is fibred in groupoids.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; Fulton--Pandharipande Section 1.1; Stacks 0D4Z and 0E6T
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
def stableFamilyFiberedStatement {X : Scheme.{0}} (sX : X ⟶ complexBase) (n : ℕ) : Prop :=
  IsFiberedInGroupoids (stableFamilyProjection sX n)

/-- Base change preserves the actual stable-family condition.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; Fulton--Pandharipande Section 1.1; Stacks 0D4Z and 0E6T
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
def stableFamilyBaseChangeStatement {X : Scheme.{0}} {sX : X ⟶ complexBase} {n : ℕ}
    (F : MarkedMapFamily sX n) (_hF : IsStableMapFamily F)
    {T : Scheme.{0}} (a : T ⟶ F.base) : Prop := IsStableMapFamily (baseChangeFamily F a)

/-- The base change construction induces the actual cartesian family morphism.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; Fulton--Pandharipande Section 1.1; Stacks 0D4Z and 0E6T
[relation] relative_geometric_construction
[status] proved construction
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
def baseChangeFamilyHom {X : Scheme.{0}} {sX : X ⟶ complexBase} {n : ℕ}
    (F : MarkedMapFamily sX n) {T : Scheme.{0}} (a : T ⟶ F.base) :
    baseChangeFamily F a ⟶ F where
  baseMap := a
  base_over := rfl
  totalMap := pullback.fst F.projection a
  cartesian := IsPullback.of_hasPullback _ _
  marks i := pullback.lift_fst _ _ _
  target := rfl

/-- Evaluation at a marking as an actual scheme morphism.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; evaluation morphism ev_i
[relation] relative_geometric_construction
[status] definition
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
def familyEvaluationMap {X : Scheme.{0}} {sX : X ⟶ complexBase} {n : ℕ}
    (F : MarkedMapFamily sX n) (i : Fin n) : F.base ⟶ X := F.mark i ≫ F.map

/-- Evaluation is an actual functor into schemes over X.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; evaluation morphism ev_i
[relation] relative_geometric_construction
[status] definition
[scope] Naturality is checked against actual cartesian family morphisms; this is prior to stack descent or representability.
-/
def familyEvaluation {X : Scheme.{0}} (sX : X ⟶ complexBase) {n : ℕ} (i : Fin n) :
    MarkedMapFamily sX n ⥤ Over X where
  obj F := Over.mk (familyEvaluationMap F i)
  map {F G} f := Over.homMk f.baseMap (by
    change f.baseMap ≫ (G.mark i ≫ G.map) = F.mark i ≫ F.map
    rw [← Category.assoc, ← f.marks i, Category.assoc, f.target])
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The total-space functor of the actual universal-family presentation.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; Fulton--Pandharipande Section 1.1; Stacks 0D4Z and 0E6T
[relation] relative_geometric_construction
[status] definition
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
def curveTotalSpaceFunctor {X : Scheme.{0}} (sX : X ⟶ complexBase) (n : ℕ) :
    MarkedMapFamily sX n ⥤ Scheme.{0} where
  obj F := F.curve
  map f := f.totalMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The base-space functor of the actual family presentation.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; Fulton--Pandharipande Section 1.1; Stacks 0D4Z and 0E6T
[relation] relative_geometric_construction
[status] definition
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
def curveBaseSpaceFunctor {X : Scheme.{0}} (sX : X ⟶ complexBase) (n : ℕ) :
    MarkedMapFamily sX n ⥤ Scheme.{0} := familyProjection sX n ⋙ Over.forget complexBase

/-- The universal projection is an actual natural transformation.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; Fulton--Pandharipande Section 1.1; Stacks 0D4Z and 0E6T
[relation] relative_geometric_construction
[status] definition
[scope] A natural transformation of actual scheme-valued functors; algebraic-stack universal-curve representability is not asserted.
-/
def universalProjection {X : Scheme.{0}} (sX : X ⟶ complexBase) (n : ℕ) :
    curveTotalSpaceFunctor sX n ⟶ curveBaseSpaceFunctor sX n where
  app F := F.projection
  naturality {F G} f := f.cartesian.w

/-- The marking is an actual natural section of the universal projection.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; Fulton--Pandharipande Section 1.1; Stacks 0D4Z and 0E6T
[relation] relative_geometric_construction
[status] definition
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
def universalMarking {X : Scheme.{0}} (sX : X ⟶ complexBase) {n : ℕ} (i : Fin n) :
    curveBaseSpaceFunctor sX n ⟶ curveTotalSpaceFunctor sX n where
  app F := F.mark i
  naturality {F G} f := (f.marks i).symm

/-- The cotangent module on a test family is the actual pulled-back relative differential sheaf.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.2; cotangent line at marking, sigma_i^* Omega_{C/S}
[relation] relative_geometric_construction
[status] definition
[scope] The marking lies in the relative smooth locus for stable families, where ordinary relative differentials agree with the relative dualizing line. Its first Chern class on a moduli stack is a separate construction.
-/
def familyCotangentSheaf {X : Scheme.{0}} {sX : X ⟶ complexBase} {n : ℕ}
    (F : MarkedMapFamily sX n) (i : Fin n) : F.base.Modules :=
  (Scheme.Modules.pullback (F.mark i)).obj
    (GlobalDifferentialStatements.relativeDifferentialSheaf F.projection)

/-- The actual family cotangent sheaf has local rank-one frames.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.2; Stacks smooth relative differentials of rank one
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
def familyCotangentRankOneStatement {X : Scheme.{0}} {sX : X ⟶ complexBase} {n : ℕ}
    (F : MarkedMapFamily sX n) (_hF : IsStableMapFamily F) (i : Fin n) : Prop :=
  ∀ b : F.base, ∃ U : F.base.Opens, b ∈ U ∧ Nonempty
    ((familyCotangentSheaf F i).restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)

/-- Cotangent sheaves have the actual base-change isomorphism.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.2; base change of relative differentials and marked sections
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] This is an isomorphism of constructed module sheaves. Coherent chosen comparisons and stack descent are additional obligations before a global psi class.
-/
def familyCotangentBaseChangeStatement {X : Scheme.{0}} {sX : X ⟶ complexBase} {n : ℕ}
    (F : MarkedMapFamily sX n) (_hF : IsStableMapFamily F) (i : Fin n)
    {T : Scheme.{0}} (a : T ⟶ F.base) : Prop :=
  Nonempty ((Scheme.Modules.pullback a).obj (familyCotangentSheaf F i) ≅
    familyCotangentSheaf (baseChangeFamily F a) i)

/-- The geometric fibre is an actual genus-zero curve.
[source] Przyjalkowski2018v2; FultonPandharipande1997; AxiomStacksF56a316; Mathlib401d
[locator] Definition 2.1; Fulton--Pandharipande Section 1.1; Stacks 0D4Z and 0E6T
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Actual schemes, morphisms, geometric fibres and actual cohomology; beta, stack descent and VFC are separate dependencies.
-/
def stableGeometricFiberGenusStatement {X : Scheme.{0}} {sX : X ⟶ complexBase} {n : ℕ}
    (F : MarkedMapFamily sX n) (_hF : IsStableMapFamily F)
    {k : Type} [Field k] [IsAlgClosed k] (a : Spec (CommRingCat.of k) ⟶ F.base) : Prop :=
  curveGenus (geometricFiberStructure F a) = 0

end Toric.PrzyjalkowskiStableMapFamilyStatements
