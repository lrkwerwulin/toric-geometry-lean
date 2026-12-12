module

public import Toric.FullBook.AffineRegularity
public import Mathlib.Geometry.RingedSpace.OpenImmersion

/-!
# CLS §3.0: abstract complex varieties from finite affine atlases

This follows the book's ringed-space description on p.99. Neither separatedness
nor irreducibility is built into an abstract variety. A chart is an actual open
immersion of the constructed classical affine ringed space. Scalar compatibility
is recorded explicitly, so a field automorphism is not mistaken for a complex
algebra morphism. The quotient gluing construction is a separate remaining task.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace Toric.FullBook.AbstractVarieties

open Toric.CLS.Chapter01 AffineStructureSheaf

/-- [source] CLS2011 [locator] ringed spaces over C, pp.95,99.
[relation] actual sheaf of rings with compatible complex scalar maps on every open set.
[status] structure definition [scope] no local-ring or finite-type properties are assumed here. -/
structure ComplexSpace where
  ringed : RingedSpace.{0,0}
  scalars : ∀ U : Opens ringed, ℂ →+* ringed.presheaf.obj (op U)
  restrict_scalars : ∀ {U W : Opens ringed} (i : U ⟶ W) (c : ℂ),
    ringed.presheaf.map i.op (scalars W c) = scalars U c

/-- [source] CLS2011 [locator] structure sheaf of an affine variety, pp.94--95.
[relation] the actual classical affine ringed space with its pointwise scalar maps.
[status] construction [scope] the underlying set is the original complex algebraic set. -/
def affineSpace {n : ℕ} (V : Set (Fin n → ℂ)) : ComplexSpace where
  ringed := AffineRegularity.ringedSpace V
  scalars U := algebraMap ℂ (sections V U)
  restrict_scalars _ _ := rfl

/-- [source] CLS2011 [locator] affine open charts, pp.97--99.
[relation] actual open immersion from an affine complex ringed space, respecting C on sections.
[status] structure definition [scope] charts may be empty; irreducibility is imposed separately. -/
structure AffineChart (X : ComplexSpace) where
  dimension : ℕ
  locus : Set (Fin dimension → ℂ)
  algebraic : IsAffineVariety locus
  map : (affineSpace locus).ringed ⟶ X.ringed
  open_immersion : SheafedSpace.IsOpenImmersion map
  scalars : ∀ (U : Opens X.ringed) (c : ℂ),
    map.hom.c.app (op U) (X.scalars U c) =
      algebraMap ℂ (sections locus ((Opens.map map.hom.base).obj U)) c

/-- [source] CLS2011 [locator] Definition 3.0.5 and ringed-space reformulation, pp.97,99.
[relation] a finite collection of actual affine open charts covers the ringed space.
[status] structure definition [scope] reducible and nonseparated varieties are permitted, as in the book. -/
structure Variety extends ComplexSpace where
  chartCount : ℕ
  chart : Fin chartCount → AffineChart toComplexSpace
  cover : ∀ x : ringed, ∃ (i : Fin chartCount) (p : (chart i).locus),
    (chart i).map.hom.base p = x

/-- [source] CLS2011 [locator] morphisms of abstract varieties, p.98.
[relation] a ringed-space morphism preserving the specified complex scalars.
[status] structure definition [scope] comparison with the source's chartwise function-pullback definition is a separate obligation. -/
structure Morphism (X Y : Variety) where
  map : X.ringed ⟶ Y.ringed
  scalars : ∀ (U : Opens Y.ringed) (c : ℂ),
    map.hom.c.app (op U) (Y.scalars U c) =
      X.scalars ((Opens.map map.hom.base).obj U) c

/-- [source] CLS2011 [locator] Zariski closed subvarieties, p.97.
[relation] closedness in the actual ringed space's topology.
[status] definition [scope] its reduced induced sheaf is a separate construction. -/
def IsClosedSubvariety (X : Variety) (Z : Set X.ringed) : Prop := IsClosed Z

/-- [source] CLS2011 [locator] irreducibility, p.97.
[relation] the actual whole point space is irreducible and nonempty.
[status] definition [scope] the empty variety is excluded by IsIrreducible. -/
def IsIrreducible (X : Variety) : Prop :=
  _root_.IsIrreducible (Set.univ : Set X.ringed)

/-- [source] CLS2011 [locator] local rings, Definition 3.0.9, pp.99--100.
[relation] actual stalk of the structure sheaf of the abstract variety.
[status] construction [scope] a filtered colimit of actual neighborhood section rings. -/
abbrev localRing (X : Variety) (p : X.ringed) := X.ringed.presheaf.stalk p

/-- [source] CLS2011 [locator] Definition 3.0.9, p.100.
[relation] locality is asserted for the actual stalks of the finite affine atlas.
[status] statement; unproved [scope] this property is not inserted into the atlas as an assumption. -/
def localRingsStatement (X : Variety) : Prop := ∀ p : X.ringed, IsLocalRing (localRing X p)

/-- [source] CLS2011 [locator] Definition 3.0.10, p.100.
[relation] irreducibility and integral closedness of every actual local ring.
[status] definition [scope] normal rings are domains; the domain requirement is explicit. -/
def IsNormal (X : Variety) : Prop :=
  IsIrreducible X ∧ ∀ p : X.ringed, IsDomain (localRing X p) ∧ IsIntegrallyClosed (localRing X p)

/-- [source] CLS2011 [locator] Proposition 3.0.12, p.100.
[relation] normality is checked on the given finite affine open cover.
[status] statement; unproved [scope] redundant empty charts are omitted, since they are not irreducible normal varieties. -/
def normalityLocalStatement (X : Variety) : Prop :=
  IsIrreducible X →
    (IsNormal X ↔ ∀ i : Fin X.chartCount,
      (X.chart i).locus.Nonempty → IsNormalAffineVariety (X.chart i).locus)

/-- [source] CLS2011 [locator] Definition 3.0.13 and Exercise 3.0.2, p.101.
[relation] intrinsic tangent spaces and local dimensions agree between any two affine charts at the same point.
[status] statement; unproved [scope] no chart independence is silently assumed. -/
def tangentChartIndependenceStatement (X : Variety) (i j : Fin X.chartCount)
    (p : (X.chart i).locus) (q : (X.chart j).locus) : Prop :=
  (X.chart i).map.hom.base p = (X.chart j).map.hom.base q →
    Nonempty (tangentSpace (X.chart i).locus p ≃ₗ[ℂ] tangentSpace (X.chart j).locus q) ∧
      localDimension (X.chart i).locus p = localDimension (X.chart j).locus q

/-- [source] CLS2011 [locator] Definition 3.0.13, p.101.
[relation] smoothness in every containing affine chart, using actual Jacobian tangent and component dimensions.
[status] definition [scope] equivalence with a chart-independent intrinsic tangent definition is tracked separately. -/
def IsSmoothAt (X : Variety) (x : X.ringed) : Prop :=
  ∀ (i : Fin X.chartCount) (p : (X.chart i).locus),
    (X.chart i).map.hom.base p = x → Toric.CLS.Chapter01.IsSmoothAt (X.chart i).locus p

/-- [source] CLS2011 [locator] Definition 3.0.13, p.101.
[relation] every actual point of the abstract variety is smooth.
[status] definition [scope] no irreducibility or separatedness is included. -/
def IsSmooth (X : Variety) : Prop := ∀ x : X.ringed, IsSmoothAt X x

/-- [source] CLS2011 [locator] classical topology in Example 3.0.15 and Theorem 3.0.17, pp.102--103.
[relation] the final topology from all classical complex affine charts.
[status] construction [scope] each source chart uses its ordinary complex subspace topology, not the Zariski topology. -/
def classicalTopology (X : Variety) : TopologicalSpace X.ringed :=
  ⨆ i : Fin X.chartCount, TopologicalSpace.coinduced
    (fun p : (X.chart i).locus => (X.chart i).map.hom.base p)
    (inferInstance : TopologicalSpace (X.chart i).locus)

/-- [source] CLS2011 [locator] products of abstract varieties, p.101.
[relation] actual map from each affine product chart to the product point set.
[status] construction [scope] the affine product is the previously defined algebraic set in the sum coordinate space. -/
def productChartMap (X Y : Variety) (i : Fin X.chartCount) (j : Fin Y.chartCount)
    (p : affineProduct (X.chart i).locus (Y.chart j).locus) : X.ringed × Y.ringed :=
  ((X.chart i).map.hom.base (affineProductFst _ _ p),
   (Y.chart j).map.hom.base (affineProductSnd _ _ p))

/-- [source] CLS2011 [locator] products and Definition 3.0.16, pp.101--102.
[relation] the Zariski topology is induced by algebraic affine product charts.
[status] construction [scope] this does not replace the algebraic product topology by the ordinary topological product of Zariski spaces. -/
def productZariskiTopology (X Y : Variety) : TopologicalSpace (X.ringed × Y.ringed) :=
  ⨆ i : Fin X.chartCount, ⨆ j : Fin Y.chartCount,
    TopologicalSpace.coinduced (productChartMap X Y i j)
      (space (affineProduct (X.chart i).locus (Y.chart j).locus)).str

/-- [source] CLS2011 [locator] Definition 3.0.16, p.102.
[relation] the diagonal image is closed in the actual algebraic product topology.
[status] definition [scope] separatedness was deliberately absent from Variety. -/
def IsSeparated (X : Variety) : Prop :=
  @IsClosed (X.ringed × X.ringed) (productZariskiTopology X X)
    (Set.range (fun x : X.ringed => (x,x)))

/-- [source] CLS2011 [locator] Theorem 3.0.17, p.103.
[relation] closed diagonal is equivalent to Hausdorffness of the constructed classical topology.
[status] statement; unproved [scope] the two topologies remain distinct. -/
def separatedHausdorffStatement (X : Variety) : Prop :=
  IsSeparated X ↔ @T2Space X.ringed (classicalTopology X)

/-- [source] CLS2011 [locator] Proposition 3.0.18(a), p.103.
[relation] the equality locus of two specified morphisms to a separated variety is Zariski closed.
[status] statement; unproved [scope] the source variety may be nonseparated. -/
def equalizerClosedStatement (X Y : Variety) (f g : Morphism Y X) : Prop :=
  IsSeparated X → IsClosed {y : Y.ringed | f.map.hom.base y = g.map.hom.base y}

/-- [source] CLS2011 [locator] affine open subsets, pp.99,103.
[relation] an actual affine open immersion has exactly this image.
[status] definition [scope] no chosen atlas chart is required. -/
def IsAffineOpen (X : Variety) (U : Opens X.ringed) : Prop :=
  ∃ c : AffineChart X.toComplexSpace, Set.range c.map.hom.base = U

/-- [source] CLS2011 [locator] Proposition 3.0.18(b), p.103.
[relation] intersections of actual affine open subvarieties are affine in the separated case.
[status] statement; unproved [scope] arbitrary affine opens, not only members of the selected cover. -/
def affineIntersectionStatement (X : Variety) (U W : Opens X.ringed) : Prop :=
  IsSeparated X → IsAffineOpen X U → IsAffineOpen X W → IsAffineOpen X (U ⊓ W)

/-- [source] CLS2011 [locator] irreducible components of an abstract variety, p.97.
[relation] a finite affine atlas implies a Noetherian Zariski point space.
[status] statement; unproved [scope] does not assert Noetherianity of the classical topology. -/
def noetherianStatement (X : Variety) : Prop := NoetherianSpace X.ringed

/-- [source] CLS2011 [locator] rational functions following Definition 3.0.9, p.100.
[relation] actual nonempty Zariski opens, ordered by inclusion.
[status] definition [scope] irreducibility is needed for intersections to stay nonempty. -/
abbrev NonemptyOpen (X : Variety) := {U : Opens X.ringed // (U : Set X.ringed).Nonempty}

/-- [source] CLS2011 [locator] rational functions, p.100.
[relation] the inclusion of nonempty opens into all opens, with its genuine functor laws.
[status] construction [scope] maps are inclusions of the given open subsets. -/
def nonemptyOpenInclusion (X : Variety) : NonemptyOpen X ⥤ Opens X.ringed where
  obj U := U.val
  map f := homOfLE (leOfHom f)

/-- [source] CLS2011 [locator] rational functions and their equivalence, p.100.
[relation] the actual direct-limit ring of regular sections over nonempty opens.
[status] construction [scope] only the irreducible case is called a function field; being a field is not assumed here. -/
def rationalFunctionRing (X : Variety) : CommRingCat :=
  CategoryTheory.Limits.colimit ((nonemptyOpenInclusion X).op ⋙ X.ringed.presheaf)

/-- [source] CLS2011 [locator] rational functions, p.100.
[relation] actual rational germ of a section over its nonempty domain.
[status] construction [scope] sections are identified by the colimit restriction maps. -/
def rationalGerm (X : Variety) (U : NonemptyOpen X) :
    X.ringed.presheaf.obj (op U.val) ⟶ rationalFunctionRing X :=
  CategoryTheory.Limits.colimit.ι
    ((nonemptyOpenInclusion X).op ⋙ X.ringed.presheaf) (op U)

/-- [source] CLS2011 [locator] rational function field, p.100; Exercise 3.0.4.
[relation] the independently constructed ring of rational germs is a field.
[status] statement; unproved [scope] nonemptiness and irreducibility are retained. -/
def rationalFunctionFieldStatement (X : Variety) : Prop :=
  IsIrreducible X → IsField (rationalFunctionRing X)

/-- [source] CLS2011 [locator] rational functions, p.100.
[relation] restriction to any nonempty affine chart identifies rational germs with the actual fraction field.
[status] statement; unproved [scope] the zero coordinate ring of an empty chart is excluded. -/
def rationalAffineChartStatement (X : Variety) (i : Fin X.chartCount) : Prop :=
  IsIrreducible X → (X.chart i).locus.Nonempty →
    Nonempty (rationalFunctionRing X ≃+* FractionRing (CoordinateRing (X.chart i).locus))

end Toric.FullBook.AbstractVarieties
