module
public import Toric.ConeMorphismStatements
public import Toric.PolytopeSupportStatements
public import Toric.NormalityStatements
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Fan diagrams and global toric scheme statement targets

The affine charts and all arrows in the fan diagram are actual Mathlib schemes
and scheme morphisms. The proposed global scheme is their categorical colimit.
The existence of that colimit is a separate target: constructions that use it
carry an explicit `HasColimit` proof parameter. No colimit-existence axiom,
normality, separatedness, smoothness or properness is hidden in the fan data.

Primary geometric source: Cox--Little--Schenck, Toric Varieties, 2011,
Section 3.1 (especially Theorem 3.1.5), Theorem 3.1.19(a), and Theorem 3.4.6.
The categorical implementation uses the pinned Mathlib scheme-gluing API.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FanSchemeStatements

open FanoMirrorStatements ConeMorphismStatements

universe u
variable {n : ℕ}

/-- The actual cones of the fan, retaining their inclusion order.

[source] CLS2011
[locator] Section 3.1, gluing construction before Theorem 3.1.5, pp.106-107.
[relation] auxiliary
[status] definition; actual constructed object, map, predicate or structure.
[scope] Indexes actual cones, including all faces and the zero cone.
-/
abbrev ConeIndex (fan : FiniteRationalFan n) := {C : Cone n // C ∈ fan.cones}

/-- The zero cone as an index in the chart diagram.

[source] CLS2011
[locator] Section 3.1, gluing construction before Theorem 3.1.5, pp.106-107.
[relation] auxiliary
[status] definition; actual constructed object, map, predicate or structure.
[scope] No identification of its chart with a chosen torus is assumed.
-/
def zeroIndex (fan : FiniteRationalFan n) : ConeIndex fan :=
  ⟨⊥, fan.zero_mem⟩

/-- The actual common-face cone as an index in the same fan.

[source] CLS2011
[locator] Proposition 3.1.3 and equations (3.1.1)-(3.1.3), pp.106-107.
[relation] auxiliary
[status] definition; actual constructed object, map, predicate or structure.
[scope] Membership is derived from the existing fan face axioms.
-/
def intersectionIndex (fan : FiniteRationalFan n) (C D : ConeIndex fan) : ConeIndex fan :=
  ⟨C.val ⊓ D.val, fan.face_closed C.val C.property _
    (fan.intersection_face C.val C.property D.val D.property).1⟩

/-- The covariant diagram of actual affine charts indexed by cone inclusions.

[source] CLS2011
[locator] Section 3.1, gluing construction before Theorem 3.1.5, pp.106-107.
[relation] generalization
[status] definition; actual constructed object, map, predicate or structure.
[scope] Works over any commutative coefficient ring; the structural functor laws are proved, while openness is not assumed.
-/
def chartDiagram (k : Type u) [CommRing k] (fan : FiniteRationalFan n) :
    ConeIndex fan ⥤ Scheme.{u} where
  obj C := coneScheme k (fan.rational C.val C.property)
  map {C D} f := faceSchemeMap k (fan.rational C.val C.property)
    (fan.rational D.val D.property) (leOfHom f)
  map_id C := faceSchemeMap_id k (fan.rational C.val C.property)
  map_comp {C D E} f g := faceSchemeMap_comp k (fan.rational C.val C.property)
    (fan.rational D.val D.property) (fan.rational E.val E.property) (leOfHom f) (leOfHom g)

/-- The structure maps of all affine charts form an actual cocone over the base.

[source] CLS2011
[locator] Section 3.1, gluing construction before Theorem 3.1.5, pp.106-107.
[relation] generalization
[status] definition; actual constructed object, map, predicate or structure.
[scope] Naturality is proved from the coefficient-algebra homomorphism laws; no gluing theorem is assumed.
-/
def baseCocone (k : Type u) [CommRing k] (fan : FiniteRationalFan n) :
    Cocone (chartDiagram k fan) where
  pt := Spec (CommRingCat.of k)
  ι.app C := (fan.rational C.val C.property).dualAffineSemigroup.structureMap k
  ι.naturality {C D} f := by
    change faceSchemeMap k _ _ _ ≫
      (fan.rational D.val D.property).dualAffineSemigroup.structureMap k =
        (fan.rational C.val C.property).dualAffineSemigroup.structureMap k ≫ 𝟙 _
    rw [Category.comp_id]
    change Spec.map (CommRingCat.ofHom (faceAlgebraMap k (leOfHom f)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (dualSemigroup D.val)))) =
      Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (dualSemigroup C.val))))
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (faceAlgebraMap k (leOfHom f)).commutes x

/-- Every arrow in the fan diagram is an open immersion.

[source] CLS2011
[locator] Equation (1.3.4), p.43; Definition 3.1.2 and gluing construction, pp.106-107.
[relation] generalization
[status] statement; target proposition defined, no proof supplied.
[scope] Cone inclusion inside a fan must be converted to a face condition; it is not supplied separately.
-/
def diagramOpenImmersionStatement (k : Type u) [CommRing k]
    (fan : FiniteRationalFan n) : Prop :=
  ∀ {C D : ConeIndex fan} (f : C ⟶ D), IsOpenImmersion ((chartDiagram k fan).map f)

/-- The actual underlying affine-chart diagram is locally directed.

[source] CLS2011
[locator] Section 3.1, gluing construction before Theorem 3.1.5, pp.106-107.
[relation] derived
[source] Mathlib401d
[locator] Mathlib/CategoryTheory/LocallyDirected.lean, CategoryTheory.Functor.IsLocallyDirected; Mathlib/AlgebraicGeometry/Gluing.lean, Scheme.IsLocallyDirected and Scheme.GlueData APIs.
[relation] existing scheme-gluing API used as the target interface
[status] statement; target proposition defined, no proof supplied.
[scope] The concrete Mathlib pointwise common-refinement condition is stated, not assumed in FiniteRationalFan.
-/
def diagramLocallyDirectedStatement (k : Type u) [CommRing k]
    (fan : FiniteRationalFan n) : Prop :=
  (chartDiagram k fan ⋙ Scheme.forget).IsLocallyDirected

/-- The prescribed fan chart diagram has a colimit in schemes.

[source] CLS2011
[locator] Section 3.1, gluing construction before Theorem 3.1.5, pp.106-107.
[relation] generalization
[source] Mathlib401d
[locator] Mathlib/CategoryTheory/LocallyDirected.lean, CategoryTheory.Functor.IsLocallyDirected; Mathlib/AlgebraicGeometry/Gluing.lean, Scheme.IsLocallyDirected and Scheme.GlueData APIs.
[relation] existing scheme-gluing API used as the target interface
[status] statement; target proposition defined, no proof supplied.
[scope] This is the explicit missing existence theorem used as a proof parameter by the following constructions.
-/
def fanHasColimitStatement (k : Type u) [CommRing k]
    (fan : FiniteRationalFan n) : Prop :=
  HasColimit (chartDiagram k fan)

/-- The actual colimit scheme, under an explicitly provided existence proof.

[source] CLS2011
[locator] Section 3.1, gluing construction before Theorem 3.1.5, pp.106-107.
[relation] auxiliary
[source] Mathlib401d
[locator] Mathlib/CategoryTheory/LocallyDirected.lean, CategoryTheory.Functor.IsLocallyDirected; Mathlib/AlgebraicGeometry/Gluing.lean, Scheme.IsLocallyDirected and Scheme.GlueData APIs.
[relation] existing scheme-gluing API used as the target interface
[status] definition; actual constructed object, map, predicate or structure.
[scope] The HasColimit parameter remains visible; defining this object does not discharge fanHasColimitStatement.
-/
def gluedFanScheme (k : Type u) [CommRing k] (fan : FiniteRationalFan n)
    (h : HasColimit (chartDiagram k fan)) : Scheme.{u} :=
  letI := h
  colimit (chartDiagram k fan)

/-- The canonical map of an actual affine chart into the colimit scheme.

[source] CLS2011
[locator] Section 3.1, gluing construction before Theorem 3.1.5, pp.106-107.
[relation] auxiliary
[status] definition; actual constructed object, map, predicate or structure.
[scope] The categorical map is constructed; its open-immersion property is a separate target.
-/
def chartInclusion (k : Type u) [CommRing k] (fan : FiniteRationalFan n)
    (h : HasColimit (chartDiagram k fan)) (C : ConeIndex fan) :
    (chartDiagram k fan).obj C ⟶ gluedFanScheme k fan h :=
  letI := h
  colimit.ι (chartDiagram k fan) C

/-- The actual morphism of the glued scheme to its coefficient-field or coefficient-ring base.

[source] CLS2011
[locator] Section 3.1, gluing construction before Theorem 3.1.5, pp.106-107.
[relation] generalization
[status] definition; actual constructed object, map, predicate or structure.
[scope] Constructed by the categorical colimit from the already proved compatible chart structure maps.
-/
def gluedStructureMap (k : Type u) [CommRing k] (fan : FiniteRationalFan n)
    (h : HasColimit (chartDiagram k fan)) :
    gluedFanScheme k fan h ⟶ Spec (CommRingCat.of k) :=
  letI := h
  colimit.desc (chartDiagram k fan) (baseCocone k fan)

/-- The canonical chart maps are open immersions.

[source] CLS2011
[locator] Section 3.1, gluing construction before Theorem 3.1.5, pp.106-107.
[relation] generalization
[status] statement; target proposition defined, no proof supplied.
[scope] No chart openness is built into the colimit-existence parameter.
-/
def chartOpenImmersionStatement (k : Type u) [CommRing k] (fan : FiniteRationalFan n)
    (h : HasColimit (chartDiagram k fan)) : Prop :=
  ∀ C : ConeIndex fan, IsOpenImmersion (chartInclusion k fan h C)

/-- The affine chart maps jointly cover every scheme point.

[source] CLS2011
[locator] Section 3.1, gluing construction before Theorem 3.1.5, pp.106-107.
[relation] generalization
[status] statement; target proposition defined, no proof supplied.
[scope] Coverage is stated on the actual underlying points of the colimit scheme.
-/
def chartCoverStatement (k : Type u) [CommRing k] (fan : FiniteRationalFan n)
    (h : HasColimit (chartDiagram k fan)) : Prop :=
  ∀ x : gluedFanScheme k fan h, ∃ (C : ConeIndex fan)
    (y : (chartDiagram k fan).obj C), chartInclusion k fan h C y = x

/-- The common-face affine scheme is the actual scheme-theoretic intersection of the two charts.

[source] CLS2011
[locator] Equations (3.1.1)-(3.1.3), pp.106-107; Theorem 3.1.5 proof, pp.107-108.
[relation] generalization
[status] statement; target proposition defined, no proof supplied.
[scope] Uses the categorical pullback predicate for specified arrows, not just an equality of underlying sets.
-/
def chartIntersectionPullbackStatement (k : Type u) [CommRing k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan))
    (C D : ConeIndex fan) : Prop :=
  IsPullback
    ((chartDiagram k fan).map (homOfLE (show intersectionIndex fan C D ≤ C from
      (inf_le_left : C.val ⊓ D.val ≤ C.val))))
    ((chartDiagram k fan).map (homOfLE (show intersectionIndex fan C D ≤ D from
      (inf_le_right : C.val ⊓ D.val ≤ D.val))))
    (chartInclusion k fan h C) (chartInclusion k fan h D)

/-- The finite fan gives a scheme of finite type over its coefficient base.

[source] CLS2011
[locator] Theorem 3.1.5 and its affine gluing construction, pp.107-108; Proposition 1.2.17, p.30.
[relation] generalization
[status] statement; target proposition defined, no proof supplied.
[scope] Finite type is expressed as locally of finite type plus quasicompact; Gordan finite generation underlies the affine pieces.
-/
def fanFiniteTypeStatement (k : Type u) [CommRing k] (fan : FiniteRationalFan n)
    (h : HasColimit (chartDiagram k fan)) : Prop :=
  LocallyOfFiniteType (gluedStructureMap k fan h) ∧ QuasiCompact (gluedStructureMap k fan h)

/-- The structure morphism of a fan scheme is separated.

[source] CLS2011
[locator] Theorem 3.1.5, pp.107-108, especially its diagonal argument.
[relation] generalization
[status] statement; target proposition defined, no proof supplied.
[scope] Over an arbitrary commutative ring this is marked as a generalization of the complex-variety text.
-/
def fanSeparatedStatement (k : Type u) [CommRing k] (fan : FiniteRationalFan n)
    (h : HasColimit (chartDiagram k fan)) : Prop :=
  IsSeparated (gluedStructureMap k fan h)

/-- The fan scheme is integral and all its actual local rings are integrally closed.

[source] CLS2011
[locator] Theorem 3.1.5, pp.107-108; Definition 3.0.10 and Propositions 3.0.11-3.0.12, p.100.
[relation] generalization
[status] statement; target proposition defined, no proof supplied.
[scope] Normality is expressed by integrally closed stalks together with integrality, because the pinned library has no dedicated normal-scheme predicate.
-/
def fanIntegralNormalStatement (k : Type u) [Field k] (fan : FiniteRationalFan n)
    (h : HasColimit (chartDiagram k fan)) : Prop :=
  AlgebraicGeometry.IsIntegral (gluedFanScheme k fan h) ∧
    ∀ x : gluedFanScheme k fan h,
      IsIntegrallyClosed ((gluedFanScheme k fan h).presheaf.stalk x)

/-- Smoothness over the complex numbers is equivalent to integral smoothness of every fan cone.

[source] CLS2011
[locator] Theorem 3.1.19(a), p.113; Theorem 1.3.12, statement p.40 and proof pp.40-41.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Scheme-theoretic reformulation over the complex numbers, using Mathlib Smooth and the existing lattice-basis smooth-cone condition; the comparison with the source variety language is not supplied as a proof.
-/
def fanSmoothCriterionStatement (fan : FiniteRationalFan n)
    (h : HasColimit (chartDiagram ℂ fan)) : Prop :=
  Smooth (gluedStructureMap ℂ fan h) ↔ FanoMirrorStatements.IsSmooth fan

/-- Properness over the complex numbers is equivalent to completeness of the fan.

[source] CLS2011
[locator] Theorem 3.4.6(b,d), p.142; Definition 3.4.10, p.143; Exercise 3.4.7, p.150.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Scheme-theoretic reformulation of the complex-variety criterion; no equivalence between Zariski quasicompactness and analytic compactness is asserted.
-/
def fanProperCriterionStatement (fan : FiniteRationalFan n)
    (h : HasColimit (chartDiagram ℂ fan)) : Prop :=
  IsProper (gluedStructureMap ℂ fan h) ↔ IsComplete fan

/-- The glued structure map restricts to the prescribed structure map of each affine chart.

[source] CLS2011
[locator] Section 3.1, gluing construction before Theorem 3.1.5, pp.106-107.
[relation] derived
[status] statement; target proposition defined, no proof supplied.
[scope] Categorical compatibility target for the actual constructed maps.
-/
def chartStructureMapStatement (k : Type u) [CommRing k] (fan : FiniteRationalFan n)
    (h : HasColimit (chartDiagram k fan)) (C : ConeIndex fan) : Prop :=
  chartInclusion k fan h C ≫ gluedStructureMap k fan h =
    (fan.rational C.val C.property).dualAffineSemigroup.structureMap k

/-- Compatible morphisms on all cone charts glue uniquely to a global scheme morphism.

[source] CLS2011
[locator] Exercise 3.3.1, p.136; Theorem 3.3.4(a), p.126.
[relation] derived
[source] Mathlib401d
[locator] CategoryTheory.Limits.colimit.desc and CategoryTheory.Limits.colimit.hom_ext.
[relation] categorical colimit universal-property implementation
[status] statement; target proposition defined, no proof supplied.
[scope] A colimit universal-property target; compatibility refers to actual chart arrows rather than arbitrary point maps.
-/
def fanMorphismGluingStatement (k : Type u) [CommRing k] (fan : FiniteRationalFan n)
    (h : HasColimit (chartDiagram k fan)) (Y : Scheme.{u})
    (f : ∀ C : ConeIndex fan, (chartDiagram k fan).obj C ⟶ Y) : Prop :=
  (∀ {C D : ConeIndex fan} (i : C ⟶ D), (chartDiagram k fan).map i ≫ f D = f C) →
    ∃! g : gluedFanScheme k fan h ⟶ Y, ∀ C, chartInclusion k fan h C ≫ g = f C

end Toric.FanSchemeStatements
