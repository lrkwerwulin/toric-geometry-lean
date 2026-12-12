module

public import Toric.FullBook.AbstractVarieties
public import Mathlib.Topology.Gluing

/-!
# CLS §3.0: classical affine gluing

The topological quotient, its chart maps, and its sheaf of regular functions
are constructed from actual finite affine gluing data. Regularity of the
transition maps is a hypothesis on that data, not a desired conclusion about
the glued object. The remaining open-immersion comparison is stated explicitly.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open Topology

namespace Toric.FullBook.ClassicalGluing

open AffineStructureSheaf AbstractVarieties

/-- [source] CLS2011 [locator] gluing data preceding Definition 3.0.5, pp.96--97.
[relation] actual finite affine charts, open overlaps, continuous regular transitions and their cocycle.
[status] structure definition [scope] the diagonal overlap is the whole chart; empty charts and overlaps are allowed. -/
structure Data where
  count : ℕ
  dimension : Fin count → ℕ
  locus : ∀ i, Set (Fin (dimension i) → ℂ)
  algebraic : ∀ i, Toric.CLS.Chapter01.IsAffineVariety (locus i)
  overlap : ∀ i j, Opens (space (locus i))
  transition : ∀ i j,
    (Opens.toTopCat _).obj (overlap i j) ⟶ (Opens.toTopCat _).obj (overlap j i)
  diagonal : ∀ i, overlap i i = ⊤
  transition_id : ∀ i, ⇑(transition i i) = id
  intersection : ∀ {i j} k (x : overlap i j),
    x.val ∈ overlap i k → (transition i j x).val ∈ overlap j k
  cocycle : ∀ i j k (x : overlap i j) (h : x.val ∈ overlap i k),
    (transition j k ⟨(transition i j x).val,intersection k x h⟩).val =
      (transition i k ⟨x.val,h⟩).val
  regular : ∀ i j, IsMorphism (locus i) (locus j) (overlap i j) (overlap j i)
    (transition i j)

/-- [source] CLS2011 [locator] Definition 3.0.5, p.97.
[relation] the explicit gluing data satisfy Mathlib's pointwise topological gluing interface.
[status] construction [scope] no quotient or open-chart conclusion is assumed in the data. -/
def topologicalData (D : Data) : TopCat.GlueData :=
  TopCat.GlueData.mk' {
    U := fun i : Fin D.count => space (D.locus i)
    V := D.overlap
    t := D.transition
    V_id := D.diagonal
    t_id := D.transition_id
    t_inter := fun {i j} k x h => D.intersection (i := i) (j := j) k x h
    cocycle := D.cocycle }

/-- [source] CLS2011 [locator] quotient X=Y/~ in Definition 3.0.5, p.97.
[relation] the actual topological multicoequalizer of the affine chart diagram.
[status] construction [scope] it is not an arbitrarily supplied topological space. -/
def gluedSpace (D : Data) : TopCat := (topologicalData D).toGlueData.glued

/-- [source] CLS2011 [locator] h_alpha(a)=[a], p.97.
[relation] the actual chart map into the topological quotient.
[status] construction [scope] its open-embedding property is proved below. -/
def chart (D : Data) (i : Fin D.count) : space (D.locus i) ⟶ gluedSpace D :=
  (topologicalData D).toGlueData.ι i

/-- [source] CLS2011 [locator] open affine charts U_alpha, p.97.
[relation] each prescribed chart is an actual open embedding into the quotient.
[status] proved construction [scope] obtained from the gluing cocycle, not assumed. -/
theorem chart_open (D : Data) (i : Fin D.count) : IsOpenEmbedding (chart D i) :=
  (topologicalData D).ι_isOpenEmbedding i

/-- [source] CLS2011 [locator] X is covered by its affine charts, p.97.
[relation] every actual quotient point has a representative in a prescribed chart.
[status] proved construction [scope] valid also for an empty chart family and its empty quotient. -/
theorem charts_cover (D : Data) (x : gluedSpace D) :
    ∃ (i : Fin D.count) (p : space (D.locus i)), chart D i p = x :=
  (topologicalData D).ι_jointly_surjective x

/-- [source] CLS2011 [locator] quotient topology, p.97.
[relation] an actual subset is open exactly when its preimage in every chart is open.
[status] proved construction [scope] this is the final topology specified by the source. -/
theorem glued_open_iff (D : Data) (U : Set (gluedSpace D)) :
    IsOpen U ↔ ∀ i, IsOpen (chart D i ⁻¹' U) :=
  (topologicalData D).isOpen_iff U

/-- [source] CLS2011 [locator] structure sheaf of an abstract variety, pp.98--99.
[relation] actual pullback of functions along a continuous chart map.
[status] construction [scope] the domain is the full open preimage. -/
def functionPullback {X Y : TopCat} (e : X ⟶ Y) (U : Opens Y) :
    (U → ℂ) →ₐ[ℂ] (((Opens.map e).obj U) → ℂ) where
  toFun f := fun x => f ⟨e x.val,x.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- [source] CLS2011 [locator] local regularity in affine charts, pp.98--99.
[relation] pullback of a local predicate along an actual continuous map is local on the target.
[status] proved construction [scope] values are complex functions; this does not assert descent of arbitrary sheaves. -/
def pulledPredicate {X Y : TopCat} (e : X ⟶ Y)
    (P : TopCat.LocalPredicate (fun _ : X => ℂ)) :
    TopCat.LocalPredicate (fun _ : Y => ℂ) where
  pred {U} f := P.pred (functionPullback e U f)
  res {U W} i f hf := by
    exact P.res ((Opens.map e).map i) _ hf
  locality {U} f h := by
    apply P.locality
    intro x
    obtain ⟨W,hxW,i,hi⟩ := h ⟨e x.val,x.property⟩
    exact ⟨(Opens.map e).obj W,hxW,(Opens.map e).map i,hi⟩

/-- [source] CLS2011 [locator] regular functions on abstract varieties, pp.98--99.
[relation] a function is regular when its pullback in every prescribed affine chart is regular.
[status] proved local-predicate construction [scope] all local models use the exact regular-function sheaf from AffineRegularity. -/
def regularPredicate (D : Data) : TopCat.LocalPredicate (fun _ : gluedSpace D => ℂ) where
  pred f := ∀ i : Fin D.count,
    (pulledPredicate (chart D i) (AffineStructureSheaf.regularPredicate (D.locus i))).pred f
  res a f h i := (pulledPredicate (chart D i) _).res a f (h i)
  locality f h i := (pulledPredicate (chart D i) _).locality f (by
    intro x
    obtain ⟨W,hxW,a,ha⟩ := h x
    exact ⟨W,hxW,a,ha i⟩)

/-- [source] CLS2011 [locator] O_X(U), p.99.
[relation] actual complex subalgebra of chartwise regular functions on the quotient.
[status] construction [scope] the intersection of pullback subalgebras supplies the algebra laws. -/
def sections (D : Data) (U : Opens (gluedSpace D)) : Subalgebra ℂ (U → ℂ) := by
  let A : Subalgebra ℂ (U → ℂ) := ⨅ i : Fin D.count,
    (AffineStructureSheaf.sections (D.locus i) ((Opens.map (chart D i)).obj U)).comap
      (functionPullback (chart D i) U)
  have mem_iff (f : U → ℂ) : f ∈ A ↔ (regularPredicate D).pred f := by
    simp only [A,Algebra.mem_iInf,Subalgebra.mem_comap]
    rfl
  exact {
    carrier := {f | (regularPredicate D).pred f}
    zero_mem' := (mem_iff 0).mp A.zero_mem
    one_mem' := (mem_iff 1).mp A.one_mem
    add_mem' := fun hf hg => (mem_iff _).mp (A.add_mem ((mem_iff _).mpr hf) ((mem_iff _).mpr hg))
    mul_mem' := fun hf hg => (mem_iff _).mp (A.mul_mem ((mem_iff _).mpr hf) ((mem_iff _).mpr hg))
    algebraMap_mem' := fun c => (mem_iff _).mp (A.algebraMap_mem c) }

/-- [source] CLS2011 [locator] restrictions of regular functions, pp.98--99.
[relation] actual restriction is a complex-algebra homomorphism.
[status] construction [scope] restrictions use the same underlying function. -/
def restrict (D : Data) {U W : Opens (gluedSpace D)} (i : U ⟶ W) :
    sections D W →ₐ[ℂ] sections D U where
  toFun f := ⟨fun x => f.val (i x),(regularPredicate D).res i f.val f.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- [source] CLS2011 [locator] the structure sheaf of the glued space, p.99.
[relation] actual presheaf of chartwise regular-function rings.
[status] construction [scope] the functor laws are verified by restriction of functions. -/
def presheaf (D : Data) : (gluedSpace D).Presheaf CommRingCat where
  obj U := CommRingCat.of (sections D U.unop)
  map i := CommRingCat.ofHom (restrict D i.unop).toRingHom
  map_id U := by ext f x; rfl
  map_comp i j := by ext f x; rfl

/-- [source] CLS2011 [locator] structure sheaf and gluing of regular functions, p.99.
[relation] chartwise regular functions satisfy the actual sheaf condition on the quotient.
[status] proved construction [scope] no sheaf axiom is supplied as input. -/
theorem presheaf_isSheaf (D : Data) : (presheaf D).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat) _).mpr
  change (TopCat.subpresheafToTypes (regularPredicate D).toPrelocalPredicate).IsSheaf
  exact TopCat.subpresheafToTypes.isSheaf _

/-- [source] CLS2011 [locator] the glued ringed space over C, p.99.
[relation] actual topological quotient with its constructed C-algebra-valued regular-function sheaf.
[status] construction [scope] affine-chart recovery remains the explicit target below. -/
def complexSpace (D : Data) : ComplexSpace where
  ringed := {
    carrier := gluedSpace D
    presheaf := presheaf D
    IsSheaf := presheaf_isSheaf D }
  scalars U := algebraMap ℂ (sections D U)
  restrict_scalars _ _ := rfl

/-- [source] CLS2011 [locator] h_alpha and the structure sheaf, pp.97--99.
[relation] the chart pullback of sections is an actual complex-algebra homomorphism.
[status] construction [scope] it is well defined directly from chartwise regularity. -/
def chartPullback (D : Data) (i : Fin D.count) (U : Opens (gluedSpace D)) :
    sections D U →ₐ[ℂ]
      AffineStructureSheaf.sections (D.locus i) ((Opens.map (chart D i)).obj U) where
  toFun f := ⟨functionPullback (chart D i) U f.val,f.property i⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- [source] CLS2011 [locator] affine charts of the glued ringed space, pp.97--99.
[relation] actual ringed-space morphism with the prescribed quotient map and section pullback.
[status] construction [scope] no open-immersion result for sheaves is assumed. -/
def chartMap (D : Data) (i : Fin D.count) :
    (AbstractVarieties.affineSpace (D.locus i)).ringed ⟶ (complexSpace D).ringed :=
  ⟨{
    base := chart D i
    c := {
      app U := CommRingCat.ofHom (chartPullback D i U.unop).toRingHom
      naturality {U W} a := by ext f x; rfl } }⟩

/-- [source] CLS2011 [locator] Definition 3.0.5, pp.97--99.
[relation] the constructed chart morphisms recover the affine regular-function sheaves.
[status] statement; unproved [scope] this is the substantive sheaf comparison still required to prove the atlas property. -/
def chartRecoveryStatement (D : Data) : Prop :=
  ∀ i : Fin D.count, SheafedSpace.IsOpenImmersion (chartMap D i)

/-- [source] CLS2011 [locator] Definition 3.0.5 and its sheaf reformulation, pp.97--99.
[relation] explicit variety structure after the stated chart-recovery theorem is supplied.
[status] conditional construction [scope] the hypothesis is not claimed proved; topology, sheaf and all maps were constructed independently. -/
def variety (D : Data) (h : chartRecoveryStatement D) : Variety where
  toComplexSpace := complexSpace D
  chartCount := D.count
  chart i := {
    dimension := D.dimension i
    locus := D.locus i
    algebraic := D.algebraic i
    map := chartMap D i
    open_immersion := h i
    scalars := fun _ _ => rfl }
  cover := charts_cover D

end Toric.FullBook.ClassicalGluing
