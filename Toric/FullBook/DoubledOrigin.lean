module

public import Toric.FullBook.ClassicalGluing

/-!
# CLS Example 3.0.15: the line with two origins

The actual quotient and its regular-function sheaf come from two affine lines
glued by identity on the punctured line. Classical and Zariski topologies are
distinct. No affine-chart recovery or nonseparatedness result is assumed proved.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

namespace Toric.FullBook.DoubledOrigin

open AffineStructureSheaf AbstractVarieties

/-- [source] CLS2011 [locator] Example 3.0.15, p.102.
[relation] diagonal overlaps are whole charts and off-diagonal overlaps are the chosen open.
[status] construction [scope] two copies of the same topological space. -/
def overlap {X : TopCat} (U : Opens X) (i j : Fin 2) : Opens X :=
  if i = j then ⊤ else U

/-- [source] CLS2011 [locator] Example 3.0.15, p.102.
[relation] the continuous transition identifies the same point in the two copies.
[status] construction [scope] identity, not the inversion used for the projective line. -/
def transition {X : TopCat} (U : Opens X) (i j : Fin 2) :
    (Opens.toTopCat X).obj (overlap U i j) ⟶ (Opens.toTopCat X).obj (overlap U j i) :=
  TopCat.ofHom {
    toFun := fun x => ⟨x.val, by simpa [overlap, eq_comm] using x.property⟩
    continuous_toFun := continuous_subtype_val.subtype_mk _ }

/-- [source] CLS2011 [locator] gluing conditions in Definition 3.0.5 and Example 3.0.15.
[relation] the actual identity transitions respect triple intersections.
[status] proved construction [scope] no separation assumption. -/
theorem transition_inter {X : TopCat} (U : Opens X) {i j : Fin 2}
    (k : Fin 2) (x : overlap U i j) (h : x.val ∈ overlap U i k) :
    (transition U i j x).val ∈ overlap U j k := by
  change x.val ∈ overlap U j k
  by_cases hjk : j = k
  · simp [overlap, hjk]
  · simp only [overlap, ite_eq_right hjk]
    by_cases hij : i = j
    · simpa [overlap, hij, hjk] using h
    · simpa [overlap, hij] using x.property

/-- [source] CLS2011 [locator] Example 3.0.15 and Definition 3.0.5.
[relation] complete two-chart gluing data, with proved regular identity transitions.
[status] construction [scope] any affine algebraic set and any chosen Zariski open. -/
def data {n : ℕ} (V : Set (Fin n → ℂ)) (hV : Toric.CLS.Chapter01.IsAffineVariety V)
    (U : Opens (space V)) : ClassicalGluing.Data where
  count := 2
  dimension _ := n
  locus _ := V
  algebraic _ := hV
  overlap := overlap U
  transition := transition U
  diagonal i := by simp [overlap]
  transition_id i := by funext x; exact Subtype.ext rfl
  intersection := transition_inter U
  cocycle _ _ _ _ _ := rfl
  regular i j g := by
    exact (regularPredicate V).res
      (homOfLE (by intro x hx; simpa [overlap, eq_comm] using hx)) g.val g.property

/-- [source] CLS2011 [locator] identity gluing in Example 3.0.15.
[relation] two chart points coincide exactly when their coordinates coincide and they belong to the same chart or the overlap.
[status] proved construction [scope] exact equality criterion in the actual topological quotient. -/
theorem chart_eq_iff {n : ℕ} (V : Set (Fin n → ℂ))
    (hV : Toric.CLS.Chapter01.IsAffineVariety V) (U : Opens (space V))
    (i j : Fin 2) (x y : space V) :
    ClassicalGluing.chart (data V hV U) i x = ClassicalGluing.chart (data V hV U) j y ↔
      x = y ∧ (i = j ∨ x ∈ U) := by
  refine ((ClassicalGluing.topologicalData (data V hV U)).ι_eq_iff_rel i j x y).trans ?_
  change (∃ z : overlap U i j, z.val = x ∧ z.val = y) ↔ _
  constructor
  · rintro ⟨z, rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr (by simpa [overlap, hij] using z.property)
  · rintro ⟨rfl, h⟩
    refine ⟨⟨x, ?_⟩, rfl, rfl⟩
    rcases h with h | h
    · simp [overlap, h]
    · by_cases hij : i = j <;> simp [overlap, hij, h]

/-- [source] CLS2011 [locator] projection pi in Example 3.0.15.
[relation] the actual continuous fold map sends each chart identically to the original affine point space.
[status] construction [scope] continuity here uses the Zariski topologies. -/
def fold {n : ℕ} (V : Set (Fin n → ℂ))
    (hV : Toric.CLS.Chapter01.IsAffineVariety V) (U : Opens (space V)) :
    ClassicalGluing.gluedSpace (data V hV U) ⟶ space V :=
  Multicoequalizer.desc _ _ (fun _ => 𝟙 _) (by rintro ⟨i, j⟩; ext x; rfl)

/-- [source] CLS2011 [locator] projection pi in Example 3.0.15.
[relation] the constructed fold has exactly the prescribed value on either affine chart.
[status] proved construction [scope] the equality is induced by the actual colimit universal property. -/
theorem fold_chart {n : ℕ} (V : Set (Fin n → ℂ))
    (hV : Toric.CLS.Chapter01.IsAffineVariety V) (U : Opens (space V))
    (i : Fin 2) (x : space V) :
    fold V hV U (ClassicalGluing.chart (data V hV U) i x) = x := by
  have h := Multicoequalizer.π_desc
    (ClassicalGluing.topologicalData (data V hV U)).toGlueData.diagram
    (space V) (fun _ => 𝟙 _) (by rintro ⟨i, j⟩; ext x; rfl) i
  exact congrArg (fun e => e x) h

/-- [source] CLS2011 [locator] affine charts in Example 3.0.15.
[relation] the actual affine line in one coordinate.
[status] definition [scope] points retain their original coordinate function. -/
def line : Set (Fin 1 → ℂ) := Set.univ

/-- [source] CLS2011 [locator] affine charts in Example 3.0.15.
[relation] the whole affine line is algebraic.
[status] proved construction [scope] the vanishing-ideal closure fixes the whole space. -/
theorem line_algebraic : Toric.CLS.Chapter01.IsAffineVariety line := by
  exact le_antisymm (Set.subset_univ _)
    (MvPolynomial.zeroLocus_vanishingIdeal_le Set.univ)

/-- [source] CLS2011 [locator] C* overlap in Example 3.0.15.
[relation] the actual principal open defined by the nonzero coordinate.
[status] construction [scope] its Zariski openness is proved in AffineRegularity. -/
def punctured : Opens (space line) :=
  AffineRegularity.principal line
    (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ line) (MvPolynomial.X 0))

/-- [source] CLS2011 [locator] Example 3.0.15.
[relation] the actual finite affine gluing data for two origins.
[status] construction [scope] all gluing conditions and regular transitions are supplied by proofs. -/
def lineData : ClassicalGluing.Data := data line line_algebraic punctured

/-- [source] CLS2011 [locator] Example 3.0.15.
[relation] the actual topological quotient and its constructed regular-function sheaf.
[status] construction [scope] general affine-chart recovery remains an independent obligation. -/
def complexSpace : ComplexSpace := ClassicalGluing.complexSpace lineData

/-- [source] CLS2011 [locator] two points above zero in Example 3.0.15.
[relation] image of zero under the specified actual chart map.
[status] construction [scope] distinctness is established below. -/
def origin (i : Fin 2) : complexSpace.ringed :=
  ClassicalGluing.chart lineData i ⟨fun _ => 0, Set.mem_univ _⟩

/-- [source] CLS2011 [locator] Example 3.0.15.
[relation] the two constructed origins are distinct in the actual quotient.
[status] proved construction [scope] zero is outside the punctured overlap. -/
theorem origins_distinct : origin 0 ≠ origin 1 := by
  intro h
  have h' := (chart_eq_iff line line_algebraic punctured 0 1
    ⟨fun _ => 0, Set.mem_univ _⟩ ⟨fun _ => 0, Set.mem_univ _⟩).mp h
  rcases h'.2 with h' | h'
  · exact (by decide : (0 : Fin 2) ≠ 1) h'
  · change MvPolynomial.aeval (fun _ : Fin 1 => (0 : ℂ)) (MvPolynomial.X 0) ≠ 0 at h'
    simpa using h'

/-- [source] CLS2011 [locator] projection pi in Example 3.0.15.
[relation] the canonical coordinate projection from the actual quotient to C.
[status] construction [scope] continuity for the classical topology is separately stated below. -/
def projection (x : complexSpace.ringed) : ℂ := fold line line_algebraic punctured x |>.val 0

/-- [source] CLS2011 [locator] classical topology in Example 3.0.15.
[relation] final topology of the two ordinary complex affine-line charts.
[status] construction [scope] distinct from the quotient's existing Zariski topology. -/
def classicalTopology : TopologicalSpace complexSpace.ringed :=
  ⨆ i : Fin 2, TopologicalSpace.coinduced
    (ClassicalGluing.chart lineData i) (inferInstance : TopologicalSpace line)

/-- [source] CLS2011 [locator] projection pi and its fibers in Example 3.0.15.
[relation] a coordinate-compatible continuous projection has one point over nonzero values and two origins over zero.
[status] statement; unproved [scope] existence, continuity and exact fiber descriptions refer to the constructed quotient. -/
def projectionStatement : Prop :=
  (∀ (i : Fin 2) (x : space line), projection (ClassicalGluing.chart lineData i x) = x.val 0) ∧
    @Continuous complexSpace.ringed ℂ classicalTopology inferInstance projection ∧
    (∀ a : ℂ, a ≠ 0 → ∃! x, projection x = a) ∧
    projection ⁻¹' ({0} : Set ℂ) = {origin 0, origin 1}

/-- [source] CLS2011 [locator] failure of Hausdorffness in Example 3.0.15.
[relation] any classical open neighborhoods of the two origins intersect.
[status] statement; unproved [scope] actual final classical topology and actual chart origins. -/
def neighborhoodsIntersectStatement : Prop :=
  ∀ U W : Set complexSpace.ringed,
    @IsOpen complexSpace.ringed classicalTopology U →
    @IsOpen complexSpace.ringed classicalTopology W →
    origin 0 ∈ U → origin 1 ∈ W → (U ∩ W).Nonempty

/-- [source] CLS2011 [locator] Example 3.0.15.
[relation] the actual classical topology is not Hausdorff.
[status] statement; unproved [scope] no substitution of the Zariski topology. -/
def notHausdorffStatement : Prop := ¬ @T2Space complexSpace.ringed classicalTopology

/-- [source] CLS2011 [locator] Example 3.0.15 and Definition 3.0.16.
[relation] after affine-chart recovery the same glued variety has a nonclosed algebraic diagonal.
[status] statement; unproved [scope] no erroneous four-point closure claim is used. -/
def notSeparatedStatement (h : ClassicalGluing.chartRecoveryStatement lineData) : Prop :=
  ¬ IsSeparated (ClassicalGluing.variety lineData h)

end Toric.FullBook.DoubledOrigin
