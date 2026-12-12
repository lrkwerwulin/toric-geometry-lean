module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.Continuous

/-! # The dense-torus closed-image argument used in CLS 5.4.7 -/

@[expose] public section

namespace Toric.FullBook.ClosedImageFromDense

/-- [source] CLS2011 [locator] the last paragraph of the proof of Proposition 5.4.7.
[relation] a continuous map with closed image has image equal to the closure of the image of any dense parameter space.
[status] proved [scope] a statement for actual topological maps, without a hidden properness hypothesis. -/
theorem range_eq_closure {T X Y : Type*} [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y]
    (i : T → X) (f : X → Y) (hi : DenseRange i) (hf : Continuous f) (hc : IsClosed (Set.range f)) :
    Set.range f = closure (Set.range (f ∘ i)) := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, rfl⟩
    have h := image_closure_subset_closure_image (s := Set.range i) hf
    have hx : f x ∈ closure (f '' Set.range i) := h ⟨x, hi x, rfl⟩
    simpa only [Set.range_comp] using hx
  · apply closure_minimal
    · rintro y ⟨t, rfl⟩
      exact ⟨i t, rfl⟩
    · exact hc

open AlgebraicGeometry CategoryTheory

/-- [source] CLS2011; Stacks morphisms [locator] closed-image step in Proposition 5.4.7.
[relation] universally closed scheme morphisms have closed image on the underlying Zariski spaces.
[status] proved [scope] this uses the actual scheme morphism, including its nonclosed points. -/
theorem closed_range {X Y : Scheme} (f : X ⟶ Y) [UniversallyClosed f] : IsClosed (Set.range f) :=
  f.isClosedMap.isClosed_range

/-- [source] CLS2011 [locator] dense-torus and properness proof of Proposition 5.4.7.
[relation] the image of the actual universally closed morphism is the closure of its restriction to a dense scheme morphism.
[status] proved [scope] density and universal closedness are explicit hypotheses. -/
theorem scheme_range_eq_closure {T X Y : Scheme} (i : T ⟶ X) (f : X ⟶ Y)
    (hi : DenseRange i) [UniversallyClosed f] :
    Set.range f = closure (Set.range (i ≫ f)) :=
  range_eq_closure i f hi f.continuous (closed_range f)

end Toric.FullBook.ClosedImageFromDense
