module
public import Toric.PrzyjalkowskiRelativeCohomologyStatements
public import Toric.PrzyjalkowskiMixedHodgeStatements

/-!
# Rational and complex coefficients in actual relative singular cohomology

The source and target are the cohomology of the actual dual singular cochain
complexes of the same topological pair.  Scalar extension is the actual tensor
product over Q.  Finite dimensionality over Q is required because scalar
extension need not commute with an infinite-dimensional algebraic dual.
These are comparison targets, not a construction of a canonical natural
comparison map and not an assertion about arbitrary preselected equivalences.
-/

@[expose] public noncomputable section
open scoped TensorProduct
namespace Toric.PrzyjalkowskiCoefficientComparisonStatements
open PrzyjalkowskiRelativeMonodromyStatements PrzyjalkowskiRelativeCohomologyStatements

/--
[source] Hatcher2002; Mathlib401d
[locator] Hatcher Section 3.1, field-coefficient universal coefficient discussion, pp.198-199; scalar extension of the free singular chain complex over a field
[relation] Compares actual rational relative cohomology after tensoring with C with actual complex relative cohomology.
[status] statement
[scope] The rational cohomology group is finite dimensional; only existence of a complex-linear equivalence is stated, with no unsupported canonical-naturality claim.
-/
def relativeComplexCoefficientComparisonStatement (P : TopologicalPair) (i : ℕ)
    (_hf : FiniteDimensional ℚ (relativeCohomology ℚ P i)) : Prop :=
  Nonempty ((ℂ ⊗[ℚ] (relativeCohomology ℚ P i)) ≃ₗ[ℂ]
    (relativeCohomology ℂ P i))

/--
[source] Hatcher2002; Mathlib401d
[locator] Hatcher Section 3.1, field-coefficient universal coefficient discussion, pp.198-199; dimension under scalar extension
[relation] Justifies using the constructed rational dimensions for the complex relative-cohomology dimensions in the paper.
[status] statement
[scope] The two cohomology objects come from the same actual pair; rational finite dimensionality is the only extra hypothesis.
-/
def relativeCoefficientDimensionStatement (P : TopologicalPair) (i : ℕ)
    (_hf : FiniteDimensional ℚ (relativeCohomology ℚ P i)) : Prop :=
  Module.finrank ℚ (relativeCohomology ℚ P i) =
    Module.finrank ℂ (relativeCohomology ℂ P i)

end Toric.PrzyjalkowskiCoefficientComparisonStatements
