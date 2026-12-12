module

public import Toric.FullBook.ToricDualSequences
public import Toric.FullBook.PrimitiveRelations

/-! # Primitive coefficient vectors and their actual numerical curve classes -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements
open scoped BigOperators Classical

namespace Toric.FullBook.PrimitiveNumericalRelations

variable {n : ℕ} (fan : FiniteRationalFan n) (R : RayEnumeration fan)

/-- [source] CLS2011 [locator] primitive relation in Definition 6.4.10, generalizing the recall before 7.3.6.
[relation] EVERY original primitive collection in the ORIGINAL complete simplicial fan has its actual minimal-cone relation with positive rational coefficients and exact original vector equation.
[status] statement; unproved [scope] the native Relation already fixes the original minimal cone, rays and equation. Smoothness is not added to the simplicial source domain. -/
def relationExistenceStatement : Prop := ToricDivisors.IsSimplicial fan → IsComplete fan →
  ∀ P : Finset (Fin R.count), CoxRing.IsPrimitiveCollection R P →
    Nonempty (PrimitiveRelations.Relation fan R P)

/-- [source] CLS2011 [locator] the unique minimal gamma in Definition 6.4.10.
[relation] ANY two original native primitive-relation witnesses for the SAME original collection have the SAME original minimal cone.
[status] proved [scope] uniqueness follows from actual minimum containment, without an assumed coordinate identification. -/
theorem cone_unique (P : Finset (Fin R.count)) (q t : PrimitiveRelations.Relation fan R P) :
    q.cone = t.cone := by
  apply Subtype.ext
  exact le_antisymm (q.minimal.2 t.cone t.minimal.1) (t.minimal.2 q.cone q.minimal.1)

/-- [source] CLS2011 [locator] r(P), equation (6.4.8) in Definition 6.4.10.
[relation] the ORIGINAL primitive coefficient vector is indicator_P MINUS the original positive gamma coefficient extended by zero off gamma(1).
[status] construction [scope] this yields exactly 1, 1-c_rho, -c_rho and 0 in the four original membership cases. The badly flattened automatic piecewise TeX is preserved and its reading recorded separately. -/
def coefficients (P : Finset (Fin R.count)) (q : PrimitiveRelations.Relation fan R P) :
    Fin R.count → ℝ := fun ρ =>
  (if ρ ∈ P then (1 : ℝ) else 0) -
    (if hρ : ρ ∈ PrimitiveRelations.coneRays fan R q.cone then (q.coefficient ⟨ρ, hρ⟩ : ℝ) else 0)

/-- [source] CLS2011 [locator] the P-only case of equation (6.4.8).
[relation] an ORIGINAL collection ray outside gamma has coefficient one.
[status] proved [scope] exact original finite ray indices. -/
theorem coefficients_collection_only (P : Finset (Fin R.count))
    (q : PrimitiveRelations.Relation fan R P) (ρ : Fin R.count)
    (hP : ρ ∈ P) (hγ : ρ ∉ PrimitiveRelations.coneRays fan R q.cone) :
    coefficients fan R P q ρ = 1 := by simp [coefficients, hP, hγ]

/-- [source] CLS2011 [locator] the overlap case of equation (6.4.8).
[relation] an ORIGINAL ray in BOTH P and gamma has coefficient one MINUS its original positive gamma coefficient.
[status] proved [scope] overlap is retained for simplicial fans; smooth-case disjointness is not imposed here. -/
theorem coefficients_overlap (P : Finset (Fin R.count))
    (q : PrimitiveRelations.Relation fan R P) (ρ : Fin R.count)
    (hP : ρ ∈ P) (hγ : ρ ∈ PrimitiveRelations.coneRays fan R q.cone) :
    coefficients fan R P q ρ = 1 - (q.coefficient ⟨ρ, hγ⟩ : ℝ) := by
  simp [coefficients, hP, hγ]

/-- [source] CLS2011 [locator] the gamma-only case of equation (6.4.8).
[relation] an ORIGINAL gamma ray outside P has the NEGATIVE original gamma coefficient.
[status] proved [scope] the sign is the original left-minus-right relation sign. -/
theorem coefficients_cone_only (P : Finset (Fin R.count))
    (q : PrimitiveRelations.Relation fan R P) (ρ : Fin R.count)
    (hP : ρ ∉ P) (hγ : ρ ∈ PrimitiveRelations.coneRays fan R q.cone) :
    coefficients fan R P q ρ = -(q.coefficient ⟨ρ, hγ⟩ : ℝ) := by
  simp [coefficients, hP, hγ]

/-- [source] CLS2011 [locator] the remaining case of equation (6.4.8).
[relation] an ORIGINAL ray outside both P and gamma has coefficient zero.
[status] proved [scope] no spurious support is introduced. -/
theorem coefficients_outside (P : Finset (Fin R.count))
    (q : PrimitiveRelations.Relation fan R P) (ρ : Fin R.count)
    (hP : ρ ∉ P) (hγ : ρ ∉ PrimitiveRelations.coneRays fan R q.cone) :
    coefficients fan R P q ρ = 0 := by simp [coefficients, hP, hγ]

/-- [source] CLS2011 [locator] uniqueness of the original coefficient expression in Definition 6.4.10.
[relation] original complete simplicial fan relations for the SAME P give the SAME full original coefficient vector.
[status] statement; unproved [scope] the actual minimal cone is already proved unique; the coefficient uniqueness retains the original simplicial-complete domain. -/
def coefficientUniquenessStatement : Prop := ToricDivisors.IsSimplicial fan → IsComplete fan →
  ∀ (P : Finset (Fin R.count)) (q t : PrimitiveRelations.Relation fan R P),
    coefficients fan R P q = coefficients fan R P t

/-- [source] CLS2011 [locator] the paragraph after Definition 6.4.10 and Exercise 6.4.3.
[relation] EVERY original overlap coefficient is strictly less than one in the complete simplicial fan.
[status] statement; unproved [scope] overlap remains permitted; only the smooth source specialization forces disjointness. -/
def overlapBoundStatement : Prop := ToricDivisors.IsSimplicial fan → IsComplete fan →
  ∀ (P : Finset (Fin R.count)) (q : PrimitiveRelations.Relation fan R P)
    (ρ : Fin R.count), ρ ∈ P →
      ∀ hγ : ρ ∈ PrimitiveRelations.coneRays fan R q.cone, q.coefficient ⟨ρ, hγ⟩ < 1

/-- [source] CLS2011 [locator] P is determined by the positive entries after Definition 6.4.10.
[relation] the strictly positive entries of the ORIGINAL coefficient vector are EXACTLY the ORIGINAL primitive collection.
[status] statement; unproved [scope] all four original membership cases are retained, including overlap. -/
def positiveSupportStatement : Prop := ToricDivisors.IsSimplicial fan → IsComplete fan →
  ∀ (P : Finset (Fin R.count)) (q : PrimitiveRelations.Relation fan R P) (ρ : Fin R.count),
    0 < coefficients fan R P q ρ ↔ ρ ∈ P

/-- [source] CLS2011 [locator] sum b_rho u_rho=0 after equation (6.4.8).
[relation] the already constructed ORIGINAL coefficient vector belongs to the ACTUAL original ray-sum kernel.
[status] statement; unproved [scope] no arbitrary kernel vector or numerical curve is supplied; this exact zero identity is concluded in definitionStatement. -/
def kernelStatement (P : Finset (Fin R.count)) (q : PrimitiveRelations.Relation fan R P) : Prop :=
  ToricRayClasses.alphaStar fan R (coefficients fan R P q) = 0

variable (h : HasColimit (chartDiagram ℂ fan)) (G : ToricAmbientVarieties.Geometry fan h)
variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G))
variable [IsIntegral (ToricAmbientVarieties.ambient fan h G).scheme]
variable (D : ToricDualSequences.Data fan h G R K) (E : ToricDualSequences.Exactness fan h G R K D)

/-- [source] CLS2011 [locator] r(P) as an ACTUAL N_1(X) class after Definition 6.4.10.
[relation] the inverse of the CONSTRUCTED original intersection-coordinate isomorphism gives the ACTUAL numerical curve class of the original primitive coefficient vector.
[status] construction conditional on the exact original sequence and coefficient zero proof [scope] the zero proof is a conclusion of definitionStatement. No arbitrary curve-class map or abstract relation space is substituted. -/
def primitiveClass (P : Finset (Fin R.count)) (q : PrimitiveRelations.Relation fan R P)
    (hk : kernelStatement fan R P q) :
    NumericalSpaces.CurveSpace (ToricAmbientVarieties.ambient fan h G) K :=
  ToricDualSequences.classOfRelation fan h G R K D E ⟨coefficients fan R P q, hk⟩

/-- [source] CLS2011 [locator] the intersection coordinates of r(P) after Definition 6.4.10.
[relation] the CONSTRUCTED actual primitive numerical class has EXACTLY the original coefficient vector under the actual beta-star intersection map.
[status] proved conditional on the exact original sequence and zero proof [scope] identifies every actual original coordinate, not just an abstract vector-space isomorphism. -/
theorem primitiveClass_coefficients (P : Finset (Fin R.count))
    (q : PrimitiveRelations.Relation fan R P) (hk : kernelStatement fan R P q) :
    ToricRayClasses.betaStar fan h G R K D.rays D.intersection
      (primitiveClass fan R h G K D E P q hk) = coefficients fan R P q :=
  ToricDualSequences.classOfRelation_coefficients fan h G R K D E _

/-- [source] CLS2011 [locator] well-defined original numerical r(P) in Definition 6.4.10.
[relation] changing ONLY the zero-kernel proof does not change the ACTUAL original numerical class.
[status] proved [scope] the coefficient vector and actual inverse intersection-coordinate map remain fixed. -/
theorem primitiveClass_proof_independence (P : Finset (Fin R.count))
    (q : PrimitiveRelations.Relation fan R P) (hk ht : kernelStatement fan R P q) :
    primitiveClass fan R h G K D E P q hk = primitiveClass fan R h G K D E P q ht := rfl

/-- [source] CLS2011 [locator] Definition 6.4.10, with the actual prior sequence of Proposition 6.4.1.
[relation] every original primitive collection has an original positive minimal-cone relation, every original coefficient vector has its zero proof, and its CONSTRUCTED numerical class has the original intersection coordinates.
[status] statement; unproved [scope] relation and kernel existence are conclusions, preventing empty-witness or arbitrary-numerical-class substitutions. -/
def definitionConclusions : Prop :=
  (∀ P : Finset (Fin R.count), CoxRing.IsPrimitiveCollection R P →
    Nonempty (PrimitiveRelations.Relation fan R P)) ∧
  ∀ (P : Finset (Fin R.count)) (q : PrimitiveRelations.Relation fan R P),
    ∃ hk : kernelStatement fan R P q,
      ToricRayClasses.betaStar fan h G R K D.rays D.intersection
        (primitiveClass fan R h G K D E P q hk) = coefficients fan R P q

/-- [source] CLS2011 [locator] Definition 6.4.10 in its original complete simplicial domain.
[relation] all original primitive relations and their actual original numerical-class construction exist with the exact prescribed coefficient values.
[status] statement; unproved [scope] the PRIOR actual dual sequence is explicit; no complete-simplicial hypothesis is dropped or replaced by smoothness. -/
def definitionStatement : Prop := ToricDivisors.IsSimplicial fan → IsComplete fan →
  definitionConclusions fan R h G K D E

/-- [source] CLS2011 [locator] r(P) generators in Theorem 6.4.11.
[relation] the ACTUAL original numerical classes of ALL original primitive collections, constructed through the FIXED original beta-star inverse and original coefficient vectors.
[status] construction [scope] all zero proofs concern the original coefficient vector; their existence is a conclusion in the theorem target. -/
def primitiveClasses : Set (NumericalSpaces.CurveSpace (ToricAmbientVarieties.ambient fan h G) K) :=
  {z | ∃ P : Finset (Fin R.count), ∃ q : PrimitiveRelations.Relation fan R P,
    ∃ hk : kernelStatement fan R P q, primitiveClass fan R h G K D E P q hk = z}

/-- [source] CLS2011 [locator] the sum of nonnegative primitive rays in Theorem 6.4.11.
[relation] the ACTUAL nonnegative real span of the already constructed original primitive numerical classes.
[status] construction [scope] takes place in the original numerical curve tensor space, not the bare coefficient relation space. -/
def primitiveCone : PointedCone ℝ (NumericalSpaces.CurveSpace (ToricAmbientVarieties.ambient fan h G) K) :=
  Submodule.span (Nonneg ℝ) (primitiveClasses fan R h G K D E)

/-- [source] CLS2011 [locator] Theorem 6.4.11.
[relation] for the ORIGINAL projective simplicial toric variety, all original primitive numerical classes exist with their exact original coefficient coordinates and the ACTUAL Mori cone equals their ACTUAL nonnegative span.
[status] statement; unproved [scope] original projectivity and simpliciality are retained; primitive classes are the already constructed beta-star inverse values, not arbitrary generators. -/
def moriGenerationStatement : Prop := ToricDivisors.IsSimplicial fan →
  ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ fan h) →
    definitionConclusions fan R h G K D E ∧
    NefMoriCones.moriCone (ToricAmbientVarieties.ambient fan h G) K = primitiveCone fan R h G K D E

/-- [source] CLS2011 [locator] Definition 6.4.10 and Theorem 6.4.11 on the ORIGINAL fan.
[relation] original geometry is supplied, and the ACTUAL numerical context/dual sequence/primitive construction are conclusions only under their respective complete-simplicial or projective-simplicial source hypotheses.
[status] statement; unproved [scope] no exact sequence or Q-Cartier ray lift is demanded for a nonsimplicial fan outside the source theorem domain. -/
def originalInputStatement : Prop := ∃ h : HasColimit (chartDiagram ℂ fan),
  ∃ G : ToricAmbientVarieties.Geometry fan h,
    letI : IsIntegral (ToricAmbientVarieties.ambient fan h G).scheme :=
      (ToricAmbientVarieties.ambient fan h G).integral
    (ToricDivisors.IsSimplicial fan → IsComplete fan →
      ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G),
        ∃ D : ToricDualSequences.Data fan h G R K, ∃ E : ToricDualSequences.Exactness fan h G R K D,
          definitionConclusions fan R h G K D E) ∧
    (ToricDivisors.IsSimplicial fan → ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ fan h) →
      ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G),
        ∃ D : ToricDualSequences.Data fan h G R K, ∃ E : ToricDualSequences.Exactness fan h G R K D,
          definitionConclusions fan R h G K D E ∧
            NefMoriCones.moriCone (ToricAmbientVarieties.ambient fan h G) K = primitiveCone fan R h G K D E)

end Toric.FullBook.PrimitiveNumericalRelations
