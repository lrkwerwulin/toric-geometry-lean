module
public import Toric.FanSchemeStatements
public import Toric.OrbitConeStatements
public import Toric.PrincipalDivisorStatements
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Ray cycles and rational characters on the actual glued fan scheme

The affine ray prime is constructed in OrbitConeStatements. This module maps
that actual point into the fan colimit and forms finite algebraic cycles on
its scheme points. Codimension, distinctness and the boundary identification
are separate targets. The colimit-existence proof remains a visible input.

A Laurent character becomes an actual rational function through the torus
open immersion, its section-ring isomorphism and the existing function-field
map. Open immersion and integrality are explicit hypotheses of that step.
No canonical-sheaf identity or Fano conclusion is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace Toric.ToricBoundaryStatements

open FanoMirrorStatements PolytopeSupportStatements FanSchemeStatements
open ConeMorphismStatements OrbitConeStatements ConeFaceStatements

attribute [local instance] Classical.propDecidable

universe u
variable {n : ℕ}

/-- A ray of the given enumeration as an actual cone of the fan.

[source] CLS2011
[locator] Section 4.1 opening, p.170; Theorem 3.2.6(b,d), pp.119-121.
[relation] derived
[status] definition; actual object, map or predicate.
[scope] Membership is proved from the enumeration specification; no separate arbitrary ray set is introduced.
-/
def rayIndex (fan : FiniteRationalFan n) (R : RayEnumeration fan) (i : Fin R.count) :
    ConeIndex fan :=
  ⟨rayOf (R.vector i), ((R.ray_iff _).mpr ⟨i, rfl⟩).1⟩

/-- The actual generic-prime candidate in the ray chart.

[source] CLS2011
[locator] Section 4.1 opening, p.170; Theorem 3.2.6(b,d), pp.119-121.
[relation] ring-generalized scheme construction
[status] definition; actual object, map or predicate.
[scope] The prime comes from the already constructed monomial projection. Its codimension is not assumed.
-/
def rayLocalPoint (k : Type u) [CommRing k] [IsDomain k]
    (fan : FiniteRationalFan n) (R : RayEnumeration fan) (i : Fin R.count) :
    (chartDiagram k fan).obj (rayIndex fan R i) :=
  orbitSchemePoint k (fan.rational _ (rayIndex fan R i).property) le_rfl

/-- The image of the actual affine ray prime in the glued fan scheme.

[source] CLS2011
[locator] Section 4.1 opening, p.170; Theorem 3.2.6(b,d), pp.119-121.
[relation] ring-generalized scheme construction
[status] definition; actual object, map or predicate.
[scope] Only the explicit colimit-existence witness is used to construct this point.
-/
def rayPoint (k : Type u) [CommRing k] [IsDomain k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan))
    (R : RayEnumeration fan) (i : Fin R.count) : gluedFanScheme k fan h :=
  chartInclusion k fan h (rayIndex fan R i) (rayLocalPoint k fan R i)

/-- The singleton algebraic cycle at a ray point.

[source] CLS2011
[locator] Section 4.1 opening, p.170; Theorem 3.2.6(b,d), pp.119-121.
[relation] ring-generalized scheme construction
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/AlgebraicCycle/Basic.lean, AlgebraicCycle and weilDivisors; Mathlib/Topology/LocallyFinsupp.lean, Function.locallyFinsuppWithin.single.
[relation] reuse of actual scheme-cycle definitions
[status] definition; actual object, map or predicate.
[scope] It is an actual locally finitely supported function on scheme points, before the codimension-one theorem.
-/
def rayCycle (k : Type u) [CommRing k] [IsDomain k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan))
    (R : RayEnumeration fan) (i : Fin R.count) : AlgebraicCycle (gluedFanScheme k fan h) ℤ :=
  Function.locallyFinsuppWithin.single (rayPoint k fan h R i) 1

/-- The finite scheme cycle defined by the actual ray coefficients.

[source] CLS2011
[locator] Section 4.1, invariant Weil divisor group, p.172; Exercise 4.1.1, p.175.
[relation] ring-generalized scheme construction
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/AlgebraicCycle/Basic.lean, AlgebraicCycle and weilDivisors; Mathlib/Topology/LocallyFinsupp.lean, Function.locallyFinsuppWithin.single.
[relation] reuse of actual scheme-cycle definitions
[status] definition; actual object, map or predicate.
[scope] Finite summation supplies local finite support; no support axiom or hLF parameter is required.
-/
def coefficientCycle (k : Type u) [CommRing k] [IsDomain k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan))
    (R : RayEnumeration fan) (a : DivisorCoefficients R) :
    AlgebraicCycle (gluedFanScheme k fan h) ℤ :=
  ∑ i, Function.locallyFinsuppWithin.single (rayPoint k fan h R i) (a i)

/-- The coefficient of the constructed cycle at any actual scheme point.

[source] CLS2011
[locator] Section 4.1 opening, p.170; Theorem 3.2.6(b,d), pp.119-121.
[relation] ring-generalized scheme construction
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/AlgebraicCycle/Basic.lean, AlgebraicCycle and weilDivisors; Mathlib/Topology/LocallyFinsupp.lean, Function.locallyFinsuppWithin.single.
[relation] reuse of actual scheme-cycle definitions
[status] proved; supporting construction law.
[scope] The formula retains possible point collisions until ray-point injectivity is proved.
-/
theorem coefficientCycle_apply (k : Type u) [CommRing k] [IsDomain k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan))
    (R : RayEnumeration fan) (a : DivisorCoefficients R) (x : gluedFanScheme k fan h) :
    coefficientCycle k fan h R a x = ∑ i, if x = rayPoint k fan h R i then a i else 0 := by
  classical
  simp [coefficientCycle, Function.locallyFinsuppWithin.coe_sum, Pi.single_apply]

/-- The actual additive map from invariant coefficient vectors to scheme cycles.

[source] CLS2011
[locator] Section 4.1 opening, p.170; Theorem 3.2.6(b,d), pp.119-121.
[relation] ring-generalized scheme construction
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/AlgebraicCycle/Basic.lean, AlgebraicCycle and weilDivisors; Mathlib/Topology/LocallyFinsupp.lean, Function.locallyFinsuppWithin.single.
[relation] reuse of actual scheme-cycle definitions
[status] definition; actual object, map or predicate.
[scope] Additivity is proved directly; injectivity and Weil support are independent geometric conclusions.
-/
def coefficientCycleHom (k : Type u) [CommRing k] [IsDomain k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan))
    (R : RayEnumeration fan) : DivisorCoefficients R →+ AlgebraicCycle (gluedFanScheme k fan h) ℤ where
  toFun := coefficientCycle k fan h R
  map_zero' := by
    ext x
    simp [coefficientCycle_apply]
  map_add' a b := by
    ext x
    simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, coefficientCycle_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> simp

/-- The actual reduced-coefficient ray boundary cycle.

[source] CLS2011
[locator] Section 4.1 opening, p.170; Theorem 3.2.6(b,d), pp.119-121.
[relation] ring-generalized scheme construction
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/AlgebraicCycle/Basic.lean, AlgebraicCycle and weilDivisors; Mathlib/Topology/LocallyFinsupp.lean, Function.locallyFinsuppWithin.single.
[relation] reuse of actual scheme-cycle definitions
[status] definition; actual object, map or predicate.
[scope] The name refers to the candidate sum of ray cycles; its geometric support and anticanonical interpretation are not built in.
-/
def boundaryCycle (k : Type u) [CommRing k] [IsDomain k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan))
    (R : RayEnumeration fan) : AlgebraicCycle (gluedFanScheme k fan h) ℤ :=
  coefficientCycle k fan h R (fun _ => 1)

/-- The actual closed subset determined by the generic ray point.

[source] CLS2011
[locator] Section 4.1 opening, p.170; Theorem 3.2.6(b,d), pp.119-121.
[relation] ring-generalized scheme construction
[status] definition; actual object, map or predicate.
[scope] This is topological closure of a scheme point; no unrelated prime-divisor type is supplied.
-/
def rayClosedSet (k : Type u) [CommRing k] [IsDomain k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan))
    (R : RayEnumeration fan) (i : Fin R.count) : Set (gluedFanScheme k fan h) :=
  closure {rayPoint k fan h R i}

/-- The union of the actual ray-point closures.

[source] CLS2011
[locator] Section 4.1 opening, p.170; Theorem 3.2.6(b,d), pp.119-121.
[relation] ring-generalized scheme construction
[status] definition; actual object, map or predicate.
[scope] This geometric closed-set support is distinguished from the locallyFinsupp support consisting only of generic points.
-/
def boundaryClosedSet (k : Type u) [CommRing k] [IsDomain k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan))
    (R : RayEnumeration fan) : Set (gluedFanScheme k fan h) :=
  ⋃ i, rayClosedSet k fan h R i

/-- The actual affine torus scheme of the coordinate character lattice.

[source] CLS2011
[locator] Example 1.1.13, p.17, the character-lattice coordinate ring of the torus.
[relation] ring-generalized scheme construction
[status] definition; actual object, map or predicate.
[scope] This is a Scheme, distinct from the preexisting Torus type of k-valued unit coordinates.
-/
abbrev torusScheme (k : Type u) [CommRing k] (n : ℕ) : Scheme.{u} :=
  Spec (CommRingCat.of (AddMonoidAlgebra k (Lattice n)))

/-- The actual torus-to-fan morphism through the zero-cone chart.

[source] CLS2011
[locator] Theorem 3.1.5 and gluing construction, pp.106-108.
[relation] ring-generalized scheme construction
[status] definition; actual object, map or predicate.
[scope] The scheme map exists with the explicit colimit witness; openness is stated separately.
-/
def fanTorusInclusion (k : Type u) [CommRing k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan)) :
    torusScheme k n ⟶ gluedFanScheme k fan h :=
  torusInclusion (k := k) (fan.rational ⊥ fan.zero_mem).dualAffineSemigroup ≫
    chartInclusion k fan h (zeroIndex fan)

/-- Every constructed global ray point has codimension one.

[source] CLS2011
[locator] Section 4.1 opening, p.170; Theorem 3.2.6(b,d), pp.119-121.
[relation] field-generalized scheme target
[status] statement; target proposition defined, no proof supplied.
[scope] This is the actual scheme-point coheight criterion needed to obtain Weil divisors.
-/
def rayCodimensionStatement (k : Type u) [Field k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan))
    (R : RayEnumeration fan) : Prop :=
  ∀ i, Order.coheight (rayPoint k fan h R i) = 1

/-- Different enumerated fan rays give different scheme points.

[source] CLS2011
[locator] Section 4.1 opening, p.170; Theorem 3.2.6(b,d), pp.119-121.
[relation] field-generalized scheme target
[status] statement; target proposition defined, no proof supplied.
[scope] Ray vector injectivity alone does not establish this geometric conclusion.
-/
def rayPointInjectivityStatement (k : Type u) [Field k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan))
    (R : RayEnumeration fan) : Prop := Function.Injective (rayPoint k fan h R)

/-- The constructed coefficient cycle is supported in codimension one.

[source] CLS2011
[locator] Section 4.1 opening, p.170; Theorem 3.2.6(b,d), pp.119-121.
[relation] field-generalized scheme target
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/AlgebraicCycle/Basic.lean, AlgebraicCycle and weilDivisors; Mathlib/Topology/LocallyFinsupp.lean, Function.locallyFinsuppWithin.single.
[relation] reuse of actual scheme-cycle definitions
[status] statement; target proposition defined, no proof supplied.
[scope] Uses the actual Mathlib Weil predicate, without assuming it in the definition of the cycle.
-/
def coefficientCycleWeilStatement (k : Type u) [Field k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan))
    (R : RayEnumeration fan) (a : DivisorCoefficients R) : Prop :=
  AlgebraicCycle.IsWeilDivisor (coefficientCycle k fan h R a)

/-- The separate ray-codimension theorem suffices to prove Weil support of every coefficient cycle.

[source] CLS2011
[locator] Section 4.1 opening, p.170; Theorem 3.2.6(b,d), pp.119-121.
[relation] field-generalized scheme construction
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/AlgebraicCycle/Basic.lean, AlgebraicCycle and weilDivisors; Mathlib/Topology/LocallyFinsupp.lean, Function.locallyFinsuppWithin.single.
[relation] reuse of actual scheme-cycle definitions
[status] proved; supporting construction law.
[scope] The codimension theorem is an explicit argument; the finite-support/additive step is actually proved.
-/
theorem coefficientCycle_isWeil_of_rayCodimension (k : Type u) [Field k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan))
    (R : RayEnumeration fan) (hc : rayCodimensionStatement k fan h R)
    (a : DivisorCoefficients R) :
    AlgebraicCycle.IsWeilDivisor (coefficientCycle k fan h R a) := by
  change coefficientCycle k fan h R a ∈ AlgebraicCycle.weilDivisors _ ℤ
  apply AddSubgroup.sum_mem
  intro i hi
  exact AlgebraicCycle.isWeilDivisor_single (hc i) (a i)

/-- The actual Weil divisor obtained once the explicit codimension target is discharged.

[source] CLS2011
[locator] Section 4.1 opening, p.170; Theorem 3.2.6(b,d), pp.119-121.
[relation] field-generalized scheme construction
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/AlgebraicCycle/Basic.lean, AlgebraicCycle and weilDivisors; Mathlib/Topology/LocallyFinsupp.lean, Function.locallyFinsuppWithin.single.
[relation] reuse of actual scheme-cycle definitions
[status] definition; actual object, map or predicate.
[scope] No opaque certificate substitutes for the ray points or cycle; the missing theorem is named in the input type.
-/
def coefficientWeilDivisor (k : Type u) [Field k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan))
    (R : RayEnumeration fan) (hc : rayCodimensionStatement k fan h R)
    (a : DivisorCoefficients R) : AlgebraicCycle.weilDivisors (gluedFanScheme k fan h) ℤ :=
  ⟨coefficientCycle k fan h R a, coefficientCycle_isWeil_of_rayCodimension k fan h R hc a⟩

/-- The geometric cycle recovers each prescribed ray coefficient.

[source] CLS2011
[locator] Section 4.1 opening, p.170; Theorem 3.2.6(b,d), pp.119-121.
[relation] field-generalized scheme target
[status] statement; target proposition defined, no proof supplied.
[scope] This relies on distinctness of the actual ray points and is not definitionally true.
-/
def coefficientAtRayStatement (k : Type u) [Field k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan))
    (R : RayEnumeration fan) (a : DivisorCoefficients R) : Prop :=
  ∀ i, coefficientCycle k fan h R a (rayPoint k fan h R i) = a i

/-- The invariant coefficient map into actual scheme cycles is injective.

[source] CLS2011
[locator] Section 4.1 opening, p.170; Theorem 3.2.6(b,d), pp.119-121.
[relation] field-generalized scheme target
[status] statement; target proposition defined, no proof supplied.
[scope] A genuine comparison target between combinatorial vectors and geometric cycles.
-/
def coefficientCycleInjectivityStatement (k : Type u) [Field k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan))
    (R : RayEnumeration fan) : Prop := Function.Injective (coefficientCycleHom k fan h R)

/-- The torus morphism is an open immersion into the glued fan scheme.

[source] CLS2011
[locator] Theorem 3.1.5, pp.107-108.
[relation] field-generalized scheme target
[status] statement; target proposition defined, no proof supplied.
[scope] This target supplies the typeclass hypothesis later used by rational character constructions.
-/
def fanTorusOpenImmersionStatement (k : Type u) [Field k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan)) : Prop :=
  IsOpenImmersion (fanTorusInclusion k fan h)

/-- The actual torus morphism has dense image.

[source] CLS2011
[locator] Theorem 3.1.5, pp.107-108.
[relation] field-generalized scheme target
[status] statement; target proposition defined, no proof supplied.
[scope] Density concerns scheme points and is independent of the open-immersion target.
-/
def fanTorusDenseStatement (k : Type u) [Field k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan)) : Prop :=
  DenseRange (fanTorusInclusion k fan h)

/-- The complement of the torus is the union of the ray-divisor closures.

[source] CLS2011
[locator] Proposition 4.1.2, proof, p.171; Theorem 3.2.6, p.119.
[relation] field-generalized scheme target
[status] statement; target proposition defined, no proof supplied.
[scope] Uses closures, not the discrete generic-point support of the algebraic cycle.
-/
def boundaryComplementStatement (k : Type u) [Field k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan))
    (R : RayEnumeration fan) : Prop :=
  boundaryClosedSet k fan h R = (Set.range (fanTorusInclusion k fan h))ᶜ

/-- The actual Laurent character unit, with its inverse explicitly constructed.

[source] CLS2011
[locator] Section 1.1, semigroup-algebra multiplication immediately before Example 1.1.12, p.17; equation (1.1.1), p.11.
[relation] ring-generalized scheme construction
[status] definition; actual object, map or predicate.
[scope] Works over any commutative coefficient ring; no rational-function choice is needed yet.
-/
def laurentCharacterUnit (k : Type u) [CommRing k] (m : Lattice n) :
    (AddMonoidAlgebra k (Lattice n))ˣ where
  val := chi m
  inv := chi (-m)
  val_inv := by rw [← chi_add, add_neg_cancel, chi_zero]
  inv_val := by rw [← chi_add, neg_add_cancel, chi_zero]

/-- The actual homomorphism from Laurent polynomials to the function field of an integral scheme with an open torus.

[source] CLS2011
[locator] Section 4.1, before Proposition 4.1.1, p.171.
[relation] field-generalized scheme construction
[source] Mathlib401d
[locator] Mathlib/AlgebraicGeometry/Scheme.lean, ΓSpecIso; Mathlib/AlgebraicGeometry/OpenImmersion.lean, Scheme.Hom.appIso; Mathlib/AlgebraicGeometry/FunctionField.lean, Scheme.germToFunctionField.
[relation] composition of existing section-ring and function-field maps
[status] definition; actual object, map or predicate.
[scope] The map uses the actual affine global-section isomorphism, open-immersion section isomorphism and function-field map. A nonempty image-open witness is constructed.
-/
def rationalLaurentMap (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X]
    (j : torusScheme k n ⟶ X) [IsOpenImmersion j] :
    AddMonoidAlgebra k (Lattice n) →+* X.functionField := by
  let t : torusScheme k n := Classical.choice (inferInstance : Nonempty (torusScheme k n))
  letI : Nonempty (j ''ᵁ (⊤ : (torusScheme k n).Opens)) :=
    ⟨⟨j t, ⟨t, trivial, rfl⟩⟩⟩
  exact ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k (Lattice n)))).inv ≫
    (j.appIso ⊤).inv ≫ X.germToFunctionField (j ''ᵁ ⊤)).hom

/-- A character as an actual nonzero rational function on the target scheme.

[source] CLS2011
[locator] Proposition 4.1.2, p.171.
[relation] field-generalized scheme construction
[status] definition; actual object, map or predicate.
[scope] The unit is transported by a constructed ring homomorphism; it is not an unspecified rational function satisfying a desired divisor formula.
-/
def rationalCharacterUnit (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X]
    (j : torusScheme k n ⟶ X) [IsOpenImmersion j] (m : Lattice n) : X.functionFieldˣ :=
  Units.map (rationalLaurentMap k j).toMonoidHom (laurentCharacterUnit k m)

/-- Rational characters multiply according to addition in the character lattice.

[source] CLS2011
[locator] Section 1.1, semigroup-algebra multiplication immediately before Example 1.1.12, p.17; equation (1.1.1), p.11.
[relation] field-generalized scheme construction
[status] proved; supporting construction law.
[scope] A supporting homomorphism law for the actual transported units.
-/
theorem rationalCharacterUnit_add (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X]
    (j : torusScheme k n ⟶ X) [IsOpenImmersion j] (m l : Lattice n) :
    rationalCharacterUnit k j (m + l) = rationalCharacterUnit k j m * rationalCharacterUnit k j l := by
  apply Units.ext
  change rationalLaurentMap k j (chi (m + l)) =
    rationalLaurentMap k j (chi m) * rationalLaurentMap k j (chi l)
  rw [chi_add, map_mul]

/-- The order of an actual rational character at the actual ray point is its lattice pairing.

[source] CLS2011
[locator] Proposition 4.1.1, p.171.
[relation] field-generalized scheme reformulation
[status] statement; target proposition defined, no proof supplied.
[scope] Integrality, local Noetherianity and torus openness remain explicit hypotheses; the formula is not built into the rational character or ray point.
-/
def characterOrderAtRayStatement (k : Type u) [Field k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan))
    (R : RayEnumeration fan) [IsIntegral (gluedFanScheme k fan h)]
    [IsLocallyNoetherian (gluedFanScheme k fan h)]
    [IsOpenImmersion (fanTorusInclusion k fan h)] (m : Lattice n) : Prop :=
  ∀ i, Scheme.ord (rationalCharacterUnit k (fanTorusInclusion k fan h) m :
    (gluedFanScheme k fan h).functionField) (rayPoint k fan h R i) = pairing m (R.vector i)

/-- The principal-divisor coefficient function of a character equals the finite ray cycle at every scheme point.

[source] CLS2011
[locator] Proposition 4.1.2, p.171.
[relation] field-generalized scheme reformulation
[status] statement; target proposition defined, no proof supplied.
[scope] The pointwise formulation supplies both ray coefficients and vanishing away from ray points. It does not presuppose the still separate general local-finiteness theorem.
-/
def characterDivisorFormulaStatement (k : Type u) [Field k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan))
    (R : RayEnumeration fan) [IsIntegral (gluedFanScheme k fan h)]
    [IsLocallyNoetherian (gluedFanScheme k fan h)]
    [IsOpenImmersion (fanTorusInclusion k fan h)] (m : Lattice n) : Prop :=
  ∀ x : gluedFanScheme k fan h,
    Scheme.ord (rationalCharacterUnit k (fanTorusInclusion k fan h) m :
      (gluedFanScheme k fan h).functionField) x =
        coefficientCycle k fan h R (principalCoefficients R m) x

/-- The actual principal algebraic cycle of a character agrees with its constructed invariant coefficient cycle.

[source] CLS2011
[locator] Proposition 4.1.2, p.171.
[relation] field-generalized scheme reformulation
[status] statement; target proposition defined, no proof supplied.
[scope] This is the cycle-valued interface to the pointwise formula; the principal-cycle local-finiteness proof is explicit.
-/
def characterPrincipalCycleStatement (k : Type u) [Field k]
    (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram k fan))
    (R : RayEnumeration fan) [IsIntegral (gluedFanScheme k fan h)]
    [IsLocallyNoetherian (gluedFanScheme k fan h)]
    [IsOpenImmersion (fanTorusInclusion k fan h)] (m : Lattice n)
    (hLF : LocallyFiniteSupport (PrincipalDivisorStatements.orderFunction
      (rationalCharacterUnit k (fanTorusInclusion k fan h) m))) : Prop :=
  PrincipalDivisorStatements.principalCycle
    (rationalCharacterUnit k (fanTorusInclusion k fan h) m) hLF =
      coefficientCycle k fan h R (principalCoefficients R m)

end Toric.ToricBoundaryStatements
