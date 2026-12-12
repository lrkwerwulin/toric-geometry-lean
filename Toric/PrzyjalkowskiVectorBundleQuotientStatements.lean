module
public import Toric.PrzyjalkowskiAffineObstructionStatements
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Actual local groupoids underlying vector-bundle quotients

For a two-term complex E^-1 -> E^0 and a test S-algebra A, objects are
S-linear maps E^-1 -> A. An arrow u -> v is an actual S-linear map t:E^0 -> A
with v=u+t*d. Addition composes arrows; negation gives inverses. Thus the
quotient retains its automorphisms. Its orbit module is the actual cokernel,
and its stabilizer is the actual kernel of precomposition with d.

When E is finite projective this is the affine, trivial-torsor presentation
of [E_1/E_0] in Behrend--Fantechi. This is not silently identified with a
quotient stack: torsors, fppf descent and stackification remain separate.
-/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Toric.PrzyjalkowskiVectorBundleQuotientStatements
open PrzyjalkowskiAffineObstructionStatements
universe u
variable {S : Type u} [CommRing S]

/-- The actual differential on dual points over a test algebra.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Sections 1-2, quotient [E_1/E_0]; Mathlib SymmetricAlgebra.lift
[relation] actual_local_vector_bundle_quotient
[status] proved construction
[scope] Actual affine test-algebra points and arrows. No quotient-stack descent or virtual fundamental cycle is assumed.
-/
def dualDifferentialAt (E : TwoTermModuleComplex S) (A : Type u) [CommRing A] [Algebra S A] :
    (E.zero →ₗ[S] A) →ₗ[S] (E.minusOne →ₗ[S] A) where
  toFun f := f.comp E.differential
  map_add' f g := by ext x; rfl
  map_smul' r f := by ext x; rfl

/-- An actual affine test-algebra point of the degree-one cone.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Sections 1-2, quotient [E_1/E_0]; Mathlib SymmetricAlgebra.lift
[relation] actual_local_vector_bundle_quotient
[status] definition
[scope] Actual affine test-algebra points and arrows. No quotient-stack descent or virtual fundamental cycle is assumed.
-/
structure DualComplexPoint (E : TwoTermModuleComplex S) (A : Type u)
    [CommRing A] [Algebra S A] where
  value : E.minusOne →ₗ[S] A

/-- An actual translation arrow, including its compatibility equation.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Sections 1-2, quotient [E_1/E_0]; Mathlib SymmetricAlgebra.lift
[relation] actual_local_vector_bundle_quotient
[status] definition
[scope] Actual affine test-algebra points and arrows. No quotient-stack descent or virtual fundamental cycle is assumed.
-/
@[ext] structure DualComplexArrow {E : TwoTermModuleComplex S} {A : Type u}
    [CommRing A] [Algebra S A] (x y : DualComplexPoint E A) where
  parameter : E.zero →ₗ[S] A
  equation : y.value = x.value + dualDifferentialAt E A parameter

/-- The actual identity translation.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Sections 1-2, quotient [E_1/E_0]; Mathlib SymmetricAlgebra.lift
[relation] actual_local_vector_bundle_quotient
[status] proved construction
[scope] Actual affine test-algebra points and arrows. No quotient-stack descent or virtual fundamental cycle is assumed.
-/
def dualComplexIdentity {E : TwoTermModuleComplex S} {A : Type u}
    [CommRing A] [Algebra S A] (x : DualComplexPoint E A) : DualComplexArrow x x :=
  ⟨0, by simp⟩

/-- Actual arrow composition is addition of translation parameters.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Sections 1-2, quotient [E_1/E_0]; Mathlib SymmetricAlgebra.lift
[relation] actual_local_vector_bundle_quotient
[status] proved construction
[scope] Actual affine test-algebra points and arrows. No quotient-stack descent or virtual fundamental cycle is assumed.
-/
def dualComplexComposition {E : TwoTermModuleComplex S} {A : Type u}
    [CommRing A] [Algebra S A] {x y z : DualComplexPoint E A}
    (f : DualComplexArrow x y) (g : DualComplexArrow y z) : DualComplexArrow x z :=
  ⟨f.parameter + g.parameter, by rw [g.equation, f.equation, map_add, add_assoc]⟩

/-- The actual inverse translation.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Sections 1-2, quotient [E_1/E_0]; Mathlib SymmetricAlgebra.lift
[relation] actual_local_vector_bundle_quotient
[status] proved construction
[scope] Actual affine test-algebra points and arrows. No quotient-stack descent or virtual fundamental cycle is assumed.
-/
def dualComplexInverse {E : TwoTermModuleComplex S} {A : Type u}
    [CommRing A] [Algebra S A] {x y : DualComplexPoint E A}
    (f : DualComplexArrow x y) : DualComplexArrow y x :=
  ⟨-f.parameter, by rw [f.equation, map_neg]; simp⟩

/-- The actual groupoid structure, with all category and inverse laws checked.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Sections 1-2, quotient [E_1/E_0]; Mathlib SymmetricAlgebra.lift
[relation] actual_local_vector_bundle_quotient
[status] proved construction
[scope] Actual affine test-algebra points and arrows. No quotient-stack descent or virtual fundamental cycle is assumed.
-/
instance dualComplexGroupoid (E : TwoTermModuleComplex S) (A : Type u)
    [CommRing A] [Algebra S A] : Groupoid (DualComplexPoint E A) where
  Hom := DualComplexArrow
  id := dualComplexIdentity
  comp := dualComplexComposition
  id_comp f := by apply DualComplexArrow.ext; exact zero_add _
  comp_id f := by apply DualComplexArrow.ext; exact add_zero _
  assoc f g h := by apply DualComplexArrow.ext; exact add_assoc _ _ _
  inv := dualComplexInverse
  inv_comp f := by apply DualComplexArrow.ext; exact neg_add_cancel _
  comp_inv f := by apply DualComplexArrow.ext; exact add_neg_cancel _

/-- The actual orbit module as a cokernel, with no loss hidden in the groupoid definition.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Sections 1-2, quotient [E_1/E_0]; Mathlib SymmetricAlgebra.lift
[relation] actual_local_vector_bundle_quotient
[status] definition
[scope] Actual affine test-algebra points and arrows. No quotient-stack descent or virtual fundamental cycle is assumed.
-/
abbrev dualComplexOrbitModule (E : TwoTermModuleComplex S) (A : Type u)
    [CommRing A] [Algebra S A] :=
  (E.minusOne →ₗ[S] A) ⧸ (dualDifferentialAt E A).range

/-- The actual map from groupoid objects to their orbit classes.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Sections 1-2, quotient [E_1/E_0]; Mathlib SymmetricAlgebra.lift
[relation] actual_local_vector_bundle_quotient
[status] definition
[scope] Actual affine test-algebra points and arrows. No quotient-stack descent or virtual fundamental cycle is assumed.
-/
def dualComplexOrbitClass {E : TwoTermModuleComplex S} {A : Type u}
    [CommRing A] [Algebra S A] (x : DualComplexPoint E A) : dualComplexOrbitModule E A :=
  (dualDifferentialAt E A).range.mkQ x.value

/-- Equality of orbit classes is precisely existence of an actual arrow.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Sections 1-2, quotient [E_1/E_0]; Mathlib SymmetricAlgebra.lift
[relation] actual_local_vector_bundle_quotient
[status] statement; proposition defined, no proof supplied.
[scope] Actual affine test-algebra points and arrows. No quotient-stack descent or virtual fundamental cycle is assumed.
-/
def dualComplexOrbitEqualityStatement {E : TwoTermModuleComplex S} {A : Type u}
    [CommRing A] [Algebra S A] (x y : DualComplexPoint E A) : Prop :=
  dualComplexOrbitClass x = dualComplexOrbitClass y ↔ Nonempty (x ⟶ y)

/-- The actual stabilizer module is the kernel of the specified differential.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Sections 1-2, quotient [E_1/E_0]; Mathlib SymmetricAlgebra.lift
[relation] actual_local_vector_bundle_quotient
[status] definition
[scope] Actual affine test-algebra points and arrows. No quotient-stack descent or virtual fundamental cycle is assumed.
-/
abbrev dualComplexStabilizer (E : TwoTermModuleComplex S) (A : Type u)
    [CommRing A] [Algebra S A] := (dualDifferentialAt E A).ker

/-- The precise correspondence between automorphism arrows and the actual stabilizer.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Sections 1-2, quotient [E_1/E_0]; Mathlib SymmetricAlgebra.lift
[relation] actual_local_vector_bundle_quotient
[status] statement; proposition defined, no proof supplied.
[scope] Actual affine test-algebra points and arrows. No quotient-stack descent or virtual fundamental cycle is assumed.
-/
def dualComplexAutomorphismStatement {E : TwoTermModuleComplex S} {A : Type u}
    [CommRing A] [Algebra S A] (x : DualComplexPoint E A) : Prop :=
  ∀ t : E.zero →ₗ[S] A,
    (∃ f : x ⟶ x, f.parameter = t) ↔ t ∈ (dualDifferentialAt E A).ker

/-- The affine degree-one cone is the actual spectrum of a symmetric algebra.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Sections 1-2, quotient [E_1/E_0]; Mathlib SymmetricAlgebra.lift
[relation] actual_local_vector_bundle_quotient
[status] definition
[scope] Actual affine test-algebra points and arrows. No quotient-stack descent or virtual fundamental cycle is assumed.
-/
def dualDegreeOneCone (E : TwoTermModuleComplex S) : Scheme.{u} :=
  Spec (CommRingCat.of (SymmetricAlgebra S E.minusOne))

/-- The affine translation cone is the actual spectrum of a symmetric algebra.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Sections 1-2, quotient [E_1/E_0]; Mathlib SymmetricAlgebra.lift
[relation] actual_local_vector_bundle_quotient
[status] definition
[scope] Actual affine test-algebra points and arrows. No quotient-stack descent or virtual fundamental cycle is assumed.
-/
def dualDegreeZeroCone (E : TwoTermModuleComplex S) : Scheme.{u} :=
  Spec (CommRingCat.of (SymmetricAlgebra S E.zero))

/-- The actual dual differential as an algebra map on the affine cones.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Sections 1-2, quotient [E_1/E_0]; Mathlib SymmetricAlgebra.lift
[relation] actual_local_vector_bundle_quotient
[status] definition
[scope] Actual affine test-algebra points and arrows. No quotient-stack descent or virtual fundamental cycle is assumed.
-/
def dualConeAlgebraMap (E : TwoTermModuleComplex S) :
    SymmetricAlgebra S E.minusOne →ₐ[S] SymmetricAlgebra S E.zero :=
  SymmetricAlgebra.lift (R := S) (M := E.minusOne) (A := SymmetricAlgebra S E.zero)
    ((SymmetricAlgebra.ι S E.zero).comp E.differential)

/-- The actual morphism from the translation cone into the object cone.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Sections 1-2, quotient [E_1/E_0]; Mathlib SymmetricAlgebra.lift
[relation] actual_local_vector_bundle_quotient
[status] definition
[scope] Actual affine test-algebra points and arrows. No quotient-stack descent or virtual fundamental cycle is assumed.
-/
def dualConeMorphism (E : TwoTermModuleComplex S) :
    dualDegreeZeroCone E ⟶ dualDegreeOneCone E :=
  Spec.map (CommRingCat.ofHom (dualConeAlgebraMap E).toRingHom)

/-- The actual algebra-point equivalence of the object cone.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Sections 1-2, quotient [E_1/E_0]; Mathlib SymmetricAlgebra.lift
[relation] actual_local_vector_bundle_quotient
[status] proved construction reused from pinned Mathlib
[scope] Actual affine test-algebra points and arrows. No quotient-stack descent or virtual fundamental cycle is assumed.
-/
def dualConePointEquiv (E : TwoTermModuleComplex S) (A : Type u)
    [CommRing A] [Algebra S A] :
    (E.minusOne →ₗ[S] A) ≃ (SymmetricAlgebra S E.minusOne →ₐ[S] A) :=
  SymmetricAlgebra.lift

/-- The cone morphism has exactly the differential used by the action groupoid.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Sections 1-2, quotient [E_1/E_0]; Mathlib SymmetricAlgebra.lift
[relation] actual_local_vector_bundle_quotient
[status] statement; proposition defined, no proof supplied.
[scope] Actual affine test-algebra points and arrows. No quotient-stack descent or virtual fundamental cycle is assumed.
-/
def dualConeDifferentialCompatibilityStatement (E : TwoTermModuleComplex S) (A : Type u)
    [CommRing A] [Algebra S A] (t : E.zero →ₗ[S] A) : Prop :=
  dualConePointEquiv E A (dualDifferentialAt E A t) =
    (SymmetricAlgebra.lift (R := S) (M := E.zero) (A := A) t).comp (dualConeAlgebraMap E)


/-- Actual change of test algebra on the complete action groupoid.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Section 2, test-algebra functor of [E_1/E_0]
[relation] actual_local_vector_bundle_quotient
[status] proved construction
[scope] Actual affine test-algebra points, arrows and change-of-algebra functors. Torsor descent and stackification are not assumed.
-/
def dualComplexBaseChange (E : TwoTermModuleComplex S)
    {A B : Type u} [CommRing A] [CommRing B] [Algebra S A] [Algebra S B]
    (f : A →ₐ[S] B) : DualComplexPoint E A ⥤ DualComplexPoint E B where
  obj x := ⟨f.toLinearMap.comp x.value⟩
  map t := ⟨f.toLinearMap.comp t.parameter, by
    ext x
    have h := congrArg (fun g : E.minusOne →ₗ[S] A => f (g x)) t.equation
    simpa [dualDifferentialAt] using h⟩
  map_id x := by
    apply DualComplexArrow.ext
    ext y
    exact map_zero f
  map_comp t v := by
    apply DualComplexArrow.ext
    change f.toLinearMap.comp (t.parameter + v.parameter) =
      f.toLinearMap.comp t.parameter + f.toLinearMap.comp v.parameter
    ext y
    exact map_add f (t.parameter y) (v.parameter y)

/-- The constructed groupoids form an actual functor on commutative test algebras.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Section 2, test-algebra functor of [E_1/E_0]
[relation] actual_local_vector_bundle_quotient
[status] proved construction
[scope] Actual affine test-algebra points, arrows and change-of-algebra functors. Torsor descent and stackification are not assumed.
-/
def dualComplexTestAlgebraFunctor (E : TwoTermModuleComplex S) :
    CommAlgCat.{u} S ⥤ Grpd.{u,u} where
  obj A := Grpd.of (DualComplexPoint E A)
  map f := dualComplexBaseChange E f.hom
  map_id A := rfl
  map_comp f g := rfl

/-- The exact identity law for the constructed change-of-algebra functor.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Section 2, test-algebra functor of [E_1/E_0]
[relation] actual_local_vector_bundle_quotient
[status] statement; proposition defined, no proof supplied.
[scope] Actual affine test-algebra points, arrows and change-of-algebra functors. Torsor descent and stackification are not assumed.
-/
def dualComplexBaseChangeIdentityStatement (E : TwoTermModuleComplex S)
    (A : Type u) [CommRing A] [Algebra S A] : Prop :=
  dualComplexBaseChange E (AlgHom.id S A) = 𝟭 (DualComplexPoint E A)

/-- The exact composition law for the constructed change-of-algebra functors.
[source] BehrendFantechi1997; Mathlib401d
[locator] Behrend--Fantechi 1997 Section 2, test-algebra functor of [E_1/E_0]
[relation] actual_local_vector_bundle_quotient
[status] statement; proposition defined, no proof supplied.
[scope] Actual affine test-algebra points, arrows and change-of-algebra functors. Torsor descent and stackification are not assumed.
-/
def dualComplexBaseChangeCompositionStatement (E : TwoTermModuleComplex S)
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra S A] [Algebra S B] [Algebra S C]
    (f : A →ₐ[S] B) (g : B →ₐ[S] C) : Prop :=
  dualComplexBaseChange E (g.comp f) = dualComplexBaseChange E f ⋙ dualComplexBaseChange E g

end Toric.PrzyjalkowskiVectorBundleQuotientStatements
