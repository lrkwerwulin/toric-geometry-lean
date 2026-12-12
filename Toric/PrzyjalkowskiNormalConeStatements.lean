module
public import Mathlib.RingTheory.ReesAlgebra
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Actual affine normal cone and its embedding in the normal sheaf

For Z = Spec(R/I) in Spec(R), the normal-cone algebra is the actual quotient
Rees(I) / I Rees(I). Mathlib proves that its defining ideal consists precisely
of polynomials whose degree-n coefficient lies in I^(n+1), so this is the
actual associated-graded algebra, not a ring supplied by a model parameter.
The degree-one map factors through the actual conormal module I/I^2.
Its symmetric algebra gives the normal sheaf and the canonical cone map.

These are the affine geometric pieces of Behrend--Fantechi's local normal
cone construction. Quotienting by the restricted ambient tangent bundle,
etale gluing to an intrinsic cone stack, a perfect obstruction theory and a
virtual class are separate constructions and are not asserted here.
-/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial
namespace Toric.PrzyjalkowskiNormalConeStatements
universe u
variable {R : Type u} [CommRing R]

/-- The actual ideal I Rees(I) defining the associated-graded quotient.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 062Z, 0636; Behrend--Fantechi 1997 Section 3
[relation] actual_normal_cone_construction
[status] definition
[scope] Actual affine normal-cone geometry. No intrinsic cone stack or virtual fundamental class is postulated.
-/
def normalConeIdeal (I : Ideal R) : Ideal (reesAlgebra I) :=
  I.map (algebraMap R (reesAlgebra I))

/-- The actual associated-graded algebra as the specified Rees quotient.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 062Z, 0636; Behrend--Fantechi 1997 Section 3
[relation] actual_normal_cone_construction
[status] definition
[scope] Actual affine normal-cone geometry. No intrinsic cone stack or virtual fundamental class is postulated.
-/
abbrev NormalConeAlgebra (I : Ideal R) := (reesAlgebra I) ⧸ normalConeIdeal I

/-- The actual affine normal cone of Spec(R/I) in Spec(R).
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 062Z, 0636; Behrend--Fantechi 1997 Section 3
[relation] actual_normal_cone_construction
[status] definition
[scope] Actual affine normal-cone geometry. No intrinsic cone stack or virtual fundamental class is postulated.
-/
def affineNormalCone (I : Ideal R) : Scheme.{u} := Spec (CommRingCat.of (NormalConeAlgebra I))

/-- The exact coefficient characterization of the normal-cone quotient ideal.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Mathlib mem_map_algebraMap_reesAlgebra_iff; Stacks 31.20.2
[relation] actual_normal_cone_construction
[status] statement; proposition defined, no proof supplied.
[scope] Actual affine normal-cone geometry. No intrinsic cone stack or virtual fundamental class is postulated.
-/
def normalConeIdealCoefficientStatement (I : Ideal R) (f : reesAlgebra I) : Prop :=
  f ∈ normalConeIdeal I ↔ ∀ n, f.val.coeff n ∈ I ^ (n + 1)

/-- The actual scalar map from the closed subscheme to its normal-cone algebra.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 062Z, 0636; Behrend--Fantechi 1997 Section 3
[relation] actual_normal_cone_construction
[status] proved construction
[scope] Actual affine normal-cone geometry. No intrinsic cone stack or virtual fundamental class is postulated.
-/
def normalConeBaseMap (I : Ideal R) : (R ⧸ I) →+* NormalConeAlgebra I :=
  Ideal.Quotient.lift I
    ((Ideal.Quotient.mk (normalConeIdeal I)).comp (algebraMap R (reesAlgebra I))) (by
      intro r hr
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact Ideal.mem_map_of_mem (algebraMap R (reesAlgebra I)) hr)

/-- The actual projection of the normal cone to Spec(R/I).
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 062Z, 0636; Behrend--Fantechi 1997 Section 3
[relation] actual_normal_cone_construction
[status] definition
[scope] Actual affine normal-cone geometry. No intrinsic cone stack or virtual fundamental class is postulated.
-/
def normalConeProjection (I : Ideal R) : affineNormalCone I ⟶ Spec (CommRingCat.of (R ⧸ I)) :=
  Spec.map (CommRingCat.ofHom (normalConeBaseMap I))

/-- The augmentation is evaluation of the actual Rees polynomial at zero, modulo I.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 062Z, 0636; Behrend--Fantechi 1997 Section 3
[relation] actual_normal_cone_construction
[status] definition
[scope] Actual affine normal-cone geometry. No intrinsic cone stack or virtual fundamental class is postulated.
-/
def reesAugmentation (I : Ideal R) : reesAlgebra I →+* (R ⧸ I) :=
  (Polynomial.eval₂RingHom (Ideal.Quotient.mk I) 0).comp (reesAlgebra I).val

/-- The prescribed augmentation annihilates exactly the required quotient ideal.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 062Z, 0636; Behrend--Fantechi 1997 Section 3
[relation] actual_normal_cone_construction
[status] statement; proposition defined, no proof supplied.
[scope] The theorem refers to the actual evaluation homomorphism; no substitute augmentation map is supplied.
-/
def normalConeAugmentationDescentStatement (I : Ideal R) : Prop :=
  ∀ f ∈ normalConeIdeal I, reesAugmentation I f = 0

/-- The actual augmentation on the normal-cone quotient.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 062Z, 0636; Behrend--Fantechi 1997 Section 3
[relation] actual_normal_cone_construction
[status] definition
[scope] Actual affine normal-cone geometry. No intrinsic cone stack or virtual fundamental class is postulated.
-/
def normalConeAugmentation (I : Ideal R) (h : normalConeAugmentationDescentStatement I) :
    NormalConeAlgebra I →+* (R ⧸ I) :=
  Ideal.Quotient.lift (normalConeIdeal I) (reesAugmentation I) h

/-- The actual zero section of the affine normal cone.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 062Z, 0636; Behrend--Fantechi 1997 Section 3
[relation] actual_normal_cone_construction
[status] definition
[scope] Actual affine normal-cone geometry. No intrinsic cone stack or virtual fundamental class is postulated.
-/
def normalConeZeroSection (I : Ideal R) (h : normalConeAugmentationDescentStatement I) :
    Spec (CommRingCat.of (R ⧸ I)) ⟶ affineNormalCone I :=
  Spec.map (CommRingCat.ofHom (normalConeAugmentation I h))

/-- The constructed zero section is a section of the constructed projection.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 062Z, 0636; Behrend--Fantechi 1997 Section 3
[relation] actual_normal_cone_construction
[status] statement; proposition defined, no proof supplied.
[scope] Actual affine normal-cone geometry. No intrinsic cone stack or virtual fundamental class is postulated.
-/
def normalConeZeroSectionLawStatement (I : Ideal R)
    (h : normalConeAugmentationDescentStatement I) : Prop :=
  normalConeZeroSection I h ≫ normalConeProjection I = 𝟙 _

/-- The actual degree-one map from I into its Rees algebra.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 062Z, 0636; Behrend--Fantechi 1997 Section 3
[relation] actual_normal_cone_construction
[status] proved construction
[scope] Actual affine normal-cone geometry. No intrinsic cone stack or virtual fundamental class is postulated.
-/
def reesDegreeOne (I : Ideal R) : I →ₗ[R] reesAlgebra I where
  toFun x := ⟨Polynomial.monomial 1 x.val, reesAlgebra.monomial_mem.mpr (by simpa using x.property)⟩
  map_add' x y := Subtype.ext (map_add (Polynomial.monomial 1) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (Polynomial.monomial 1) r x.val)

/-- The actual degree-one map into the associated-graded quotient.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 062Z, 0636; Behrend--Fantechi 1997 Section 3
[relation] actual_normal_cone_construction
[status] definition
[scope] Actual affine normal-cone geometry. No intrinsic cone stack or virtual fundamental class is postulated.
-/
def normalConeDegreeOneOnIdeal (I : Ideal R) : I →ₗ[R] NormalConeAlgebra I :=
  (Ideal.Quotient.mkₐ R (normalConeIdeal I)).toLinearMap.comp (reesDegreeOne I)

/-- The degree-one map vanishes on products in I.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 062Z, 0636; Behrend--Fantechi 1997 Section 3
[relation] actual_normal_cone_construction
[status] statement; proposition defined, no proof supplied.
[scope] This exact vanishing theorem supplies the well-defined map out of the actual conormal module I/I^2.
-/
def normalConeDegreeOneDescentStatement (I : Ideal R) : Prop :=
  ∀ x y : I, normalConeDegreeOneOnIdeal I (x * y) = 0

/-- The actual conormal-module map into the normal-cone algebra.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 062Z, 0636; Behrend--Fantechi 1997 Section 3
[relation] actual_normal_cone_construction
[status] definition
[scope] Actual affine normal-cone geometry. No intrinsic cone stack or virtual fundamental class is postulated.
-/
def normalConeConormalMap (I : Ideal R) (h : normalConeDegreeOneDescentStatement I) :
    I.Cotangent →ₗ[R] NormalConeAlgebra I :=
  Ideal.Cotangent.lift (normalConeDegreeOneOnIdeal I) h

/-- The actual symmetric-algebra map extending the degree-one conormal map.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 062Z, 0636; Behrend--Fantechi 1997 Section 3
[relation] actual_normal_cone_construction
[status] definition
[scope] Actual affine normal-cone geometry. No intrinsic cone stack or virtual fundamental class is postulated.
-/
def normalConeSymmetricMap (I : Ideal R) (h : normalConeDegreeOneDescentStatement I) :
    SymmetricAlgebra R I.Cotangent →ₐ[R] NormalConeAlgebra I :=
  SymmetricAlgebra.lift (R := R) (M := I.Cotangent) (A := NormalConeAlgebra I)
    (normalConeConormalMap I h)

/-- The ideal imposing the actual R/I base on the symmetric algebra.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 062Z, 0636; Behrend--Fantechi 1997 Section 3
[relation] actual_normal_cone_construction
[status] definition
[scope] Actual affine normal-cone geometry. No intrinsic cone stack or virtual fundamental class is postulated.
-/
def normalSheafIdeal (I : Ideal R) : Ideal (SymmetricAlgebra R I.Cotangent) :=
  I.map (algebraMap R (SymmetricAlgebra R I.Cotangent))

/-- The actual normal-sheaf algebra, presented as base change of the symmetric algebra.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 062Z, 0636; Behrend--Fantechi 1997 Section 3
[relation] actual_normal_cone_construction
[status] definition
[scope] This is the concrete quotient presentation of Sym_(R/I)(I/I^2); the comparison with that standard presentation is stated separately.
-/
abbrev NormalSheafAlgebra (I : Ideal R) :=
  (SymmetricAlgebra R I.Cotangent) ⧸ normalSheafIdeal I

/-- The base-change presentation agrees with the usual symmetric algebra over R/I.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 062Z, 0636; Behrend--Fantechi 1997 Section 3
[relation] actual_normal_cone_construction
[status] statement; proposition defined, no proof supplied.
[scope] Actual affine normal-cone geometry. No intrinsic cone stack or virtual fundamental class is postulated.
-/
def normalSheafAlgebraComparisonStatement (I : Ideal R) : Prop :=
  ∃ e : NormalSheafAlgebra I ≃+* SymmetricAlgebra (R ⧸ I) I.Cotangent,
    (∀ r : R, e (algebraMap R (NormalSheafAlgebra I) r) =
      algebraMap (R ⧸ I) (SymmetricAlgebra (R ⧸ I) I.Cotangent) (Ideal.Quotient.mk I r)) ∧
    (∀ x : I.Cotangent,
      e (Ideal.Quotient.mk (normalSheafIdeal I) (SymmetricAlgebra.ι R I.Cotangent x)) =
        SymmetricAlgebra.ι (R ⧸ I) I.Cotangent x)

/-- The actual affine normal sheaf of the closed immersion.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 062Z, 0636; Behrend--Fantechi 1997 Section 3
[relation] actual_normal_cone_construction
[status] definition
[scope] This affine cone exists for every ideal. Local freeness of I/I^2 is a further hypothesis before interpreting it as a finite-rank vector bundle.
-/
def affineNormalSheaf (I : Ideal R) : Scheme.{u} :=
  Spec (CommRingCat.of (NormalSheafAlgebra I))

/-- The canonical symmetric map kills the actual base-change ideal.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 062Z, 0636; Behrend--Fantechi 1997 Section 3
[relation] actual_normal_cone_construction
[status] statement; proposition defined, no proof supplied.
[scope] Actual affine normal-cone geometry. No intrinsic cone stack or virtual fundamental class is postulated.
-/
def normalSheafToConeDescentStatement (I : Ideal R)
    (h : normalConeDegreeOneDescentStatement I) : Prop :=
  ∀ f ∈ normalSheafIdeal I, normalConeSymmetricMap I h f = 0

/-- The actual canonical map from the normal-sheaf algebra onto the normal-cone algebra.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 062Z, 0636; Behrend--Fantechi 1997 Section 3
[relation] actual_normal_cone_construction
[status] definition
[scope] Actual affine normal-cone geometry. No intrinsic cone stack or virtual fundamental class is postulated.
-/
def normalSheafToConeMap (I : Ideal R) (h : normalConeDegreeOneDescentStatement I)
    (hBase : normalSheafToConeDescentStatement I h) : NormalSheafAlgebra I →+* NormalConeAlgebra I :=
  Ideal.Quotient.lift (normalSheafIdeal I) (normalConeSymmetricMap I h).toRingHom hBase

/-- The actual canonical embedding morphism from the normal cone to its normal sheaf.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 062Z, 0636; Behrend--Fantechi 1997 Section 3
[relation] actual_normal_cone_construction
[status] definition
[scope] Actual affine normal-cone geometry. No intrinsic cone stack or virtual fundamental class is postulated.
-/
def normalConeToNormalSheaf (I : Ideal R) (h : normalConeDegreeOneDescentStatement I)
    (hBase : normalSheafToConeDescentStatement I h) : affineNormalCone I ⟶ affineNormalSheaf I :=
  Spec.map (CommRingCat.ofHom (normalSheafToConeMap I h hBase))

/-- The canonical conormal symmetric map is surjective.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks equation 31.20.1.2 (0632)
[relation] actual_normal_cone_construction
[status] statement; proposition defined, no proof supplied.
[scope] Actual affine normal-cone geometry. No intrinsic cone stack or virtual fundamental class is postulated.
-/
def normalSheafToConeSurjectiveStatement (I : Ideal R) (h : normalConeDegreeOneDescentStatement I)
    (hBase : normalSheafToConeDescentStatement I h) : Prop :=
  Function.Surjective (normalSheafToConeMap I h hBase)

/-- The constructed normal-cone morphism is a closed immersion.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks equation 31.20.5.1 (0637)
[relation] actual_normal_cone_construction
[status] statement; proposition defined, no proof supplied.
[scope] Actual affine normal-cone geometry. No intrinsic cone stack or virtual fundamental class is postulated.
-/
def normalConeClosedImmersionStatement (I : Ideal R) (h : normalConeDegreeOneDescentStatement I)
    (hBase : normalSheafToConeDescentStatement I h) : Prop :=
  IsClosedImmersion (normalConeToNormalSheaf I h hBase)

/-- The symmetric map has its required value on every actual conormal generator.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 31.20-31.22; Behrend--Fantechi Section 3
[relation] actual_normal_cone_construction
[status] statement; proposition defined, no proof supplied.
[scope] Actual affine normal-cone geometry. The intrinsic quotient cone stack and its virtual class remain separate.
-/
def normalConeGeneratorFormulaStatement (I : Ideal R)
    (h : normalConeDegreeOneDescentStatement I) (x : I) : Prop :=
  normalConeSymmetricMap I h (SymmetricAlgebra.ι R I.Cotangent (I.toCotangent x)) =
    normalConeDegreeOneOnIdeal I x

/-- For a regular sequence the normal cone is its normal bundle and the conormal module has the expected basis.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 31.20-31.22; Behrend--Fantechi Section 3
[relation] actual_normal_cone_construction
[status] statement; proposition defined, no proof supplied.
[scope] Actual affine normal-cone geometry. The intrinsic quotient cone stack and its virtual class remain separate.
-/
def regularSequenceNormalConeStatement [IsNoetherianRing R]
    (I : Ideal R) (rs : List R) (_hI : I = Ideal.ofList rs) (_hreg : RingTheory.Sequence.IsRegular R rs)
    (h : normalConeDegreeOneDescentStatement I)
    (hBase : normalSheafToConeDescentStatement I h) : Prop :=
  Function.Bijective (normalSheafToConeMap I h hBase) ∧
    Nonempty (Module.Basis (Fin rs.length) (R ⧸ I) I.Cotangent)

/-- The canonical algebra equivalence when the normal cone equals the normal bundle.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 31.20-31.22; Behrend--Fantechi Section 3
[relation] actual_normal_cone_construction
[status] definition
[scope] The equivalence comes from the constructed degree-one symmetric map and its exact bijectivity theorem; no arbitrary normal-cone equivalence is supplied.
-/
def normalConeRegularEquiv (I : Ideal R) (h : normalConeDegreeOneDescentStatement I)
    (hBase : normalSheafToConeDescentStatement I h)
    (hBij : Function.Bijective (normalSheafToConeMap I h hBase)) :
    NormalSheafAlgebra I ≃+* NormalConeAlgebra I :=
  RingEquiv.ofBijective (normalSheafToConeMap I h hBase) hBij

/-- All precise descent properties needed by the affine cone construction hold.
[source] Stacks062Z; BehrendFantechi1997; Mathlib401d
[locator] Stacks 31.20-31.22; Behrend--Fantechi Section 3
[relation] actual_normal_cone_construction
[status] statement; proposition defined, no proof supplied.
[scope] Actual affine normal-cone geometry. The intrinsic quotient cone stack and its virtual class remain separate.
-/
def normalConeConstructionWellDefinedStatement (I : Ideal R) : Prop :=
  normalConeAugmentationDescentStatement I ∧
    ∃ h : normalConeDegreeOneDescentStatement I,
      normalSheafToConeDescentStatement I h

end Toric.PrzyjalkowskiNormalConeStatements
