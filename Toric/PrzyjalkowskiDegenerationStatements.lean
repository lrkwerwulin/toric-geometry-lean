module
public import Toric.PrzyjalkowskiGeometryStatements
public import Toric.PrzyjalkowskiNewtonStatements
public import Toric.FanSchemeStatements
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Actual one-parameter toric degenerations

The family is a flat proper scheme morphism over a smooth integral complex
curve.  The special fiber is identified over C with the constructed fan scheme.
Every complex fiber over a nonempty open of the curve is isomorphic to X
over C.  A simultaneous trivialization of the family is not required.  This
retains the usual general-fiber condition in Definition 3.5 without ruling
out nontrivial isotrivial families.

The existing fan-gluing HasColimit dependency remains an explicit argument.
Newton/fan polytope equality accompanies, and does not replace, the family.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.PrzyjalkowskiDegenerationStatements

open PrzyjalkowskiPeriodStatements PrzyjalkowskiGeometryStatements
open PrzyjalkowskiNewtonStatements FanSchemeStatements FanoMirrorStatements
variable {n : ℕ}

/--
[source] Przyjalkowski2018v2; Stacks01U2; Stacks01JO
[locator] Definition 3.5, toric condition; Section 29.26; Section 26.17
[relation] Actual flat proper degeneration with specified special and general fibers.
[status] definition
[scope] General complex fibers are isomorphic over C; the open family need not be trivial.
-/
structure CurveDegeneration {X T : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of ℂ)) (sT : T ⟶ Spec (CommRingCat.of ℂ)) where
  base : Scheme.{0}
  baseStructureMap : base ⟶ Spec (CommRingCat.of ℂ)
  baseIntegral : IsIntegral base
  baseSmooth : SmoothOfRelativeDimension 1 baseStructureMap
  specialPoint : Spec (CommRingCat.of ℂ) ⟶ base
  specialPointOverComplex : specialPoint ≫ baseStructureMap = 𝟙 _
  totalSpace : Scheme.{0}
  projection : totalSpace ⟶ base
  flat : Flat projection
  proper : IsProper projection
  specialFiberIso : pullback projection specialPoint ≅ T
  specialFiberOverComplex : specialFiberIso.hom ≫ sT = pullback.snd projection specialPoint
  generalOpen : base.Opens
  generalOpenNonempty : (generalOpen : Set base).Nonempty
  specialPointNotGeneral : ∀ c : Spec (CommRingCat.of ℂ), specialPoint c ∉ generalOpen
  generalFibers : ∀ b : Spec (CommRingCat.of ℂ) ⟶ generalOpen.toScheme,
    b ≫ (generalOpen.ι ≫ baseStructureMap) = 𝟙 _ →
    ∃ e : pullback projection (b ≫ generalOpen.ι) ≅ X,
      e.hom ≫ sX = pullback.snd projection (b ≫ generalOpen.ι)

/--
[source] Stacks01JO
[locator] Section 26.17, compatibility and associativity of fiber products
[relation] A simultaneous trivialization supplies every general-fiber isomorphism.
[status] statement
[scope] Sufficient condition for the fiberwise field; no simultaneous trivialization is assumed.
-/
def generalFibersFromTrivializationStatement {X E B : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of ℂ)) (sB : B ⟶ Spec (CommRingCat.of ℂ))
    (p : E ⟶ B) (U : B.Opens)
    (e : pullback p U.ι ≅ pullback sX (U.ι ≫ sB))
    (_he : e.hom ≫ pullback.snd sX (U.ι ≫ sB) = pullback.snd p U.ι) : Prop :=
  ∀ b : Spec (CommRingCat.of ℂ) ⟶ U.toScheme,
    b ≫ (U.ι ≫ sB) = 𝟙 _ →
    ∃ eb : pullback p (b ≫ U.ι) ≅ X,
      eb.hom ≫ sX = pullback.snd p (b ≫ U.ι)

/--
[source] Przyjalkowski2018v2; ToricLocal20261125
[locator] Definition 3.5, toric condition; FanSchemeStatements.gluedFanScheme
[relation] A genuine degeneration to the fan scheme with exact fan/Newton polytope match.
[status] definition
[scope] Includes explicit fan-colimit existence and primitive ray enumeration data.
-/
structure ToricDegenerationData {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of ℂ)) (f : LaurentAlgebra ℂ n) where
  fan : FiniteRationalFan n
  fanColimit : HasColimit (chartDiagram ℂ fan)
  rays : RayEnumeration fan
  degeneration : CurveDegeneration sX (gluedStructureMap ℂ fan fanColimit)
  polytopeEquality : fanPolytope fan rays = newtonPolytope f

/--
[source] Przyjalkowski2018v2
[locator] Definition 3.5, toric condition
[relation] Existential predicate on the actual Laurent polynomial and complex scheme.
[status] definition
[scope] Existence of family data is essential; a combinatorial polytope certificate is insufficient.
-/
def ToricCondition {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (f : LaurentAlgebra ℂ n) : Prop :=
  Nonempty (ToricDegenerationData sX f)

/--
[source] Przyjalkowski2018v2
[locator] Definition 3.5 and the following discussion of toric degenerations
[relation] Existence of an actual toric degeneration without choosing a potential.
[status] definition
[scope] Uses the fiberwise general-fiber convention of CurveDegeneration.
-/
def HasToricDegeneration {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (n : ℕ) : Prop :=
  ∃ fan : FiniteRationalFan n, ∃ h : HasColimit (chartDiagram ℂ fan),
    Nonempty (CurveDegeneration sX (gluedStructureMap ℂ fan h))

/--
[source] Mathlib401d
[locator] IsIntegral and irreducibility of the underlying scheme
[relation] A nonempty open in the integral degeneration base is dense.
[status] statement
[scope] Target follows from the actual base, not from a separate generic-fiber label.
-/
def degenerationGeneralOpenDenseStatement {X T : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of ℂ)} {sT : T ⟶ Spec (CommRingCat.of ℂ)}
    (D : CurveDegeneration sX sT) : Prop :=
  Dense (D.generalOpen : Set D.base)

/--
[source] Stacks01W0
[locator] Lemma 29.42.5, properness under base change
[relation] The identified special fiber is proper over C.
[status] statement
[scope] Uses the actual special-fiber isomorphism over C.
-/
def degenerationSpecialFiberProperStatement {X T : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of ℂ)} {sT : T ⟶ Spec (CommRingCat.of ℂ)}
    (_D : CurveDegeneration sX sT) : Prop :=
  IsProper sT

/--
[source] Stacks01U2
[locator] Section 29.26, flatness under base change
[relation] Every specified base change of the family remains flat.
[status] statement
[scope] Arbitrary schemes over the actual degeneration base.
-/
def degenerationBaseChangeFlatStatement {X T : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of ℂ)} {sT : T ⟶ Spec (CommRingCat.of ℂ)}
    (D : CurveDegeneration sX sT) {B' : Scheme.{0}} (g : B' ⟶ D.base) : Prop :=
  Flat (pullback.snd D.projection g)

/--
[source] Stacks01W0
[locator] Lemma 29.42.5
[relation] Every specified base change of the family remains proper.
[status] statement
[scope] Arbitrary base change, including the scheme-theoretic special fiber.
-/
def degenerationBaseChangeProperStatement {X T : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of ℂ)} {sT : T ⟶ Spec (CommRingCat.of ℂ)}
    (D : CurveDegeneration sX sT) {B' : Scheme.{0}} (g : B' ⟶ D.base) : Prop :=
  IsProper (pullback.snd D.projection g)

/--
[source] CLS2011; Stacks01W0
[locator] Theorem 3.4.6(b,d); Lemma 29.42.5
[relation] Properness of the toric special fiber forces fan completeness.
[status] statement
[scope] Relies on the existing fan properness criterion, still an explicit proof target.
-/
def toricDegenerationFanCompleteStatement {X : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of ℂ)} {f : LaurentAlgebra ℂ n}
    (D : ToricDegenerationData sX f) : Prop :=
  IsComplete D.fan

/--
[source] CLS2011; Przyjalkowski2018v2
[locator] Theorem 3.4.1(c), fan support; Definition 3.5, polytope match
[relation] A positive-dimensional toric degeneration places zero inside the Newton polytope.
[status] statement
[scope] Requires positive rank, since a rank-zero complete fan has no rays.
-/
def toricConditionOriginInteriorStatement {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of ℂ)) (f : LaurentAlgebra ℂ n) : Prop :=
  0 < n → ToricCondition sX f → (0 : RealSpace n) ∈ interior (newtonPolytope f)

/--
[source] Przyjalkowski2018v2
[locator] Definition 3.5
[relation] Forgetting the Laurent polynomial preserves the actual toric degeneration.
[status] statement
[scope] A logically separate target for the stronger predicate.
-/
def toricConditionForgetsPotentialStatement {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of ℂ)) (f : LaurentAlgebra ℂ n) : Prop :=
  ToricCondition sX f → HasToricDegeneration sX n

/--
[source] Przyjalkowski2018v2; CLS2011
[locator] Definition 3.5; fan polytope as convex hull of primitive rays
[relation] The potential in a positive-rank toric condition cannot vanish.
[status] statement
[scope] Does not assert reflexivity or smoothness of the toric special fiber.
-/
def toricConditionNonzeroStatement {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of ℂ)) (f : LaurentAlgebra ℂ n) : Prop :=
  0 < n → ToricCondition sX f → f ≠ 0

end Toric.PrzyjalkowskiDegenerationStatements
