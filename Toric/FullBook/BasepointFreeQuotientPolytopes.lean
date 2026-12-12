module

public import Toric.FullBook.BasepointFreeNormalFans
public import Toric.FullBook.GeneralizedFanSchemes

/-! # The original quotient lattice and translated polytope in Theorem6.2.8

The lower-dimensional lattice is the ACTUAL original lattice modulo the
minimal normal cone's integral intersection. Translation uses an original
lattice point of P_D. The new polytope is the inverse image under the ACTUAL
dual of this quotient map, not a freely chosen affine complement.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements
open Toric.PolytopeSupportStatements

namespace Toric.FullBook.BasepointFreeQuotientPolytopes

open CLS.Chapter02.Polytopes

variable {n r : ℕ} (fan : FiniteRationalFan n) (R : RayEnumeration fan)
variable (a : DivisorCoefficients R)

/-- [source] CLS2011 [locator] Sigma_(P_D) in Theorem6.2.8.
[relation] the actual ALL-face generalized normal fan of the ORIGINAL coefficient polyhedron.
[status] construction reuse [scope] no full-dimensionality of P_D is imposed. -/
def normalCollection : Set (Cone n) := DegenerateNormalFans.normalFan (coefficientPolyhedron R a)

variable (E : GeneralizedFanSchemes.Coordinates (normalCollection fan R a) r)

/-- [source] CLS2011 [locator] N to N/(sigma0 intersect N) in the proof of Theorem6.2.8.
[relation] the ACTUAL original integral quotient projection followed by its fixed compatible coordinate equivalence.
[status] construction [scope] no arbitrary map or lower-dimensional lattice is given as independent data. -/
def quotientMap : Lattice n →+ Lattice r :=
  E.integral.toAddMonoidHom.comp (GeneralizedFans.latticeProjection (normalCollection fan R a))

/-- [source] CLS2011 [locator] the dual lattice inclusion in the proof of Theorem6.2.8.
[relation] the ACTUAL original quotient lattice map's integral transpose.
[status] construction [scope] every dual coordinate is fixed by the SAME original quotient map. -/
def dualMap : Lattice r →+ Lattice n := LatticeTorusStatements.latticeTranspose (quotientMap fan R a E)

/-- [source] CLS2011 [locator] the real quotient map in the proof of Theorem6.2.8.
[relation] exact original quotient-class formula on EVERY original integral vector.
[status] proved [scope] the coordinate equivalence is the same one used to transport ALL quotient fan cones. -/
@[simp] theorem quotientMap_apply (u : Lattice n) :
    quotientMap fan R a E u = E.integral (GeneralizedFans.latticeProjection (normalCollection fan R a) u) := rfl

variable (m₀ : Lattice n)

/-- [source] CLS2011 [locator] translating P_D by an ORIGINAL lattice point in the proof of Theorem6.2.8.
[relation] the literal translated original polytope P_D-m0.
[status] construction [scope] membership of m0 in P_D is a theorem premise, not built into an arbitrary translation choice. -/
def translatedOriginal : Set (RealSpace n) :=
  {x | x + realize m₀ ∈ coefficientPolyhedron R a}

/-- [source] CLS2011 [locator] the translated polytope in the dual quotient lattice in Theorem6.2.8.
[relation] the ACTUAL inverse image of P_D-m0 under the real extension of the SAME original dual quotient map.
[status] construction [scope] no complement, substitute polytope or assumed dimension is supplied. -/
def quotientPolytope : Set (RealSpace r) :=
  {y | ConeMorphismStatements.realExtension (dualMap fan R a E) y + realize m₀ ∈
    coefficientPolyhedron R a}

/-- [source] CLS2011 [locator] principal-character change of D under integral translation, proof of Theorem6.2.8.
[relation] add the exact ORIGINAL principal-character coefficient pairing at EVERY primitive original ray.
[status] construction [scope] sign agrees with P_(D+div(chi^m0))=P_D-m0. -/
def translatedCoefficients : DivisorCoefficients R := fun i => a i + pairing m₀ (R.vector i)

variable (d : LocalCartierData fan R a)

/-- [source] CLS2011 [locator] local Cartier characters after integral translation in the proof of Theorem6.2.8.
[relation] subtract the SAME original m0 from EVERY original local Cartier exponent, with ALL ray equations proved.
[status] construction [scope] the actual divisor/sheaf/principal-class comparison is separate. -/
def translatedData : LocalCartierData fan R (translatedCoefficients fan R a m₀) where
  linearPart σ := d.linearPart σ - m₀
  localEquation σ i hi := by
    have h := d.localEquation σ i hi
    change pairing (d.linearPart σ - m₀) (R.vector i) = -(a i + pairing m₀ (R.vector i))
    have hs : pairing (d.linearPart σ - m₀) (R.vector i) =
        pairing (d.linearPart σ) (R.vector i) - pairing m₀ (R.vector i) := by
      simp [pairing, sub_mul, Finset.sum_sub_distrib]
    rw [hs, h]
    omega

/-- [source] CLS2011 [locator] support-function change under translation in Theorem6.2.8 and Exercise6.2.5.
[relation] EVERY original support value changes by subtracting the ORIGINAL linear character pairing.
[status] proved [scope] no convexity, completeness or basepoint-freeness premise is needed for this construction identity. -/
theorem translatedSupport (x : fanSupport fan) :
    chosenSupportFunction (translatedData fan R a m₀ d) x =
      chosenSupportFunction d x - realPairing (realize m₀) x.val := by
  change realPairing (realize (d.linearPart (chosenContainingCone fan x) - m₀)) x.val = _
  simp only [map_sub, LinearMap.sub_apply, chosenSupportFunction]

/-- [source] CLS2011 [locator] the quotient and integral translation in the proof of Theorem6.2.8.
[relation] actual quotient rank, actual full-dimensional lattice quotient polytope, exact embedded translate, exact translated coefficient polyhedron and exact transported ordinary normal fan.
[status] definition of the target property [scope] EVERY original lattice point m0 in P_D and EVERY exact quotient coordinate presentation are covered; no desired geometry is assumed as data. -/
def PolytopeComparison : Prop :=
  r = polytopeDimension (coefficientPolyhedron R a) ∧
  Function.Surjective (quotientMap fan R a E) ∧
  Function.Injective (dualMap fan R a E) ∧
  Function.Injective (ConeMorphismStatements.realExtension (dualMap fan R a E)) ∧
  LatticePolytope (quotientPolytope fan R a E m₀) ∧
  FullDimensional (quotientPolytope fan R a E m₀) ∧
  ConeMorphismStatements.realExtension (dualMap fan R a E) ''
    quotientPolytope fan R a E m₀ = translatedOriginal fan R a m₀ ∧
  coefficientPolyhedron R (translatedCoefficients fan R a m₀) = translatedOriginal fan R a m₀ ∧
  CLS.Chapter02.NormalFans.normalFan (quotientPolytope fan R a E m₀) =
    (E.fan.cones : Set (Cone r))

/-- [source] CLS2011 [locator] minimum/support factorization in the proof of Theorem6.2.8 and Exercise6.2.5.
[relation] the ACTUAL minimum on the ORIGINAL polytope equals the quotient-polytope minimum after the SAME quotient map, plus the original translation character.
[status] definition of the target property [scope] ALL original real vectors are quantified, including degenerate original polytope directions. -/
def MinimumFactorization : Prop := ∀ u : RealSpace n,
  PolytopeDivisors.minimumFunction (coefficientPolyhedron R a) u =
    PolytopeDivisors.minimumFunction (quotientPolytope fan R a E m₀)
      (ConeMorphismStatements.realExtension (quotientMap fan R a E) u) +
      realPairing (realize m₀) u

/-- [source] CLS2011 [locator] the original quotient-fan morphism and translated polytope in the proof of Theorem6.2.8.
[relation] complete original fan and its BPF local-parts consequence give EXACT quotient polytope/minimum comparisons and compatibility of the SAME prescribed quotient lattice map with every original cone.
[status] statement; unproved [scope] all source affine dimensions, EVERY exact quotient coordinate presentation and EVERY original lattice point m0 in P_D. -/
def localPartsStatement : Prop := IsComplete fan → ToricPositivity.LocalPartsInPolyhedron d →
  m₀ ∈ LatticePoints (coefficientPolyhedron R a) →
    PolytopeComparison fan R a E m₀ ∧ MinimumFactorization fan R a E m₀ ∧
    FanMorphisms.Compatible fan E.fan (quotientMap fan R a E)

end Toric.FullBook.BasepointFreeQuotientPolytopes
