module

public import Toric.FullBook.VeryAmple
public import Toric.FullBook.ToricAmbientVarieties

/-! # The ACTUAL source sets and presentation-independent pairs in Theorem6.2.1

An ample presentation includes completeness and actual Cartier ampleness
because these DEFINE the source set printed in6.2.1. No polytope fullness,
normal-fan identity or inverse-map conclusion is included as a field.
Only technical chart/ray/local-character presentations are identified: the
ORIGINAL fan and EVERY ORIGINAL invariant divisor coefficient remain fixed.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.PolytopeSupportStatements
open Toric.ToricCartierStatements Toric.CartierDivisorStatements
open scoped BigOperators Classical

namespace Toric.FullBook.AmpleToricPairs

variable (n : ℕ)

/-- [source] CLS2011 [locator] FIRST printed source set preceding Theorem6.2.1.
[relation] ACTUAL subsets of the ORIGINAL real character space which are lattice polytopes and FULL dimensional.
[status] definition [scope] includes rankzero correctly; full-dimensionality includes source nonemptiness. No quotient by translations or lattice automorphisms. -/
abbrev FullPolytopes := {P : Set (RealSpace n) //
  CLS.Chapter02.Polytopes.LatticePolytope P ∧ CLS.Chapter02.Polytopes.FullDimensional P}

/-- [source] CLS2011 [locator] SECOND printed source set preceding Theorem6.2.1: COMPLETE fan and torus-invariant AMPLE divisor.
[relation] a native original complete fan with actual chart-colimit geometry and an actual invariant Cartier divisor assembled from original local characters, geometrically ample by the book definition.
[status] structure definition [scope] completeness and ACTUAL ampleness are DEFINING ORIGINAL SOURCE hypotheses, not desired inverse-map results. No target polytope, fan identity or reconstruction equation is a field. -/
structure Presentation where
  fan : FiniteRationalFan n
  complete : IsComplete fan
  rays : RayEnumeration fan
  coefficients : DivisorCoefficients rays
  localData : LocalCartierData fan rays coefficients
  colimit : HasColimit (chartDiagram ℂ fan)
  geometry : ToricAmbientVarieties.Geometry fan colimit
  overlap :
    letI := geometry.integralNormal.1
    letI := geometry.torusOpen
    localEquationsUnitOnOverlapStatement ℂ fan colimit rays coefficients localData geometry.charts
  ample :
    letI := geometry.integralNormal.1
    letI := geometry.torusOpen
    VeryAmple.IsAmpleDivisor (gluedFanScheme ℂ fan colimit) (gluedStructureMap ℂ fan colimit)
      (toricCartierDivisor ℂ fan colimit rays coefficients localData geometry.charts geometry.cover overlap)

variable {n}

/-- [source] CLS2011 [locator] the ACTUAL invariant Cartier divisor D in the source pair of6.2.1.
[relation] native original Cartier germ assembly from the specified original coefficient/local character data.
[status] construction [scope] does not replace D by its Picard class or a chosen isomorphic sheaf. -/
def divisor (p : Presentation n) :=
  letI := p.geometry.integralNormal.1
  letI := p.geometry.torusOpen
  toricCartierDivisor ℂ p.fan p.colimit p.rays p.coefficients p.localData
    p.geometry.charts p.geometry.cover p.overlap

/-- [source] CLS2011 [locator] invariant ray coefficients of the ACTUAL source pair in6.2.1.
[relation] the actual original coefficient function on original lattice vectors; it is ZERO away from enumerated primitive rays.
[status] construction [scope] summation over the native nonredundant ray enumeration removes technical label choices without changing any original coefficient. -/
def coefficientFunction (p : Presentation n) (u : Lattice n) : ℤ :=
  ∑ ρ : Fin p.rays.count, if p.rays.vector ρ = u then p.coefficients ρ else 0

/-- [source] CLS2011 [locator] source coefficient fidelity in the pair correspondence6.2.1.
[relation] EVERY native original primitive ray retains its EXACT original integer coefficient.
[status] proved [scope] uses the native ray enumeration injectivity; no identification modulo principal characters is made. -/
@[simp] theorem coefficientFunction_ray (p : Presentation n) (ρ : Fin p.rays.count) :
    coefficientFunction p (p.rays.vector ρ) = p.coefficients ρ := by
  simp [coefficientFunction, p.rays.injective.eq_iff]

/-- [source] CLS2011 [locator] fixed ORIGINAL fan and invariant divisor of the pair in6.2.1.
[relation] actual cone collection plus ALL actual original primitive-ray coefficients.
[status] construction [scope] retains principal-character changes and lattice translations as DISTINCT divisors/pairs when coefficients differ. -/
def presentationKey (p : Presentation n) : Set (Cone n) × (Lattice n → ℤ) :=
  ⟨(p.fan.cones : Set (Cone n)), coefficientFunction p⟩

/-- [source] CLS2011 [locator] technical presentations of the SAME original pair in6.2.1.
[relation] equal ORIGINAL cone collections and coefficient functions, with equivalence laws actually proved by equality.
[status] construction [scope] this quotient does NOT identify divisor classes, principal translates, arbitrary abstract scheme isomorphisms or lattice automorphisms. Its actual geometric interpretation is a separate target. -/
def presentationSetoid (n : ℕ) : Setoid (Presentation n) where
  r p q := presentationKey p = presentationKey q
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

/-- [source] CLS2011 [locator] original pairs (X_Sigma,D) in Theorem6.2.1.
[relation] ACTUAL quotient of native ample pair presentations by SAME original fan and coefficient data.
[status] construction [scope] only technical enumeration/chart/local-equation presentations are forgotten; original torus identity and actual divisor are retained. -/
abbrev Pairs (n : ℕ) := Quotient (presentationSetoid n)

/-- [source] CLS2011 [locator] the pair represented by an actual native ample toric divisor in6.2.1.
[relation] actual quotient-class constructor on the ORIGINAL native presentation.
[status] construction [scope] no choice of a different fan or divisor class occurs. -/
def pairClass (p : Presentation n) : Pairs n := Quotient.mk (presentationSetoid n) p

/-- [source] CLS2011 [locator] presentation-independent ORIGINAL pair data in6.2.1.
[relation] actual well-defined descent of original cone collection/coefficient function to the quotient.
[status] construction [scope] well-definedness is proved directly by the defining relation, without an unproved mathematical theorem or Quotient.out representative choice. -/
def pairKey (n : ℕ) : Pairs n → Set (Cone n) × (Lattice n → ℤ) :=
  Quotient.lift presentationKey (fun _ _ h => h)

/-- [source] CLS2011 [locator] original pair data in6.2.1.
[relation] the descended key recovers the EXACT original native presentation data.
[status] proved [scope] actual quotient beta rule. -/
@[simp] theorem pairKey_class (p : Presentation n) : pairKey n (pairClass p) = presentationKey p := rfl

/-- [source] CLS2011 [locator] equality of source pairs in6.2.1.
[relation] equal pair classes iff EXACT original fan/coefficient keys agree.
[status] proved [scope] does not replace the divisor by its actual Cartier class. -/
theorem pairClass_eq_iff (p q : Presentation n) :
    pairClass p = pairClass q ↔ presentationKey p = presentationKey q := by
  constructor
  · intro h
    exact congrArg (pairKey n) h
  · intro h
    exact Quotient.sound h

/-- [source] CLS2011 [locator] ORIGINAL inequalities defining P_D, used in6.2.1.
[relation] actual intersection of half-spaces at EVERY ORIGINAL primitive ray in the actual original fan.
[status] construction [scope] no ray enumeration, canonical-pair choice or unproved convexity/fullness witness is used to define the set. -/
def polytopeOfKey (k : Set (Cone n) × (Lattice n → ℤ)) : Set (RealSpace n) :=
  {m | ∀ u : Lattice n, ConeFaceStatements.PrimitiveLatticeVector u →
    ConeFaceStatements.rayOf u ∈ k.1 → -(k.2 u : ℝ) ≤ realPairing m (realize u)}

/-- [source] CLS2011 [locator] the ACTUAL source map (X_Sigma,D) to P_D in6.2.1.
[relation] actual original ray-inequality polyhedron of the presentation-independent pair.
[status] construction [scope] no arbitrary function or quotient representative is selected. Lattice/full-dimensional conclusions are separate targets. -/
def pairPolytope (n : ℕ) (q : Pairs n) : Set (RealSpace n) := polytopeOfKey (pairKey n q)

/-- [source] CLS2011 [locator] agreement with ORIGINAL P_D in Theorem6.2.1.
[relation] the presentation-independent actual half-space construction equals EVERY native original presentation's actual coefficient polyhedron.
[status] statement; unproved [scope] includes completeness of primitive-ray enumeration and uniqueness of the original primitive generator, not assumed by an arbitrary index set. -/
def presentationPolytopeStatement (p : Presentation n) : Prop :=
  pairPolytope n (pairClass p) = coefficientPolyhedron p.rays p.coefficients

/-- [source] CLS2011 [locator] the canonical pair (X_P,D_P) in6.2.1.
[relation] EXACT original normal-fan collection and EVERY original canonical minimum coefficient.
[status] definition [scope] does NOT include either inverse-map identity or P_(D_P)=P as an assumed field; canonical ample-presentation existence remains a target. -/
def IsCanonical (p : Presentation n) (P : FullPolytopes n) : Prop :=
  (p.fan.cones : Set (Cone n)) = CLS.Chapter02.NormalFans.normalFan P.val ∧
  ∀ ρ : Fin p.rays.count, (p.coefficients ρ : ℝ) =
    -PolytopeDivisors.minimumFunction P.val (realize (p.rays.vector ρ))

/-- [source] CLS2011 [locator] canonical-pair existence in6.2.1, using6.1.10.
[relation] EVERY ORIGINAL full-dimensional lattice polytope admits an ACTUAL geometrically ample canonical original pair presentation.
[status] statement; unproved [scope] all native chart geometry/local Cartier/overlap/actual ampleness witnesses are outputs inside the source presentation; no inverse identity is assumed. -/
def canonicalExistenceStatement (n : ℕ) : Prop := ∀ P : FullPolytopes n,
  ∃ p : Presentation n, IsCanonical p P

/-- [source] CLS2011 [locator] P_D full-dimensional lattice in6.2.1, using6.1.14.
[relation] the ACTUAL pair-polyhedron map lands in the ORIGINAL full-dimensional lattice polytope set for EVERY actual ample pair.
[status] statement; unproved [scope] fullness is concluded from geometric original ampleness, not included in the pair presentation. -/
def fullPolytopeStatement (n : ℕ) : Prop := ∀ q : Pairs n,
  CLS.Chapter02.Polytopes.LatticePolytope (pairPolytope n q) ∧
    CLS.Chapter02.Polytopes.FullDimensional (pairPolytope n q)

end Toric.FullBook.AmpleToricPairs
