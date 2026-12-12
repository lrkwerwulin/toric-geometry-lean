module

public import Toric.FanSchemeStatements
public import Toric.OrbitConeStatements
public import Toric.CLS.Chapter02.FanIncidence

/-!
# CLS §§3.1--3.2: actual fan diagrams and affine orbit geometry

The downloaded project supplies the actual affine schemes, arrows, monomial
projections and orbit points. Here the gluing existence claim is combined with
the geometric conclusions, rather than silently assuming a global toric scheme.
Full global orbit and torus-action identifications remain separate work.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.FanGeometry

open FanoMirrorStatements ConeMorphismStatements FanSchemeStatements OrbitConeStatements
variable {n : ℕ}

/-- [source] CLS2011 [locator] Definition 3.1.2, p.106.
[relation] the literal finite-collection fan predicate, including the empty collection convention.
[status] definition reuse [scope] uses the exposed-face predicate of Chapter 1. -/
abbrev IsFanCollection (S : Set (Cone n)) := Toric.CLS.Chapter02.NormalFans.IsFan S

/-- [source] CLS2011 [locator] Definition 3.1.2, p.106.
[relation] support of the actual cone collection, defined also for the empty collection.
[status] definition [scope] this definition assumes no completeness. -/
def fanSupport (S : Set (Cone n)) : Set (RealSpace n) := {x | ∃ C ∈ S, x ∈ C}

/-- [source] CLS2011 [locator] Definition 3.1.2, p.106.
[relation] the r-dimensional members of the actual cone collection.
[status] definition [scope] filters the original cones by their actual span dimension. -/
def dimensionStratum (S : Set (Cone n)) (r : ℕ) : Set (Cone n) :=
  {C | C ∈ S ∧ ConeFaceStatements.coneDimension C = r}

/-- [source] CLS2011 [locator] Definition 3.1.2, p.106.
[relation] the already constructed finite rational fan with actual face and intersection axioms.
[status] definition reuse [scope] the nonempty convention includes the zero cone. -/
abbrev Fan (n : ℕ) := FiniteRationalFan n

/-- [source] CLS2011 [locator] Definition 3.1.2 and the construction of X_Sigma, pp.106--107.
[relation] nonempty literal fan collections agree with the bundled Mathlib-face convention.
[status] statement; unproved [scope] emptiness is excluded only in this bridge to the nonempty bundle. -/
def fanBundleComparisonStatement (S : Set (Cone n)) : Prop :=
  IsFanCollection S → S.Nonempty → ∃ F : Fan n, (F.cones : Set (Cone n)) = S

/-- [source] CLS2011 [locator] Definition 3.1.2, p.106, support of a fan.
[relation] actual union of all cone point sets.
[status] definition [scope] finite-dimensional coordinate lattice as in the original project. -/
def support (fan : Fan n) : Set (RealSpace n) :=
  {x | ∃ C ∈ fan.cones, x ∈ C}

/-- [source] CLS2011 [locator] Definition 3.1.2, p.106, r-dimensional cones.
[relation] dimension-filtered actual cone collection.
[status] definition [scope] dimension uses the linear span of the actual cone. -/
def conesOfDimension (fan : Fan n) (r : ℕ) : Set (Cone n) :=
  {C | C ∈ fan.cones ∧ ConeFaceStatements.coneDimension C = r}

/-- [source] CLS2011 [locator] Proposition 3.1.3, p.107.
[relation] the dual intersection semigroup is the literal sum of the two dual semigroups.
[status] statement; unproved [scope] the common fan is a genuine input hypothesis. -/
def dualSemigroupIntersectionStatement (fan : Fan n) (C D : Cone n) : Prop :=
  C ∈ fan.cones → D ∈ fan.cones →
    (dualSemigroup (C ⊓ D) : Set (Lattice n)) =
      Set.image2 (fun a b : Lattice n => a+b)
        (dualSemigroup C : Set (Lattice n)) (dualSemigroup D : Set (Lattice n))

/-- [source] CLS2011 [locator] Theorem 3.1.5 and preceding gluing, pp.107--108.
[relation] existence and geometric properties of the same actual affine-chart colimit.
[status] statement; unproved [scope] the global torus action and classification are not hidden in this package. -/
def fanSchemeExistenceStatement (fan : Fan n) : Prop :=
  diagramOpenImmersionStatement ℂ fan ∧ diagramLocallyDirectedStatement ℂ fan ∧
    ∃ h : HasColimit (chartDiagram ℂ fan),
      fanFiniteTypeStatement ℂ fan h ∧ fanSeparatedStatement ℂ fan h ∧
      fanIntegralNormalStatement ℂ fan h ∧ chartOpenImmersionStatement ℂ fan h ∧
      chartCoverStatement ℂ fan h ∧
      ∀ C D : ConeIndex fan, chartIntersectionPullbackStatement ℂ fan h C D

/-- [source] CLS2011 [locator] Theorem 3.1.19(a), p.113.
[relation] geometric smoothness of the actual glued scheme is equivalent to the lattice-basis cone condition.
[status] statement; unproved [scope] colimit existence is explicit until fanSchemeExistenceStatement is proved. -/
def smoothFanSchemeStatement (fan : Fan n) (h : HasColimit (chartDiagram ℂ fan)) : Prop :=
  Smooth (gluedStructureMap ℂ fan h) ↔ FanoMirrorStatements.IsSmooth fan

/-- [source] CLS2011 [locator] Theorem 3.4.6 and Definition 3.4.10, pp.142--143.
[relation] actual scheme properness is compared with full support of the fan.
[status] statement; unproved [scope] analytic compactness and the classical-point comparison remain separate. -/
def properFanSchemeStatement (fan : Fan n) (h : HasColimit (chartDiagram ℂ fan)) : Prop :=
  IsProper (gluedStructureMap ℂ fan h) ↔ IsComplete fan

/-- [source] CLS2011 [locator] Lemma 3.2.4(a), p.118.
[relation] the actual annihilator character lattice has complementary rank.
[status] statement; unproved [scope] rationality and strong convexity are explicit. -/
def orbitCharacterRankStatement (C : Cone n) : Prop :=
  RationalPolyhedral C → StronglyConvex C →
    Module.finrank ℤ (annihilatorLattice C) + ConeFaceStatements.coneDimension C = n

/-- [source] CLS2011 [locator] Lemma 3.2.5, pp.118--119.
[relation] the actual torus orbit is parametrized by its annihilator-lattice characters and has exactly the stated nonvanishing pattern.
[status] statement; unproved [scope] this is the affine-chart part of the global orbit correspondence. -/
def affineOrbitParametrizationStatement {C F : Cone n} (hC : RationalPolyhedral C)
    (hFC : F.IsFaceOf C) : Prop :=
  orbitPointParametrizationStatement hC hFC ∧
    ∀ p : SemigroupPoint ℂ (dualSemigroup C), orbitCharacterCriterionStatement hC hFC p

/-- [source] CLS2011 [locator] Theorem 3.2.6(d) and Proposition 3.2.7, pp.119--121.
[relation] the orbit closure has the explicit monomial quotient, actual closed immersion and the same rational-point closure.
[status] statement; unproved [scope] generic scheme points and complex orbit points are explicitly distinguished. -/
def affineOrbitClosureStatement {C F : Cone n} (hC : RationalPolyhedral C)
    (hFC : F.IsFaceOf C) : Prop :=
  StronglyConvex C → orbitMonomialKernelStatement ℂ hFC.le ∧
    orbitQuotientPresentationStatement ℂ hFC.le ∧
    orbitClosureClosedImmersionStatement ℂ hC hFC.le ∧
    orbitClosureGenericImageStatement ℂ hC hFC.le ∧
    orbitRationalClosureStatement hC hFC

end Toric.FullBook.FanGeometry
