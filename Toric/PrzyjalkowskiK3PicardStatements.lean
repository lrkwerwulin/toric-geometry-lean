module
public import Toric.PrzyjalkowskiK3Statements
public import Toric.PrzyjalkowskiLatticeStatements
public import Toric.PrzyjalkowskiPositivityStatements
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-!
# Cartier-class intersection and the concrete K3 lattice
The intersection value is constructed from the actual sheaf-cohomology Euler
characteristic. It is not an arbitrary bilinear form assigned to a Picard rank.
Descent and bilinearity are named proof obligations; the ensuing quotient map
and bilinear form take those exact obligations as explicit arguments.
The underlying divisor class group is the local project's actual Cartier
quotient. Its interpretation as the sheaf Picard group remains an explicit
comparison, rather than being silently assumed by a renamed carrier type.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open LinearMap (BilinForm)
open scoped TensorProduct
namespace Toric.PrzyjalkowskiK3PicardStatements
open CartierDivisorStatements CartierSheafStatements
open PrzyjalkowskiSheafCohomologyStatements PrzyjalkowskiK3Statements
open PrzyjalkowskiLatticeStatements PrzyjalkowskiPositivityStatements
variable (X : Scheme.{0}) [IsIntegral X] (s : X ⟶ Spec (CommRingCat.of ℂ))

/-- The quotient inherits commutativity from the actual Cartier divisor group.
[source] Mathlib401d; ToricLocal20261125
[locator] QuotientAddGroup.Quotient.addGroup; CartierDivisorStatements.CartierClassGroup.
[relation] proved_quotient_structure_compatibility
[status] proved
[scope] A construction proof of commutativity, not an existence assertion about the Picard group.
-/
instance cartierClassAddCommGroup : AddCommGroup (CartierClassGroup X) :=
  { (inferInstance : AddGroup (CartierClassGroup X)) with
    add_comm := by
      intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro D E
      exact congrArg (cartierClassMap X) (add_comm D E) }

/-- The surface Euler characteristic of the actual Cartier line sheaf.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, Definition 5.24; Huybrechts Chapter 1, Riemann–Roch and the Picard group.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] definition
[scope] The three-term expression agrees with full Euler characteristic only after cohomology above dimension two vanishes; that prerequisite is stated below.
-/
def cartierSurfaceEulerCharacteristic (D : CartierDivisor X) : ℤ :=
  ∑ i ∈ Finset.range 3, (-1 : ℤ)^i *
    (Module.finrank ℂ (sheafCohomology s (cartierSheaf X D) i) : ℤ)

/-- Finiteness of every Cartier-sheaf cohomology group on a proper surface.

[source] Stacks02O3; ToricLocal20261125; AxiomStacksF56a316
[locator] Stacks Lemma 30.19.2; actual locally free Cartier sheaf.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] statement
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def cartierCohomologyFiniteStatement (_hp : IsProper s)
    (D : CartierDivisor X) (i : ℕ) : Prop :=
  Module.Finite ℂ (sheafCohomology s (cartierSheaf X D) i)

/-- Vanishing above the actual surface dimension.

[source] Stacks02UZ; ToricLocal20261125
[locator] Stacks Proposition 20.20.7, Grothendieck vanishing.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] statement
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def surfaceCartierCohomologyVanishingStatement (_hp : IsProper s)
    (_hs : SmoothOfRelativeDimension 2 s) (D : CartierDivisor X) (i : ℕ)
    (_hi : 2 < i) : Prop :=
  Subsingleton (sheafCohomology s (cartierSheaf X D) i)

/-- The exact descent property of Euler characteristic on Cartier classes.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, Definition 5.24; Huybrechts Chapter 1, Riemann–Roch and the Picard group.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] statement
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def cartierEulerDescentStatement : Prop :=
  ∀ D E : CartierDivisor X, cartierClassMap X D = cartierClassMap X E →
    cartierSurfaceEulerCharacteristic X s D = cartierSurfaceEulerCharacteristic X s E

/-- Euler characteristic on the actual quotient, using its exact descent proof.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, Definition 5.24; Huybrechts Chapter 1, Riemann–Roch and the Picard group.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] definition
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def classEulerCharacteristic (h : cartierEulerDescentStatement X s) :
    CartierClassGroup X → ℤ :=
  Quotient.lift (cartierSurfaceEulerCharacteristic X s)
    (fun D E hDE => h D E (Quotient.sound hDE))

/-- The second difference of Euler characteristic defining divisor intersection.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, Definition 5.24; Huybrechts Chapter 1, Riemann–Roch and the Picard group.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] definition
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def classIntersectionValue (h : cartierEulerDescentStatement X s)
    (a b : CartierClassGroup X) : ℤ :=
  classEulerCharacteristic X s h (a+b) - classEulerCharacteristic X s h a -
    classEulerCharacteristic X s h b + classEulerCharacteristic X s h 0

/-- The exact four linearity laws needed to construct the integral bilinear form.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, Definition 5.24; Huybrechts Chapter 1, Riemann–Roch and the Picard group.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] statement
[scope] This is the exact construction obligation. The assertion that it holds for a K3 surface is separately stated with the geometric hypotheses, below.
-/
def classIntersectionBilinearityStatement (h : cartierEulerDescentStatement X s) : Prop :=
  (∀ a b c, classIntersectionValue X s h (a+b) c =
    classIntersectionValue X s h a c + classIntersectionValue X s h b c) ∧
  (∀ (r : ℤ) a b, classIntersectionValue X s h (r • a) b =
    r • classIntersectionValue X s h a b) ∧
  (∀ a b c, classIntersectionValue X s h a (b+c) =
    classIntersectionValue X s h a b + classIntersectionValue X s h a c) ∧
  (∀ (r : ℤ) a b, classIntersectionValue X s h a (r • b) =
    r • classIntersectionValue X s h a b)

/-- The actual integral intersection form on Cartier classes.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, Definition 5.24; Huybrechts Chapter 1, Riemann–Roch and the Picard group.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] definition
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def classIntersectionForm (h : cartierEulerDescentStatement X s)
    (hb : classIntersectionBilinearityStatement X s h) : BilinForm ℤ (CartierClassGroup X) :=
  LinearMap.mk₂ ℤ (classIntersectionValue X s h) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2

/-- Rationalization of the actual divisor class group.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, Definition 5.24; Huybrechts Chapter 1, Riemann–Roch and the Picard group.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] definition
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
abbrev RationalCartierClassSpace := ℚ ⊗[ℤ] CartierClassGroup X

/-- The actual class-to-rationalization map.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, Definition 5.24; Huybrechts Chapter 1, Riemann–Roch and the Picard group.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] definition
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def classRationalization : CartierClassGroup X →ₗ[ℤ] RationalCartierClassSpace X :=
  TensorProduct.mk ℤ ℚ (CartierClassGroup X) 1

/-- The integral image in the rationalized class space.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, Definition 5.24; Huybrechts Chapter 1, Riemann–Roch and the Picard group.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] definition
[scope] A genuine integral submodule. Torsion-freeness, finite generation, and the Picard interpretation are stated separately; no arbitrary lattice is assigned to X.
-/
def cartierClassLattice : Submodule ℤ (RationalCartierClassSpace X) :=
  LinearMap.range (classRationalization X)

/-- Scalar extension of the constructed intersection form.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, Definition 5.24; Huybrechts Chapter 1, Riemann–Roch and the Picard group.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] definition
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def rationalClassIntersectionForm (h : cartierEulerDescentStatement X s)
    (hb : classIntersectionBilinearityStatement X s h) :
    BilinForm ℚ (RationalCartierClassSpace X) :=
  (classIntersectionForm X s h hb).baseChange ℚ

/-- K3 Riemann–Roch supplies the exact bilinearity obligation.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, Definition 5.24; Huybrechts Chapter 1, Riemann–Roch and the Picard group.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] statement
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def k3IntersectionBilinearityStatement (_hK3 : IsK3Surface s)
    (h : cartierEulerDescentStatement X s) : Prop :=
  classIntersectionBilinearityStatement X s h

/-- Euler characteristic of the K3 structure sheaf.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, Definition 5.24; Huybrechts Chapter 1, Riemann–Roch and the Picard group.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] statement
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def k3EulerZeroStatement (_hK3 : IsK3Surface s) : Prop :=
  cartierSurfaceEulerCharacteristic X s 0 = 2

/-- The K3 Riemann–Roch identity in an integral form without division.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, Definition 5.24; Huybrechts Chapter 1, Riemann–Roch and the Picard group.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] statement
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def k3RiemannRochStatement (_hK3 : IsK3Surface s)
    (h : cartierEulerDescentStatement X s) (a : CartierClassGroup X) : Prop :=
  2 * classEulerCharacteristic X s h a = 4 + classIntersectionValue X s h a a

/-- The Euler second difference is symmetric.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, Definition 5.24; Huybrechts Chapter 1, Riemann–Roch and the Picard group.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] statement
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def intersectionSymmetryStatement (h : cartierEulerDescentStatement X s)
    (hb : classIntersectionBilinearityStatement X s h) : Prop :=
  (classIntersectionForm X s h hb).IsSymm

/-- The rational form evaluates to the original integral intersection on classes.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, Definition 5.24; Huybrechts Chapter 1, Riemann–Roch and the Picard group.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] statement
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def rationalIntersectionOnClassesStatement (h : cartierEulerDescentStatement X s)
    (hb : classIntersectionBilinearityStatement X s h) (a b : CartierClassGroup X) : Prop :=
  rationalClassIntersectionForm X s h hb (classRationalization X a)
    (classRationalization X b) = (classIntersectionValue X s h a b : ℚ)

/-- No divisor class is lost by rationalization on a K3 surface.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, Definition 5.24; Huybrechts Chapter 1, Riemann–Roch and the Picard group.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] statement
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def k3ClassRationalizationInjectiveStatement (_hK3 : IsK3Surface s) : Prop :=
  Function.Injective (classRationalization X)

/-- The actual rationalized Cartier class group is finite dimensional.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, Definition 5.24; Huybrechts Chapter 1, Riemann–Roch and the Picard group.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] statement
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def k3CartierClassFiniteStatement (_hK3 : IsK3Surface s) : Prop :=
  Module.Finite ℚ (RationalCartierClassSpace X) ∧ IsFullLattice (cartierClassLattice X)

/-- The K3 divisor lattice is even and its rational intersection is nondegenerate.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, Definition 5.24; Huybrechts Chapter 1, Riemann–Roch and the Picard group.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] statement
[scope] The complex algebraic K3 hypothesis is essential. Projectivity for proper algebraic K3 surfaces and the Hodge index theorem supply nondegeneracy.
-/
def k3PicardLatticeEvenNondegenerateStatement (_hK3 : IsK3Surface s)
    (h : cartierEulerDescentStatement X s)
    (hb : classIntersectionBilinearityStatement X s h) : Prop :=
  IsEvenLattice (rationalClassIntersectionForm X s h hb) (cartierClassLattice X) ∧
    (rationalClassIntersectionForm X s h hb).Nondegenerate

/-- The actual rank and signature of the divisor intersection lattice.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, Definition 5.24; Huybrechts Chapter 1, Riemann–Roch and the Picard group.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] statement
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def k3PicardSignatureStatement (_hK3 : IsK3Surface s)
    (h : cartierEulerDescentStatement X s)
    (hb : classIntersectionBilinearityStatement X s h) {r : ℕ}
    (b : Module.Basis (Fin r) ℤ (cartierClassLattice X)) : Prop :=
  1 ≤ r ∧ r ≤ 20 ∧
    latticeSignature (rationalClassIntersectionForm X s h hb) (cartierClassLattice X) b =
      (1, r-1)

/-- Descent-proof independence of the actual intersection value.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, Definition 5.24; Huybrechts Chapter 1, Riemann–Roch and the Picard group.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] statement
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def intersectionProofIndependentStatement (h h' : cartierEulerDescentStatement X s)
    (a b : CartierClassGroup X) : Prop :=
  classIntersectionValue X s h a b = classIntersectionValue X s h' a b

variable {X s}

/-- The E8 Cartan matrix in a stated numbering, extended by zero outside eight nodes.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, N = H^3 direct sum E8(-1)^2; Huybrechts lattice chapter.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] definition
[scope] Chain 0-1-2-3-4-5-6 with the eighth node 7 attached at 2. Symmetry, determinant and definiteness are explicit targets; the numbering is part of the definition.
-/
def e8Coefficient (i j : ℕ) : ℤ :=
  if i < 8 ∧ j < 8 then
    if i = j then 2 else
      if (i+1=j ∧ j≤6) ∨ (j+1=i ∧ i≤6) ∨ (i=2 ∧ j=7) ∨ (i=7 ∧ j=2)
        then -1 else 0
  else 0

/-- The actual E8 matrix over the integers.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, E8(-1) summands.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] definition
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def e8Gram : Matrix (Fin 8) (Fin 8) ℤ := fun i j => e8Coefficient i.val j.val

/-- A concrete 22 by 22 K3 intersection matrix.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, displayed N = H ⊕ H ⊕ H ⊕ E8(-1) ⊕ E8(-1).
[relation] concrete_cartier_intersection_or_lattice_construction
[status] definition
[scope] Three hyperbolic 2 by 2 blocks and two negative E8 blocks, with all cross blocks zero.
-/
def k3Gram : Matrix (Fin 22) (Fin 22) ℚ := fun i j =>
  if i.val < 6 ∧ j.val < 6 then
    if i.val / 2 = j.val / 2 ∧ i ≠ j then 1 else 0
  else if 6 ≤ i.val ∧ i.val < 14 ∧ 6 ≤ j.val ∧ j.val < 14 then
    -(e8Coefficient (i.val-6) (j.val-6) : ℚ)
  else if 14 ≤ i.val ∧ 14 ≤ j.val then
    -(e8Coefficient (i.val-14) (j.val-14) : ℚ)
  else 0

/-- The bilinear form of the explicit K3 matrix.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, displayed K3 lattice.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] definition
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def k3LatticeForm : BilinForm ℚ (Fin 22 → ℚ) := Matrix.toBilin' k3Gram

/-- The integral coordinate lattice in the explicit rational K3 space.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, displayed K3 lattice.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] definition
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def standardK3Lattice : Submodule ℤ (Fin 22 → ℚ) :=
  Submodule.span ℤ (Set.range (fun i : Fin 22 => Pi.single i (1 : ℚ)))

/-- The integer E8 determinant required by unimodularity.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4; standard E8 Cartan lattice.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] statement
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def e8DeterminantStatement : Prop := Matrix.det e8Gram = 1

/-- The concrete K3 lattice is full, even, unimodular and has symmetric form.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4; Huybrechts lattice chapter.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] statement
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def standardK3LatticePropertiesStatement : Prop :=
  IsFullLattice standardK3Lattice ∧ IsEvenLattice k3LatticeForm standardK3Lattice ∧
    IsUnimodular k3LatticeForm standardK3Lattice ∧ k3LatticeForm.IsSymm ∧
      k3LatticeForm.Nondegenerate

/-- The concrete K3 lattice has signature (3,19).

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4; K3 intersection lattice.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] statement
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def standardK3SignatureStatement : Prop :=
  let q := Matrix.toQuadraticForm' (k3Gram.map (algebraMap ℚ ℝ))
  sigPos q = 3 ∧ sigNeg q = 19

/-- Hyperbolic-plane identification by an actual integral linear equivalence.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4, displayed matrix H = [[0,1],[1,0]].
[relation] concrete_cartier_intersection_or_lattice_construction
[status] definition
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def IsHyperbolicPlane (U : Submodule ℤ (Fin 22 → ℚ)) : Prop :=
  ∃ e : U ≃ₗ[ℤ] (Fin 2 → ℤ), ∀ x y : U,
    k3LatticeForm x.val y.val = ((e x 0 * e y 1 + e x 1 * e y 0 : ℤ) : ℚ)

/-- The actual orthogonal lattice in the fixed K3 lattice.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Definition 5.24 and the immediately preceding orthogonal decomposition.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] definition
[scope] Actual Cartier sheaves, derived cohomology, quotient classes and linear maps; the exact missing comparison is exposed as a proposition target.
-/
def k3OrthogonalLattice (K : Submodule ℤ (Fin 22 → ℚ)) :
    Submodule ℤ (Fin 22 → ℚ) :=
  standardK3Lattice ⊓
    (k3LatticeForm.orthogonal (Submodule.span ℚ (K : Set (Fin 22 → ℚ)))).restrictScalars ℤ

/-- The Dolgachev–Nikulin orthogonal-splitting condition on actual sublattices.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Definition 5.24, with K-perp = H ⊕ L.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] definition
[scope] The direct sum is internal, integral and orthogonal. The lattice condition is not by itself a definition of a family of K3 surfaces; actual family conditions are a separate layer.
-/
def AreDolgachevNikulinDualLattices
    (K L : Submodule ℤ (Fin 22 → ℚ)) : Prop :=
  IsPrimitiveIn K standardK3Lattice ∧ IsPrimitiveIn L standardK3Lattice ∧
  ∃ U : Submodule ℤ (Fin 22 → ℚ), U ≤ standardK3Lattice ∧ IsHyperbolicPlane U ∧
    U ⊓ L = ⊥ ∧ U ⊔ L = k3OrthogonalLattice K ∧
      ∀ u ∈ U, ∀ l ∈ L, k3LatticeForm u l = 0

/-- The lattice orthogonal-splitting condition forces the mirror rank sum.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Definition 5.24 and ranks in the orthogonal splitting.
[relation] concrete_cartier_intersection_or_lattice_construction
[status] statement
[scope] This target additionally needs nondegeneracy of K; that hypothesis is explicitly added in the statement below, rather than inferred merely from primitivity.
-/
def dolgachevNikulinRankStatement
    (K L : Submodule ℤ (Fin 22 → ℚ))
    (_h : AreDolgachevNikulinDualLattices K L)
    (_hK : (restrictedForm k3LatticeForm (Submodule.span ℚ (K : Set (Fin 22 → ℚ)))).Nondegenerate) : Prop :=
  Module.finrank ℤ K + Module.finrank ℤ L = 20

/-- The geometric Cartier lattice admits a primitive isometric embedding in the K3 lattice.

[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4; Huybrechts, Picard lattice as a primitive sublattice of H²(X,Z).
[relation] concrete_cartier_intersection_or_lattice_construction
[status] statement
[scope] The embedding is a target, not a supplied replacement for the actual Cartier intersection lattice. Identification of the standard K3 lattice with singular cohomology is a further topological comparison, not claimed proved here.
-/
def k3PicardPrimitiveEmbeddingStatement (X : Scheme.{0}) [IsIntegral X]
    (s : X ⟶ Spec (CommRingCat.of ℂ)) (_hK3 : IsK3Surface s)
    (h : cartierEulerDescentStatement X s)
    (hb : classIntersectionBilinearityStatement X s h) : Prop :=
  ∃ e : CartierClassGroup X →ₗ[ℤ] (Fin 22 → ℚ),
    Function.Injective e ∧ IsPrimitiveIn (LinearMap.range e) standardK3Lattice ∧
      ∀ a b, k3LatticeForm (e a) (e b) = (classIntersectionValue X s h a b : ℚ)

end Toric.PrzyjalkowskiK3PicardStatements
