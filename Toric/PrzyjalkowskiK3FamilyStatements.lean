module
public import Toric.PrzyjalkowskiK3PicardStatements
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Actual K3 families in the Dolgachev–Nikulin definition
A family is a smooth proper scheme morphism with actual K3 fibres over complex
points. Picard markings are isometric embeddings of the actual Cartier class
groups with their Euler-derived intersection values. Generic equality is made
precise as equality away from a countable union of proper closed subsets,
with a nonempty complement explicitly required. It is not falsely strengthened
to constancy on one Zariski open set (Picard rank may jump on countably many loci).
This is a marked algebraic-family interpretation of Definition 5.24; it does not
assert that a fine moduli space or a global marking of the H² local system has
been constructed.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Toric.PrzyjalkowskiK3FamilyStatements
open CartierDivisorStatements PrzyjalkowskiK3Statements
open PrzyjalkowskiK3PicardStatements PrzyjalkowskiLatticeStatements

/-- A genuine smooth proper family of complex algebraic K3 surfaces.
[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4 immediately preceding and including Definition 5.24; Huybrechts Picard-lattice and moduli chapters.
[relation] marked_algebraic_family_interpretation
[status] definition
[scope] Actual scheme fibres and actual divisor-class intersection values; no formal label stands in for a K3 surface.
-/
structure K3Family where
  base : Scheme.{0}
  baseStructure : base ⟶ Spec (CommRingCat.of ℂ)
  baseIntegral : IsIntegral base
  baseFiniteType : LocallyOfFiniteType baseStructure
  baseQuasiCompact : QuasiCompact baseStructure
  totalSpace : Scheme.{0}
  projection : totalSpace ⟶ base
  proper : IsProper projection
  smooth : SmoothOfRelativeDimension 2 projection
  k3Fibers : ∀ b : Spec (CommRingCat.of ℂ) ⟶ base,
    b ≫ baseStructure = 𝟙 _ → IsK3Surface (pullback.snd projection b)

/-- Complex points of the actual base with the scalar-compatibility equation.
[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4 immediately preceding and including Definition 5.24; Huybrechts Picard-lattice and moduli chapters.
[relation] marked_algebraic_family_interpretation
[status] definition
[scope] Actual scheme fibres and actual divisor-class intersection values; no formal label stands in for a K3 surface.
-/
abbrev ComplexBasePoint (F : K3Family) :=
  {b : Spec (CommRingCat.of ℂ) ⟶ F.base // b ≫ F.baseStructure = 𝟙 _}

/-- The categorical fibre over a complex base point.
[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4 immediately preceding and including Definition 5.24; Huybrechts Picard-lattice and moduli chapters.
[relation] marked_algebraic_family_interpretation
[status] definition
[scope] Actual scheme fibres and actual divisor-class intersection values; no formal label stands in for a K3 surface.
-/
abbrev familyFiber (F : K3Family) (b : ComplexBasePoint F) : Scheme.{0} :=
  pullback F.projection b.val

/-- The actual complex structural map on the fibre.
[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4 immediately preceding and including Definition 5.24; Huybrechts Picard-lattice and moduli chapters.
[relation] marked_algebraic_family_interpretation
[status] definition
[scope] Actual scheme fibres and actual divisor-class intersection values; no formal label stands in for a K3 surface.
-/
def familyFiberStructure (F : K3Family) (b : ComplexBasePoint F) :
    familyFiber F b ⟶ Spec (CommRingCat.of ℂ) :=
  pullback.snd F.projection b.val

/-- The fibre integrality instance follows from the stated K3 fibre condition.
[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4 immediately preceding and including Definition 5.24; Huybrechts Picard-lattice and moduli chapters.
[relation] marked_algebraic_family_interpretation
[status] proved
[scope] Actual scheme fibres and actual divisor-class intersection values; no formal label stands in for a K3 surface.
-/
instance familyFiberIntegral (F : K3Family) (b : ComplexBasePoint F) :
    IsIntegral (familyFiber F b) :=
  (F.k3Fibers b.val b.property).1

/-- The exact construction obligations for the actual intersection forms on fibres.
[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4 immediately preceding and including Definition 5.24; Huybrechts Picard-lattice and moduli chapters.
[relation] marked_algebraic_family_interpretation
[status] definition
[scope] These fields are the named descent and bilinearity obligations on constructed cohomology, not arbitrary predicate certificates. Their existence is an explicit target below.
-/
structure FamilyIntersectionData (F : K3Family) where
  descent : ∀ b : ComplexBasePoint F,
    cartierEulerDescentStatement (familyFiber F b) (familyFiberStructure F b)
  bilinearity : ∀ b : ComplexBasePoint F,
    classIntersectionBilinearityStatement (familyFiber F b) (familyFiberStructure F b) (descent b)

/-- A pointwise primitive isometric Picard marking in the concrete K3 lattice.
[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4 immediately preceding and including Definition 5.24; Huybrechts Picard-lattice and moduli chapters.
[relation] marked_algebraic_family_interpretation
[status] definition
[scope] A marking is actual linear-map data. No flatness or global triviality of the H² local system is claimed; the family predicate below uses the lattice containment and generic equality appearing in the review.
-/
structure FamilyPicardMarking (F : K3Family) (H : FamilyIntersectionData F) where
  embedding : ∀ b : ComplexBasePoint F,
    CartierClassGroup (familyFiber F b) →ₗ[ℤ] (Fin 22 → ℚ)
  injective : ∀ b, Function.Injective (embedding b)
  primitive : ∀ b, IsPrimitiveIn (LinearMap.range (embedding b)) standardK3Lattice
  isometry : ∀ b a c, k3LatticeForm (embedding b a) (embedding b c) =
    (classIntersectionValue (familyFiber F b) (familyFiberStructure F b) (H.descent b) a c : ℚ)

/-- Avoidance of every exceptional closed subset at an actual complex point.
[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4 immediately preceding and including Definition 5.24; Huybrechts Picard-lattice and moduli chapters.
[relation] marked_algebraic_family_interpretation
[status] definition
[scope] Actual scheme fibres and actual divisor-class intersection values; no formal label stands in for a K3 surface.
-/
def AvoidsExceptional (F : K3Family) (bad : ℕ → Set F.base)
    (b : ComplexBasePoint F) : Prop :=
  ∀ j : ℕ, ∀ x : Spec (CommRingCat.of ℂ), b.val x ∉ bad j

/-- The actual family has Picard lattice K at very general complex points.
[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4 immediately preceding and including Definition 5.24; Huybrechts Picard-lattice and moduli chapters.
[relation] marked_algebraic_family_interpretation
[status] definition
[scope] Very-general equality is explicitly nonvacuous. A countable union is used because replacing it by a single Zariski exceptional subset would be mathematically too strong.
-/
def HasGenericPicardLattice (F : K3Family) (H : FamilyIntersectionData F)
    (M : FamilyPicardMarking F H) (K : Submodule ℤ (Fin 22 → ℚ)) : Prop :=
  (∀ b, K ≤ LinearMap.range (M.embedding b)) ∧
  ∃ bad : ℕ → Set F.base,
    (∀ j, IsClosed (bad j) ∧ bad j ≠ Set.univ) ∧
    (∃ b : ComplexBasePoint F, AvoidsExceptional F bad b) ∧
      ∀ b, AvoidsExceptional F bad b → LinearMap.range (M.embedding b) = K

/-- Definition 5.24 for two actual marked algebraic families.
[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4 immediately preceding and including Definition 5.24; Huybrechts Picard-lattice and moduli chapters.
[relation] marked_algebraic_family_interpretation
[status] definition
[scope] The lattice splitting, genuine fibres, primitive embeddings, actual intersection, containment in every fibre and very-general equality are all present. Moduli representability and a global local-system marking are not part of this definition.
-/
def AreDolgachevNikulinDualFamilies (F G : K3Family)
    (K L : Submodule ℤ (Fin 22 → ℚ)) : Prop :=
  AreDolgachevNikulinDualLattices K L ∧
    ∃ HF : FamilyIntersectionData F, ∃ HG : FamilyIntersectionData G,
      ∃ MF : FamilyPicardMarking F HF, ∃ MG : FamilyPicardMarking G HG,
        HasGenericPicardLattice F HF MF K ∧ HasGenericPicardLattice G HG MG L

/-- Existence of the exact family-intersection construction obligations.
[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4 immediately preceding and including Definition 5.24; Huybrechts Picard-lattice and moduli chapters.
[relation] marked_algebraic_family_interpretation
[status] statement
[scope] Actual scheme fibres and actual divisor-class intersection values; no formal label stands in for a K3 surface.
-/
def familyIntersectionDataExistsStatement (F : K3Family) : Prop :=
  Nonempty (FamilyIntersectionData F)

/-- Existence of pointwise primitive Picard markings.
[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4 immediately preceding and including Definition 5.24; Huybrechts Picard-lattice and moduli chapters.
[relation] marked_algebraic_family_interpretation
[status] statement
[scope] Actual scheme fibres and actual divisor-class intersection values; no formal label stands in for a K3 surface.
-/
def familyPicardMarkingExistsStatement (F : K3Family)
    (H : FamilyIntersectionData F) : Prop :=
  Nonempty (FamilyPicardMarking F H)

/-- Every fibre has the required primitive embedded divisor-class lattice.
[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4 immediately preceding and including Definition 5.24; Huybrechts Picard-lattice and moduli chapters.
[relation] marked_algebraic_family_interpretation
[status] statement
[scope] Actual scheme fibres and actual divisor-class intersection values; no formal label stands in for a K3 surface.
-/
def familyPicardLatticePrimitiveStatement (F : K3Family)
    (H : FamilyIntersectionData F) (M : FamilyPicardMarking F H)
    (b : ComplexBasePoint F) : Prop :=
  IsPrimitiveIn (LinearMap.range (M.embedding b)) standardK3Lattice

/-- The generic lattice is primitive because an actual generic fibre realizes it.
[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4 immediately preceding and including Definition 5.24; Huybrechts Picard-lattice and moduli chapters.
[relation] marked_algebraic_family_interpretation
[status] statement
[scope] Actual scheme fibres and actual divisor-class intersection values; no formal label stands in for a K3 surface.
-/
def genericPicardPrimitiveStatement (F : K3Family) (H : FamilyIntersectionData F)
    (M : FamilyPicardMarking F H) (K : Submodule ℤ (Fin 22 → ℚ))
    (_h : HasGenericPicardLattice F H M K) : Prop :=
  IsPrimitiveIn K standardK3Lattice

/-- Mirror lattice ranks add to twenty for actual dual K3 families.
[source] Przyjalkowski2018v2; Huybrechts2016; ToricLocal20261125; Mathlib401d
[locator] Section 5.4 immediately preceding and including Definition 5.24; Huybrechts Picard-lattice and moduli chapters.
[relation] marked_algebraic_family_interpretation
[status] statement
[scope] Nondegeneracy comes from the actually realized algebraic K3 Picard intersection lattice; its required theorem has a named target in K3PicardStatements.
-/
def dualFamilyRankStatement (F G : K3Family)
    (K L : Submodule ℤ (Fin 22 → ℚ))
    (_h : AreDolgachevNikulinDualFamilies F G K L) : Prop :=
  Module.finrank ℤ K + Module.finrank ℤ L = 20

end Toric.PrzyjalkowskiK3FamilyStatements
