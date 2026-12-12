module

public import Toric.FullBook.ProjectiveCoordinateMap
public import Toric.FullBook.CoxOpenScheme
public import Toric.FullBook.PolytopeCoxMap

/-! # The two projective scheme morphisms in CLS Proposition 5.4.7 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Toric Toric.FanoMirrorStatements
open Toric.CLS.Chapter02 Toric.CLS.Chapter02.Polytopes
attribute [local instance] MvPolynomial.gradedAlgebra

namespace Toric.FullBook.PolytopeProjectiveScheme

variable {n : ℕ} {P : Set (RealSpace n)} (A : PolytopeDivisors.Data P)
variable {s : ℕ} (L : Fin s ≃ LatticePoints P)

/-- [source] CLS2011 [locator] projective space over C in Proposition 5.4.7.
[relation] the actual inclusion of complex constants into projective degree zero.
[status] construction [scope] works with the exact coordinate count s. -/
def constants (s : ℕ) : ℂ →+* ProjectiveCoordinateMap.grading s 0 where
  toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin s) c⟩
  map_zero' := by apply Subtype.ext; exact MvPolynomial.C_0
  map_one' := by apply Subtype.ext; exact MvPolynomial.C_1
  map_add' c d := by apply Subtype.ext; exact map_add MvPolynomial.C c d
  map_mul' c d := by apply Subtype.ext; exact map_mul MvPolynomial.C c d

/-- [source] CLS2011 [locator] complex structure of the projective target in Proposition 5.4.7.
[relation] the actual Proj structure morphism composed with the constants map.
[status] construction [scope] fixes the base for the eventual descended morphism. -/
def targetToBase (s : ℕ) : ProjectiveCoordinateMap.target s ⟶ Spec (CommRingCat.of ℂ) :=
  Proj.toSpecZero (ProjectiveCoordinateMap.grading s) ≫ Spec.map (CommRingCat.ofHom (constants s))

/-- [source] CLS2011 [locator] the coordinate polynomials of Psi, equation (5.4.6).
[relation] the actual polynomial substitution into the Cox ring, fixing every P-monomial.
[status] construction [scope] not an arbitrary projective morphism. -/
def polynomialMap : ProjectiveCoordinateMap.CoordinateRing s →ₐ[ℂ] CoxRing.Ring A.rays :=
  MvPolynomial.aeval fun i => (PolytopeHomogenization.monomial A (L i)).val

/-- [source] CLS2011 [locator] P-monomials as regular functions on the Cox open.
[relation] the specified polynomial substitution followed by the actual global restriction map.
[status] construction [scope] constants use the inherited complex structure map. -/
def sectionMap : ProjectiveCoordinateMap.CoordinateRing s →+* Γ(CoxOpenScheme.source A.rays, ⊤) :=
  (CoxOpenScheme.sectionsMap A.rays).comp (polynomialMap A L).toRingHom

/-- [source] CLS2011 [locator] nonvanishing assertion before Proposition 5.4.7.
[relation] the actual P-monomial basic opens cover the Cox open scheme.
[status] statement; unproved [scope] covers all scheme points, not just classical tuples. -/
def coverStatement : Prop := ProjectiveCoordinateMap.Covers (sectionMap A L)

/-- [source] CLS2011 [locator] Psi in Proposition 5.4.7.
[relation] the actual projective scheme morphism glued from the prescribed P-monomial coordinate maps.
[status] conditional construction [scope] only the exact coordinate-cover proof is a parameter. -/
def psi (h : coverStatement A L) : CoxOpenScheme.source A.rays ⟶ ProjectiveCoordinateMap.target s :=
  ProjectiveCoordinateMap.morphism (sectionMap A L) h

/-- [source] CLS2011 [locator] local coordinate formula for Psi in Proposition 5.4.7.
[relation] each restriction is the canonical morphism of actual homogeneous-localization charts.
[status] proved [scope] fixes Psi on an open cover. -/
theorem psi_local (h : coverStatement A L) (i : Fin s) :
    (ProjectiveCoordinateMap.coordinateOpen (sectionMap A L) i).ι ≫ psi A L h =
      ProjectiveCoordinateMap.localMap (sectionMap A L) i :=
  ProjectiveCoordinateMap.morphism_local (sectionMap A L) h i

/-- [source] CLS2011 [locator] the Cox projective morphism is over C.
[relation] Psi respects the fixed complex structure morphisms.
[status] statement; unproved [scope] equality of the actual scheme morphisms. -/
def psiOverStatement (h : coverStatement A L) : Prop :=
  psi A L h ≫ targetToBase s = CoxOpenScheme.toBase A.rays

/-- [source] CLS2011 [locator] Phi's character coordinates in equation (5.4.5).
[relation] the actual polynomial-to-Laurent substitution Y_i maps to chi^(m_i).
[status] construction [scope] the complete lattice-point enumeration determines every coordinate. -/
def torusPolynomialMap : ProjectiveCoordinateMap.CoordinateRing s →ₐ[ℂ]
    AddMonoidAlgebra ℂ (Lattice n) :=
  MvPolynomial.aeval fun i => chi (L i).val

/-- [source] CLS2011 [locator] Phi as a morphism on the algebraic torus.
[relation] the character substitution viewed as actual global torus sections.
[status] construction [scope] uses the canonical Gamma-Spec isomorphism. -/
def torusSectionMap : ProjectiveCoordinateMap.CoordinateRing s →+*
    Γ(ToricBoundaryStatements.torusScheme ℂ n, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ (Lattice n)))).inv.hom.comp
    (torusPolynomialMap L).toRingHom

/-- [source] CLS2011 [locator] every character coordinate of Phi is nonzero.
[relation] each character is a unit in the actual Laurent ring.
[status] proved [scope] an explicit inverse is the character of the negative lattice vector. -/
theorem character_isUnit (m : Lattice n) : IsUnit (chi (k := ℂ) m) := by
  refine ⟨⟨chi m, chi (-m), ?_, ?_⟩, rfl⟩ <;> simp [← chi_add]

/-- [source] CLS2011 [locator] the nonzero homogeneous coordinates in equation (5.4.5).
[relation] for a nonempty enumeration, the character-coordinate opens cover the entire torus scheme.
[status] proved [scope] uses an actual unit coordinate and includes generic torus points. -/
theorem torus_cover (hs : 0 < s) : ProjectiveCoordinateMap.Covers (torusSectionMap L) := by
  let i : Fin s := ⟨0, hs⟩
  have hu : IsUnit (torusSectionMap L (MvPolynomial.X i)) := by
    simpa [torusSectionMap, torusPolynomialMap] using
      (character_isUnit (L i).val).map
        (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ (Lattice n)))).inv.hom
  apply le_antisymm le_top
  calc
    ⊤ = ProjectiveCoordinateMap.coordinateOpen (torusSectionMap L) i :=
      (Scheme.basicOpen_of_isUnit _ hu).symm
    _ ≤ ⨆ j, ProjectiveCoordinateMap.coordinateOpen (torusSectionMap L) j := le_iSup _ i

/-- [source] CLS2011 [locator] Phi in equation (5.4.5), scheme form.
[relation] the actual torus-to-projective morphism with the specified character coordinates.
[status] proved construction [scope] its coordinate-cover proof has been supplied above. -/
def phi (hs : 0 < s) : ToricBoundaryStatements.torusScheme ℂ n ⟶ ProjectiveCoordinateMap.target s :=
  ProjectiveCoordinateMap.morphism (torusSectionMap L) (torus_cover L hs)

/-- [source] CLS2011 [locator] the non-dotted outside square of Proposition 5.4.7.
[relation] the actual Cox torus inclusion and dual ray map make the two constructed projective scheme morphisms agree.
[status] statement; unproved [scope] fixes all four morphisms, including the open-immersion lift. -/
def torusSquareStatement (hs : 0 < s) (hC : coverStatement A L)
    (hT : CoxOpenScheme.torusRangeStatement A.rays) : Prop :=
  CoxOpenScheme.torusToSource A.rays hT ≫ psi A L hC =
    CoxOpenScheme.torusProjection A.rays ≫ phi L hs

/-- [source] CLS2011 [locator] X_(P intersect M) in the image conclusion of Proposition 5.4.7.
[relation] the actual projective closed set defined by the independent homogeneous vanishing ideal of the classical toric closure.
[status] construction [scope] the ideal is not defined as the image or kernel of Psi. -/
def toricClosedSet : Set (ProjectiveCoordinateMap.target s) :=
  {x | projectiveVanishingIdeal (ProjectiveToric.projectiveMonomialClosure (PolytopeCoxMap.configuration L)) ≤
    x.asHomogeneousIdeal.toIdeal}

/-- [source] CLS2011 [locator] closure of Phi's image in Proposition 5.4.7.
[relation] the closure of the actual torus scheme morphism equals the independently defined toric projective closed set.
[status] statement; unproved [scope] this records the classical homogeneous-ideal versus scheme-point bridge. -/
def torusClosureStatement (hs : 0 < s) : Prop := closure (Set.range (phi L hs)) = toricClosedSet L

end Toric.FullBook.PolytopeProjectiveScheme
