module

public import Toric.FullBook.PolytopeHomogenization
public import Toric.FullBook.CoxCharacterAction
public import Toric.CLS.Chapter02.ProjectiveToric

/-! # The specified character and Cox projective maps in CLS 5.4.7

This module constructs the two point maps into actual projectivization and
states their coordinate regularity and image comparison. The descent to an
actual global toric-scheme morphism through the good quotient is separate;
the projective point map alone is not called that geometric descent.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric Toric.FanoMirrorStatements Toric.PolytopeSupportStatements
open Toric.CLS.Chapter02 Toric.CLS.Chapter02.Polytopes
open scoped BigOperators

namespace Toric.FullBook.PolytopeCoxMap

variable {n : ℕ} {P : Set (RealSpace n)} (A : PolytopeDivisors.Data P)

/-- [source] CLS2011 [locator] the list P intersect M={m_1,...,m_s} before (5.4.5).
[relation] the actual lattice points of the full-dimensional lattice polytope have a finite nonempty enumeration.
[status] statement; unproved [scope] enumeration is an equivalence with the actual point subtype. -/
def enumerationStatement : Prop :=
  ∃ s : ℕ, 0 < s ∧ Nonempty (Fin s ≃ LatticePoints P)

variable {s : ℕ} (L : Fin s ≃ LatticePoints P)

/-- [source] CLS2011 [locator] the character configuration in (5.4.5).
[relation] the finite configuration is the actual enumeration of all lattice points of P.
[status] construction [scope] its coordinates lie in the fixed character lattice. -/
def configuration (i : Fin s) : Lattice n := (L i).val

/-- [source] CLS2011 [locator] Phi in equation (5.4.5).
[relation] the actual projectivization point of the vector of characters of the lattice-point configuration.
[status] construction [scope] reuses the Chapter02 map and its nonzero-character proof. -/
def phi (hs : 0 < s) : Torus ℂ n → ProjectivePoint s :=
  ProjectiveToric.projectiveMonomialPoint (configuration L) hs

/-- [source] CLS2011 [locator] the homogeneous coordinates of Psi in (5.4.6).
[relation] evaluate every specified P-monomial on the actual affine Cox-coordinate tuple.
[status] construction [scope] no projective representative is chosen here. -/
def coordinates (p : Fin A.rays.count → ℂ) (i : Fin s) : ℂ :=
  MvPolynomial.eval p (PolytopeHomogenization.monomial A (L i)).val

/-- [source] CLS2011 [locator] well-definedness of Psi after equation (5.4.6).
[relation] the full vector of P-monomial values is nonzero at every point of the actual Cox open set.
[status] statement; unproved [scope] exactly the nonvanishing required by projectivization. -/
def nonzeroCoordinatesStatement : Prop :=
  ∀ p : CoxRing.coxOpen A.rays, coordinates A L p.val ≠ 0

/-- [source] CLS2011 [locator] Psi in equation (5.4.6).
[relation] the actual projective point map of the specified homogeneous coordinate vector.
[status] construction [scope] its explicit nonvanishing target is a parameter, not silently assumed proved. -/
def psi (h : nonzeroCoordinatesStatement A L) : CoxRing.coxOpen A.rays → ProjectivePoint s :=
  fun p => projectiveMk (coordinates A L p.val) (h p)

/-- [source] CLS2011 [locator] morphism Psi used in Proposition 5.4.7.
[relation] the constructed Cox point map is regular in the explicit affine-to-projective local-ratio sense.
[status] statement; unproved [scope] uses the actual Chapter02 regular-map predicate and target projectivization. -/
def regularStatement (h : nonzeroCoordinatesStatement A L) : Prop :=
  RegularAffineToProjectiveMap (CoxRing.coxOpen A.rays) Set.univ
    (fun p => ⟨psi A L h p, Set.mem_univ _⟩)

/-- [source] CLS2011 [locator] (C*)^r to T_N in the diagram of Proposition 5.4.7.
[relation] the actual torus map dual to the integer ray-coefficient homomorphism.
[status] construction [scope] the jth coordinate is the product of p_rho raised to the jth ray coordinate. -/
def torusMap (p : Torus ℂ A.rays.count) : Torus ℂ n :=
  fun j => ∏ i : Fin A.rays.count, p i ^ (A.rays.vector i j)

/-- [source] CLS2011 [locator] the top inclusion in the diagram of Proposition 5.4.7.
[relation] every point of the coordinate torus lies in the actual Cox open set.
[status] statement; unproved [scope] coordinates are the canonical complex values of the units. -/
def torusCoxOpenStatement : Prop :=
  ∀ p : Torus ℂ A.rays.count, (fun i => (p i : ℂ)) ∈ CoxRing.coxOpen A.rays

/-- [source] CLS2011 [locator] common factor in the proof of Proposition 5.4.7.
[relation] the actual nonzero scalar product of torus coordinates raised to the divisor coefficients.
[status] construction [scope] negative divisor coefficients are permitted because the coordinates are units. -/
def commonFactor (p : Torus ℂ A.rays.count) : ℂˣ :=
  ∏ i : Fin A.rays.count, p i ^ A.coefficients i

/-- [source] CLS2011 [locator] equation (5.4.7) and its following displayed identity.
[relation] the Cox coordinate vector on the torus is the character vector multiplied by the same nonzero scalar in every coordinate.
[status] statement; unproved [scope] fixes the actual torus map, coefficient scalar and coordinate enumeration. -/
def torusScalarFormulaStatement : Prop :=
  ∀ (p : Torus ℂ A.rays.count) (i : Fin s),
    coordinates A L (fun j => (p j : ℂ)) i =
      (commonFactor A p : ℂ) * (character (configuration L i) (torusMap A p) : ℂ)

/-- [source] CLS2011 [locator] the outside square in the diagram of Proposition 5.4.7.
[relation] the two specified projective maps agree after the actual coordinate-torus map.
[status] statement; unproved [scope] the canonical torus inclusion uses precisely the separately stated Cox-open membership proof. -/
def torusDiagramStatement (hs : 0 < s) (h : nonzeroCoordinatesStatement A L)
    (hT : torusCoxOpenStatement A) : Prop :=
  ∀ p : Torus ℂ A.rays.count,
    psi A L h ⟨(fun i => (p i : ℂ)), hT p⟩ = phi L hs (torusMap A p)

/-- [source] CLS2011 [locator] G-scaling computation in the proof of Proposition 5.4.7.
[relation] each actual P-monomial coordinate transforms by the same specified coefficient-class character.
[status] statement; unproved [scope] uses the existing diagonal action with the source's positive point-action convention. -/
def semiInvariantCoordinatesStatement : Prop :=
  ∀ (g : CoxRing.QuotientGroup A.rays) (p : Fin A.rays.count → ℂ) (i : Fin s),
    coordinates A L (CoxRing.diagonalAction A.rays g p) i =
      (CoxCharacterAction.character A.rays g
        (ToricClassStatements.coefficientClassMap A.rays A.coefficients) : ℂ) * coordinates A L p i

/-- [source] CLS2011 [locator] Psi is constant on G-orbits, proof of Proposition 5.4.7.
[relation] the specified diagonal action preserves the Cox open and leaves the actual projective point unchanged.
[status] statement; unproved [scope] no descent to an unspecified quotient set is substituted for this invariance. -/
def orbitInvariantStatement (h : nonzeroCoordinatesStatement A L) : Prop :=
  CoxRing.coxOpenInvariantStatement A.rays ∧
    ∀ (g : CoxRing.QuotientGroup A.rays) (p : CoxRing.coxOpen A.rays)
      (hp : CoxRing.diagonalAction A.rays g p.val ∈ CoxRing.coxOpen A.rays),
      psi A L h ⟨CoxRing.diagonalAction A.rays g p.val, hp⟩ = psi A L h p

/-- [source] CLS2011 [locator] the image assertion of Proposition 5.4.7, expressed on the Cox parameter space.
[relation] the actual Cox projective map has image exactly the actual projective monomial closure of P intersect M.
[status] statement; unproved [scope] the separate geometric quotient descent is still required to obtain the source's morphism on X_P. -/
def imageStatement (h : nonzeroCoordinatesStatement A L) : Prop :=
  Set.range (psi A L h) = ProjectiveToric.projectiveMonomialClosure (configuration L)

end Toric.FullBook.PolytopeCoxMap
