module

public import Toric.FullBook.PolytopeAmpleCorrespondence
public import Toric.FullBook.ToricCartierPullback

/-! # ACTUAL original-torus/Cartier-divisor equality of the pairs in6.2.1

The presentation quotient is compared with the native IDENTITY-lattice
scheme morphism. It must be an isomorphism over C fixing the SAME original
torus and its translations, with ACTUAL Cartier pullback equal to the source
divisor. An invertible-sheaf class alone does not identify source pairs.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.PolytopeSupportStatements
open Toric.ToricCartierStatements Toric.CartierDivisorStatements Toric.CartierSheafStatements

namespace Toric.FullBook.AmplePairGeometry

open AmpleToricPairs PolytopeAmpleCorrespondence

variable {n : ℕ} (p q : Presentation n)

/-- [source] CLS2011 [locator] the SAME original pair (X_Sigma,D) recovered in the proof of Theorem6.2.1.
[relation] native original IDENTITY-lattice chart morphism is an actual C-isomorphism fixing the SAME original Laurent torus and ALL original translations; native actual Cartier pullback of the target divisor EQUALS the source divisor, with exact local transpose/support and actual sheaf pullback.
[status] definition [scope] does NOT assume cone-set equality, coefficient equality, source pair-class equality, Picard-class equality or either inverse-map identity. All comparison/map/local/overlap witnesses are existential outputs. -/
def GeometricallySame : Prop :=
  letI := p.geometry.integralNormal.1
  letI := q.geometry.integralNormal.1
  letI := p.geometry.torusOpen
  letI := q.geometry.torusOpen
  ∃ (C : FanMorphisms.Choice p.fan q.fan (AddMonoidHom.id (Lattice n)))
    (hc : FanMorphisms.ChartsCompatible p.fan q.fan (AddMonoidHom.id (Lattice n)) C q.colimit),
    let g := FanMorphisms.morphism p.fan q.fan (AddMonoidHom.id (Lattice n)) C q.colimit hc p.colimit
    IsIso g ∧
    g ≫ gluedStructureMap ℂ q.fan q.colimit = gluedStructureMap ℂ p.fan p.colimit ∧
    ToricBoundaryStatements.fanTorusInclusion ℂ p.fan p.colimit ≫ g =
      ToricBoundaryStatements.fanTorusInclusion ℂ q.fan q.colimit ∧
    (∀ t : Torus ℂ n,
      FanTorusAction.translation p.fan p.colimit t ≫ g =
        g ≫ FanTorusAction.translation q.fan q.colimit t) ∧
    let pc := ToricCartierPullback.coefficients p.fan q.fan (AddMonoidHom.id (Lattice n)) C
      q.rays q.coefficients q.localData p.rays
    ∃ dp : LocalCartierData p.fan p.rays pc,
      (∀ σ, dp.linearPart σ = ToricCartierPullback.pulledPart p.fan q.fan
        (AddMonoidHom.id (Lattice n)) C q.rays q.coefficients q.localData σ) ∧
      ∃ hu : localEquationsUnitOnOverlapStatement ℂ p.fan p.colimit p.rays pc dp p.geometry.charts,
        toricCartierDivisor ℂ p.fan p.colimit p.rays pc dp p.geometry.charts p.geometry.cover hu = divisor p ∧
        ToricCartierPullback.SupportComposition p.fan q.fan (AddMonoidHom.id (Lattice n)) C
          q.rays q.coefficients q.localData p.rays dp ∧
        Nonempty (cartierSheaf (gluedFanScheme ℂ p.fan p.colimit) (divisor p) ≅
          (Scheme.Modules.pullback g).obj
            (cartierSheaf (gluedFanScheme ℂ q.fan q.colimit) (divisor q)))

/-- [source] CLS2011 [locator] meaning of SAME ORIGINAL toric pair in6.2.1 and its proof by original fan and divisor recovery.
[relation] the quotient identifies EXACTLY actual original-torus-preserving scheme/Cartier-divisor comparisons, not merely isomorphic line sheaves or divisor classes.
[status] statement; unproved [scope] both directions are required; the original torus identity interpretation follows the written fixed-fan inverse argument and is not claimed an explicitly printed extra formal condition. -/
def presentationGeometryStatement (n : ℕ) : Prop := ∀ p q : Presentation n,
  (pairClass p = pairClass q ↔ GeometricallySame p q)

/-- [source] CLS2011 [locator] canonical pair (X_P,D_P) independent of technical presentation in6.2.1.
[relation] EVERY two actual native canonical presentations of the SAME original polytope compare by an actual original-torus IDENTITY scheme isomorphism preserving the ACTUAL Cartier divisor.
[status] statement; unproved [scope] target equality is actual Cartier pullback equality, not equality of a Picard class. -/
def canonicalGeometryStatement (n : ℕ) : Prop :=
  ∀ (P : FullPolytopes n) (p q : Presentation n), IsCanonical p P → IsCanonical q P →
    GeometricallySame p q

/-- [source] CLS2011 [locator] (X_(P_D),D_(P_D))=(X_Sigma,D) in the inverse proof of Theorem6.2.1.
[relation] EVERY original ample pair is recovered geometrically from its ACTUAL original polytope using the SPECIFIED canonical forward construction, preserving original C/torus/translation and ACTUAL Cartier pullback.
[status] statement; unproved [scope] EVERY canonical-existence/fullness proof choice is quantified; neither an arbitrary scheme isomorphism nor a freely selected equivalence is supplied. -/
def geometricRoundTripStatement (n : ℕ) : Prop :=
  ∀ (hc : canonicalExistenceStatement n) (hf : fullPolytopeStatement n) (p : Presentation n),
    GeometricallySame p (canonicalPresentation n hc (backward n hf (pairClass p)))

/-- [source] CLS2011 [locator] Theorem6.2.1, BOTH original sets/maps/inverses and actual original toric/Cartier pair reconstruction.
[relation] ALL native canonical existence/fullness/BOTH-inverse/bijection witnesses plus ACTUAL geometric meaning of pair equality, canonical independence and source reconstruction for the SPECIFIED maps.
[status] statement; unproved [scope] ONLY original ambient rank n is input. The source set requires geometric original ampleness and completeness; no normal-fan/fullness/inverse conclusion is assumed in that set. Principal translations and lattice automorphisms are not quotiented out. -/
def originalInputStatement (n : ℕ) : Prop :=
  bijectionStatement n ∧ presentationGeometryStatement n ∧ canonicalGeometryStatement n ∧
    geometricRoundTripStatement n

end Toric.FullBook.AmplePairGeometry
