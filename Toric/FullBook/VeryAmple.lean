module

public import Toric.FullBook.LinearSystemMaps
public import Toric.FullBook.ToricPositivity
public import Toric.CartierTensorStatements

/-!
# Complete linear systems, very ample divisors and the toric ample criterion

Very ampleness uses the complete global-section space, an actual closed
immersion, and agreement with every prescribed local projective map.
It is not defined by strict convexity or by an unrelated projective embedding.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric Toric.FanoMirrorStatements Toric.PolytopeSupportStatements
open Toric.FanSchemeStatements Toric.ToricBoundaryStatements Toric.ToricCartierStatements

namespace Toric.FullBook.VeryAmple

variable (X : Scheme) (b : X ⟶ Spec (CommRingCat.of ℂ))

/-- [source] CLS2011 [locator] complete linear system in Definition 6.1.9(a).
[relation] a basis of the actual full global-section vector space gives its section family.
[status] construction [scope] no smaller subspace is substituted for the complete linear system. -/
def completeBasisSections (F : X.Modules) {m : ℕ}
    (e : Module.Basis (Fin (m + 1)) ℂ (LineBundleSections.GlobalSections X b F)) :
    Fin (m + 1) → Γ(F, ⊤) :=
  fun i => LineBundleSections.globalSectionEquiv X b F (e i)

/-- [source] CLS2011 [locator] Definition 6.1.9(a).
[relation] the complete linear system is basepoint free and its prescribed projective morphism is a closed immersion.
[status] definition [scope] includes a finite nonempty basis of all global sections and all local-coordinate identities. On the source's nonempty complete varieties this is the complete-linear-system definition. -/
def IsVeryAmple (F : X.Modules) : Prop :=
  SheafFoundations.Invertible X F ∧
  ∃ (m : ℕ) (e : Module.Basis (Fin (m + 1)) ℂ (LineBundleSections.GlobalSections X b F))
    (L : LinearSystemMaps.LocalData X F (completeBasisSections X b F e))
    (f : X ⟶ ProjectiveLineBundleData.Base m),
      LinearSystemMaps.HasNoBasepoint X F (completeBasisSections X b F e) ∧
      IsClosedImmersion f ∧
      f ≫ ProjectiveGeometry.projectiveProjection ℂ m = b ∧
      ∀ i : Fin (m + 1),
        (L.opens i).ι ≫ f = LinearSystemMaps.localMap X b F (completeBasisSections X b F e) L i

/-- [source] CLS2011 [locator] Definition 6.1.9(b), sheaf formulation.
[relation] a positive tensor power is very ample by its complete linear system.
[status] definition [scope] the tensor power is the actual sheaf tensor construction; the source's proper nonempty setting is retained by uses of this definition. -/
def IsAmple (F : X.Modules) : Prop :=
  ∃ k : ℕ, 0 < k ∧ IsVeryAmple X b (CartierTensorStatements.tensorPower X F k)

variable [IsIntegral X]

/-- [source] CLS2011 [locator] Definition 6.1.9(a), Cartier divisor formulation.
[relation] very ampleness of the actual Cartier divisor sheaf.
[status] definition [scope] uses the concrete Cartier sheaf from the downloaded project. -/
def IsVeryAmpleDivisor (D : CartierDivisorStatements.CartierDivisor X) : Prop :=
  IsVeryAmple X b (CartierSheafStatements.cartierSheaf X D)

/-- [source] CLS2011 [locator] Definition 6.1.9(b), Cartier divisor formulation.
[relation] a positive integral multiple of the given Cartier divisor is very ample.
[status] definition [scope] integer scaling is in the actual Cartier divisor group. -/
def IsAmpleDivisor (D : CartierDivisorStatements.CartierDivisor X) : Prop :=
  ∃ k : ℕ, 0 < k ∧ IsVeryAmpleDivisor X b (k • D)

/-- [source] CLS2011 [locator] Definition 6.1.9 and equation (6.0.3).
[relation] divisor and tensor-power formulations of ampleness agree for the same Cartier sheaf.
[status] statement; unproved [scope] requires the actual tensor/Cartier comparison, not an identification by notation. -/
def ampleComparisonStatement (D : CartierDivisorStatements.CartierDivisor X) : Prop :=
  IsAmpleDivisor X b D ↔ IsAmple X b (CartierSheafStatements.cartierSheaf X D)

section Toric

variable {n : ℕ} {fan : FiniteRationalFan n} {R : RayEnumeration fan}
variable {a : DivisorCoefficients R} (data : LocalCartierData fan R a)
variable (h : HasColimit (chartDiagram ℂ fan))
variable [IsIntegral (gluedFanScheme ℂ fan h)]
variable [IsOpenImmersion (fanTorusInclusion ℂ fan h)]
variable (ho : chartOpenImmersionStatement ℂ fan h) (hc : chartCoverStatement ℂ fan h)
variable (hu : localEquationsUnitOnOverlapStatement ℂ fan h R a data ho)

/-- [source] CLS2011 [locator] Theorem 6.1.14, equivalence and quantitative conclusion.
[relation] ampleness of the actual invariant Cartier divisor is equivalent to strict convexity, and every multiple k at least n-1 is very ample when n is at least two.
[status] statement; unproved [scope] completeness is explicit. The complex structure map is the actual glued chart structure map. Geometric ampleness is defined independently of the support function. -/
def toricAmpleCriterionStatement : Prop :=
  IsComplete fan →
    let X := gluedFanScheme ℂ fan h
    let b := gluedStructureMap ℂ fan h
    let D := toricCartierDivisor ℂ fan h R a data ho hc hu
    (IsAmpleDivisor X b D ↔ ToricPositivity.StrictlyConvexSupport data) ∧
    (2 ≤ n → IsAmpleDivisor X b D → ∀ k : ℕ, n - 1 ≤ k → IsVeryAmpleDivisor X b (k • D))

/-- [source] CLS2011 [locator] Theorem 6.1.15.
[relation] on a smooth complete toric scheme a Cartier divisor is ample exactly when it is very ample.
[status] statement; unproved [scope] allows any actual Cartier divisor, not only the invariant representative; smoothness is for the canonical morphism to Spec C. -/
def smoothAmpleIffVeryAmpleStatement
    (D : CartierDivisorStatements.CartierDivisor (gluedFanScheme ℂ fan h)) : Prop :=
  IsComplete fan → Smooth (gluedStructureMap ℂ fan h) →
    (IsAmpleDivisor (gluedFanScheme ℂ fan h) (gluedStructureMap ℂ fan h) D ↔
      IsVeryAmpleDivisor (gluedFanScheme ℂ fan h) (gluedStructureMap ℂ fan h) D)

end Toric

section Polytope

variable {n : ℕ} {P : Set (RealSpace n)} (A : PolytopeDivisors.Data P)
variable (data : LocalCartierData A.fan A.rays A.coefficients)
variable (h : HasColimit (chartDiagram ℂ A.fan))
variable [IsIntegral (gluedFanScheme ℂ A.fan h)]
variable [IsOpenImmersion (fanTorusInclusion ℂ A.fan h)]
variable (ho : chartOpenImmersionStatement ℂ A.fan h)
variable (hc : chartCoverStatement ℂ A.fan h)
variable (hu : localEquationsUnitOnOverlapStatement ℂ A.fan h A.rays A.coefficients data ho)

/-- [source] CLS2011 [locator] Proposition 6.1.10(a)--(c).
[relation] the primitive-facet Cartier divisor is ample and basepoint free; its multiples satisfy the dimension bound; its very ampleness is equivalent to the lattice-polytope condition.
[status] statement; unproved [scope] all three clauses use the same actual divisor, normal fan, facet coefficients and independently defined geometric ampleness. -/
def polytopeAmplenessStatement : Prop :=
  let X := gluedFanScheme ℂ A.fan h
  let b := gluedStructureMap ℂ A.fan h
  let D := toricCartierDivisor ℂ A.fan h A.rays A.coefficients data ho hc hu
  (IsAmpleDivisor X b D ∧ ToricPositivity.BasepointFree data h ho hc hu) ∧
  (2 ≤ n → ∀ k : ℕ, n - 1 ≤ k → IsVeryAmpleDivisor X b (k • D)) ∧
  (IsVeryAmpleDivisor X b D ↔ CLS.Chapter02.Polytopes.VeryAmple P)

end Polytope
end Toric.FullBook.VeryAmple
