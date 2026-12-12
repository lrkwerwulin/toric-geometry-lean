module

public import Toric.FullBook.FanInverseImages
public import Toric.FullBook.ToricPositivity

/-! # Strict convexity over each target cone in CLS 7.2.11--7.2.12 -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Toric.FullBook.RelativeSupportFunctions

open FanoMirrorStatements ConeMorphismStatements FanSchemeStatements PolytopeSupportStatements

variable {n m : ℕ} (source : FiniteRationalFan n) (target : FiniteRationalFan m)
variable (f : Lattice n →+ Lattice m)

/-- [source] CLS2011 [locator] the domain of strict convexity in Theorem 7.2.11(a).
[relation] the part of the original fan support mapping into the specified target cone.
[status] construction [scope] its equality with the full cone preimage is proved under the proper-support equality below. -/
def domain (τ : ConeIndex target) : Set (RealSpace n) :=
  fanSupport source ∩ (realExtension f) ⁻¹' (τ.val : Set (RealSpace m))

/-- [source] CLS2011 [locator] support equality (7.2.4) in the proper case.
[relation] the local domain is exactly the full inverse image of the target cone.
[status] proved [scope] the explicit global support equality is the only geometric premise. -/
theorem domain_eq_preimage
    (h : fanSupport source = (realExtension f) ⁻¹' fanSupport target) (τ : ConeIndex target) :
    domain source target f τ = (realExtension f) ⁻¹' (τ.val : Set (RealSpace m)) := by
  ext u
  constructor
  · exact fun hu => hu.2
  · intro hu
    refine ⟨?_, hu⟩
    rw [h]
    exact ⟨τ.val, τ.property, hu⟩

variable {R : RayEnumeration source} {a : DivisorCoefficients R}
variable (d : LocalCartierData source R a)

/-- [source] CLS2011 [locator] restriction of phi_D to the local domain in Theorem 7.2.11.
[relation] the original chosen support function restricted to the actual source-domain subtype.
[status] construction [scope] no unrelated locally defined function is substituted. -/
def restriction (τ : ConeIndex target) : domain source target f τ → ℝ :=
  fun u => chosenSupportFunction d ⟨u.val, u.property.1⟩

/-- [source] CLS2011 [locator] strict convexity over one target cone in Theorem 7.2.11(a).
[relation] source-sign convexity and precisely the maximal inverse-image cones as equality regions of the original Cartier linear parts.
[status] definition [scope] all cones belong to the actual filtered subfan, and comparisons are only on the local support domain. -/
def IsStrictOver (τ : ConeIndex target) : Prop :=
  ToricPositivity.SourceConvex (domain source target f τ) (restriction source target f d τ) ∧
  ∀ σ : ConeIndex (FanInverseImages.subfan source target f τ),
    IsMaximalCone (FanInverseImages.subfan source target f τ) σ.val →
    ∀ u : domain source target f τ,
      (restriction source target f d τ u = realPairing
        (realize (d.linearPart (FanInverseImages.sourceIndex source target f τ σ))) u.val ↔
        u.val ∈ σ.val)

/-- [source] CLS2011 [locator] Theorems 7.2.11(a) and 7.2.12(b).
[relation] the same divisor support function is strictly convex over every target cone.
[status] definition [scope] no completeness or full-dimensional support assumption is inserted. -/
def IsRelativelyStrict : Prop := ∀ τ : ConeIndex target, IsStrictOver source target f d τ

end Toric.FullBook.RelativeSupportFunctions
