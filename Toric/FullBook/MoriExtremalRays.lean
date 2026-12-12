module

public import Toric.FullBook.ToricConeTheorems
public import Mathlib.Geometry.Convex.Cone.Face.Basic

/-! # Actual Mori extremal rays and extremal walls -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements

namespace Toric.FullBook.MoriExtremalRays

section General

variable (X : CompleteCurves.Ambient) (K : NumericalEquivalence.Context X)

/-- [source] CLS2011 [locator] R_nonnegative [C] after Theorem 6.3.22.
[relation] the actual nonnegative real singleton span INSIDE the ORIGINAL numerical curve tensor space.
[status] construction [scope] its vertex is zero and its generator is an actual numerical vector; no arbitrary abstract ray is supplied. -/
def ray (v : NumericalSpaces.CurveSpace X K) : PointedCone ℝ (NumericalSpaces.CurveSpace X K) :=
  PointedCone.hull ℝ {v}

/-- [source] CLS2011; Mathlib401d [locator] R_nonnegative [C] after 6.3.22; PointedCone.mem_hull_singleton.
[relation] membership in the ACTUAL ray means exactly a nonnegative real multiple of the ORIGINAL generator.
[status] proved [scope] includes zero and fixes the precise scalar and original numerical space. -/
theorem mem_ray (v w : NumericalSpaces.CurveSpace X K) :
    w ∈ ray X K v ↔ ∃ a : ℝ, 0 ≤ a ∧ a • v = w :=
  PointedCone.mem_hull_singleton

/-- [source] CLS2011 [locator] the original generator of R_nonnegative [C] after 6.3.22.
[relation] the ORIGINAL numerical class belongs to its actual nonnegative singleton span.
[status] proved [scope] no nonzero or extremality claim is inferred merely from this inclusion. -/
theorem mem_ray_self (v : NumericalSpaces.CurveSpace X K) : v ∈ ray X K v := by
  exact (mem_ray X K v v).2 ⟨1, zero_le_one, one_smul ℝ v⟩

/-- [source] CLS2011 [locator] extremal rays after Theorem 6.3.22.
[relation] a NONZERO original numerical class generates a genuine FACE of the ACTUAL Mori cone.
[status] definition [scope] uses native positive-sum facehood, not merely containment in the Mori cone. A nonzero singleton real cone is one-dimensional. -/
def IsExtremalClass (v : NumericalSpaces.CurveSpace X K) : Prop :=
  v ≠ 0 ∧ (ray X K v).IsFaceOf (NefMoriCones.moriCone X K)

/-- [source] CLS2011 [locator] extremal curve classes after Theorem 6.3.22.
[relation] an actual extremal generator is contained in the ORIGINAL Mori cone.
[status] proved [scope] follows from native face inclusion, not an assumed separate numerical membership certificate. -/
theorem extremal_mem (v : NumericalSpaces.CurveSpace X K) (hv : IsExtremalClass X K v) :
    v ∈ NefMoriCones.moriCone X K := hv.2.le (mem_ray_self X K v)

/-- [source] CLS2011 [locator] the rays of the Mori cone after Theorem 6.3.22.
[relation] a genuine ONE-DIMENSIONAL face of the ACTUAL original Mori cone.
[status] structure definition [scope] the cone is an actual subcone of the original numerical tensor space; dimension refers to its real linear span, not to an arbitrary ray label. -/
structure Ray where
  cone : PointedCone ℝ (NumericalSpaces.CurveSpace X K)
  face : cone.IsFaceOf (NefMoriCones.moriCone X K)
  dimension : Module.finrank ℝ (Submodule.span ℝ (cone : Set (NumericalSpaces.CurveSpace X K))) = 1

/-- [source] CLS2011 [locator] Lemma 6.3.19(b).
[relation] the ACTUAL original Mori cone spans the full ACTUAL numerical curve tensor space.
[status] statement; unproved [scope] general normal varieties are retained, with no toric, properness or projectivity restriction. -/
def fullSpanStatement : Prop :=
  Submodule.span ℝ (NefMoriCones.moriCone X K : Set (NumericalSpaces.CurveSpace X K)) = ⊤

/-- [source] CLS2011 [locator] Lemma 6.3.19(c).
[relation] the ACTUAL original generated nef cone contains no nonzero vector with its negative in the actual numerical divisor space.
[status] statement; unproved [scope] general normal varieties are retained. No general nef closedness or polar equality is assumed in this definition. -/
def nefStrongConvexityStatement : Prop :=
  ∀ v : NumericalSpaces.DivisorSpace X K,
    v ∈ NefMoriCones.nefCone X K → -v ∈ NefMoriCones.nefCone X K → v = 0

end General

section Toric

variable {n : ℕ} (fan : FiniteRationalFan n) (h : HasColimit (chartDiagram ℂ fan))
variable (G : ToricAmbientVarieties.Geometry fan h)
variable (K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G))

/-- [source] CLS2011 [locator] extremal walls after Theorem 6.3.22.
[relation] the class of the ORIGINAL canonical reduced wall orbit curve is nonzero and its ACTUAL nonnegative ray is a FACE of the original Mori cone.
[status] definition [scope] neither an arbitrary wall coefficient relation nor a supplied abstract extremal class defines extremality here. -/
def IsExtremalWall (W : ToricWalls.Wall fan) (P : ToricWallCurves.Properties fan h W) : Prop :=
  IsExtremalClass (ToricAmbientVarieties.ambient fan h G) K
    (NumericalSpaces.curveClass (ToricAmbientVarieties.ambient fan h G) K
      (ToricWallCurves.curve fan h W G P))

/-- [source] CLS2011 [locator] the proof of Theorem 6.3.22 and the following extremal-wall definition.
[relation] EVERY original irreducible complete curve on the actual projective toric variety has a nonzero ORIGINAL numerical class.
[status] statement; unproved [scope] includes non-invariant curves and retains actual projectivity of the original structure map. -/
def curveClassNonzeroStatement : Prop :=
  ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ fan h) →
    ∀ C : CompleteCurves.Curve (ToricAmbientVarieties.ambient fan h G),
      NumericalSpaces.curveClass (ToricAmbientVarieties.ambient fan h G) K C ≠ 0

/-- [source] CLS2011 [locator] every extremal ray is R_nonnegative[V(tau)] after Theorem 6.3.22.
[relation] EVERY actual one-dimensional Mori face is the actual nonnegative span of an ORIGINAL canonical wall-curve class, with that actual wall extremal.
[status] statement; unproved [scope] wall and curve geometry are conclusions. Equality is equality of actual cones in the original numerical space, not an abstract correspondence of labels. -/
def rayGenerationStatement : Prop :=
  ProjectiveGeometry.IsProjectiveOverAffine ℂ (gluedStructureMap ℂ fan h) →
    ∀ ρ : Ray (ToricAmbientVarieties.ambient fan h G) K,
      ∃ W : ToricWalls.Wall fan, ∃ P : ToricWallCurves.Properties fan h W,
        ρ.cone = ray (ToricAmbientVarieties.ambient fan h G) K
          (NumericalSpaces.curveClass (ToricAmbientVarieties.ambient fan h G) K
            (ToricWallCurves.curve fan h W G P)) ∧ IsExtremalWall fan h G K W P

/-- [source] CLS2011 [locator] extremal walls after Theorem 6.3.22.
[relation] changing ONLY proof data for the SAME original canonical wall curve does not change actual Mori extremality.
[status] proved [scope] properties are proof data of the fixed orbit closure, not a choice of an unrelated complete curve. -/
theorem wall_proof_independence (W : ToricWalls.Wall fan)
    (P Q : ToricWallCurves.Properties fan h W) :
    IsExtremalWall fan h G K W P ↔ IsExtremalWall fan h G K W Q := Iff.rfl

/-- [source] CLS2011 [locator] nonzero curve classes and extremal rays/walls after Theorem 6.3.22.
[relation] both projective nonzero-class and actual extremal-ray generation assertions hold for the ORIGINAL fan scheme and actual geometric numerical context.
[status] statement; unproved [scope] actual projectivity remains the premise of its own clauses. -/
def fullStatement : Prop := curveClassNonzeroStatement fan h G K ∧ rayGenerationStatement fan h G K

/-- [source] CLS2011 [locator] original-fan form of the statements after Theorem 6.3.22.
[relation] the ORIGINAL fan supplies its actual geometry and actual geometric intersection context satisfying the original nonzero-class and extremal-ray assertions.
[status] statement; unproved [scope] no arbitrary Mori cone, ray set, pairing or curve model is supplied as an input. -/
def originalInputStatement : Prop := ∃ h : HasColimit (chartDiagram ℂ fan),
  ∃ G : ToricAmbientVarieties.Geometry fan h,
    ∃ K : NumericalEquivalence.Context (ToricAmbientVarieties.ambient fan h G),
      fullStatement fan h G K

end Toric

end Toric.FullBook.MoriExtremalRays
