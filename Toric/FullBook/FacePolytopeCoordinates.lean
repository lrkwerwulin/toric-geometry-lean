module

public import Toric.FullBook.ConeSpanQuotient
public import Toric.FullBook.PolytopeCartierModels

/-! # A nonempty original face in its ACTUAL quotient character lattice

The source translates by an ORIGINAL lattice vertex v of Q. The face
polytope below is the literal inverse image of Q-v under the transpose
of the ORIGINAL quotient lattice map, not a freely chosen full polytope.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Toric.FanoMirrorStatements Toric.FanSchemeStatements
open Toric.ConeFaceStatements

namespace Toric.FullBook.FacePolytopeCoordinates

open CLS.Chapter02.Polytopes

variable {n d : ℕ} (Q : Set (RealSpace n)) (C : Cone n)
variable (E : ConeSpanQuotient.Coordinates C d) (v : Lattice n)

/-- [source] CLS2011 [locator] ORIGINAL vertex translation beforeProposition3.2.9, used inExercise6.2.10.
[relation] actual dual ORIGINAL quotient embedding followed by translation by the SAME original lattice vertex.
[status] construction [scope] EVERY ambient coordinate is prescribed, no arbitrary affine identification. -/
def affineEmbedding (y : RealSpace d) : RealSpace n :=
  ConeMorphismStatements.realExtension (ConeSpanQuotient.dualInclusion C E) y + realize v

/-- [source] CLS2011 [locator] intrinsic Q-v in its ORIGINAL character lattice beforeProposition3.2.9.
[relation] literal inverse image of original Q under the prescribed ORIGINAL affine embedding.
[status] construction [scope] may be defined for any set; lattice/fullness/exact-image claims are separate targets for actual nonempty faces. -/
def facePolytope : Set (RealSpace d) := {y | affineEmbedding C E v y ∈ Q}

/-- [source] CLS2011 [locator] original integral face lattice inProposition3.2.9.
[relation] EVERY actual integral coordinate maps to its EXACT original translated integral lattice vector.
[status] proved [scope] all lattice points, not only original ray/vertex tests. -/
@[simp] theorem affineEmbedding_realize (m : Lattice d) :
    affineEmbedding C E v (realize m) = realize (ConeSpanQuotient.dualInclusion C E m + v) := by
  simp [affineEmbedding,ConeMorphismStatements.realExtension_realize]

/-- [source] CLS2011 [locator] original vertex moved toZERO beforeProposition3.2.9.
[relation] when the ORIGINAL lattice vertex belongs to Q, actualZERO belongs to the constructed translated face polytope.
[status] proved [scope] no arbitrary origin or full-polytope assumption is supplied. -/
theorem zero_mem (hv : realize v ∈ Q) : (0 : RealSpace d) ∈ facePolytope Q C E v := by
  simpa [facePolytope,affineEmbedding] using hv

/-- [source] CLS2011 [locator] intrinsic face lattice/translation inProposition3.2.9 andExercise6.2.10.
[relation] constructed actual face polytope is full lattice of EXACT face dimension, affine image is EXACT original Q and original integral dual image is ENTIRE cone-span annihilator lattice.
[status] statement; unproved [scope] rankzero faces included; neither fullness nor equality to Q is a defining field or hypothesis. -/
def coordinateStatement : Prop :=
  ConeSpanQuotient.generatedLattice C = ConeSpanQuotient.spanLattice C ∧
  LatticePolytope (facePolytope Q C E v) ∧ FullDimensional (facePolytope Q C E v) ∧
  (d : ℤ) = faceDimension Q ∧ d + coneDimension C = n ∧
  affineEmbedding C E v '' facePolytope Q C E v = Q ∧
  Set.range (ConeSpanQuotient.dualInclusion C E) =
    {m : Lattice n | ∀ u ∈ ConeSpanQuotient.spanLattice C, pairing u m = 0}

variable (P : Set (RealSpace n)) (A : PolytopeDivisors.Data P) (τ : ConeIndex A.fan)
variable (E : ConeSpanQuotient.Coordinates τ.val d)

/-- [source] CLS2011 [locator] final cone identity inProposition3.2.9 and actual normal fan ofX_Q inExercise6.2.10.
[relation] ACTUAL normal fan of constructed original face polytope equals ACTUAL projected original star collection, and EVERY original nonempty subface has exactly the prescribed projected normal cone.
[status] statement; unproved [scope] normal cones are computed from original sets, not set equal by a desired-result structure field. -/
def starStatement : Prop :=
  CLS.Chapter02.NormalFans.normalFan (facePolytope Q τ.val E v) =
    ConeSpanQuotient.star A.fan τ E ∧
  ∀ R : Set (RealSpace n), NonemptyFace R Q →
    NonemptyFace R P ∧
    (CLS.Chapter02.NormalFans.normalCone P R).map (ConeSpanQuotient.realProjection τ.val E) =
      CLS.Chapter02.NormalFans.normalCone (facePolytope Q τ.val E v)
        (facePolytope R τ.val E v)

/-- [source] CLS2011 [locator] original face construction before/withinProposition3.2.9, required byExercise6.2.10.
[relation] any nonempty face of original full lattice P admits actual original normal-fan presentation, normal cone and quotient coordinates; EVERY compatible quotient coordinate and EVERY original lattice-vertex translation has actual full face polytope, exact star comparison and native canonical facet data.
[status] statement; unproved [scope] empty face excluded because source sigma_Q construction uses NONEMPTY faces; proper faces of all dimensions and Q=P included. All technical models and every desired coordinate/fullness/fan comparison are outputs. -/
def originalInputStatement : Prop :=
  LatticePolytope P → FullDimensional P → NonemptyFace Q P →
  ∃ (A : PolytopeDivisors.Data P) (τ : ConeIndex A.fan),
    τ.val = CLS.Chapter02.NormalFans.normalCone P Q ∧
    (∃ v : Lattice n, realize v ∈ Q ∧ IsVertex Q (realize v)) ∧
    ∃ d : ℕ, Nonempty (ConeSpanQuotient.Coordinates τ.val d) ∧
      ∀ (E : ConeSpanQuotient.Coordinates τ.val d) (v : Lattice n),
        realize v ∈ Q → IsVertex Q (realize v) →
        coordinateStatement Q τ.val E v ∧ starStatement Q v P A τ E ∧
          Nonempty (PolytopeDivisors.Data (facePolytope Q τ.val E v))

end Toric.FullBook.FacePolytopeCoordinates
