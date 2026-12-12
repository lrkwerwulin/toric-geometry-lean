module
public import Toric.ProjectiveLineGeometryStatements
public import Toric.ProjectiveLineFibrationStatements

/-!
# The two explicit projections, now on the projective boundary complement

The primal total space is the actual topological quotient
P^1(C) minus {[0:1],[1:0]}. Its proved affine-coordinate homeomorphism with
C^* is composed with the actual moment projection. This produces a genuine
Bundle.Trivialization and actual fiber homeomorphisms. The second projection
remains the explicitly restricted mirror annulus with its logarithmic map.

The character space is Hom(Z^1,U(1)) with the already specified topology.
The map named chosenDualHomeomorph uses the fixed coordinate basis to identify
a circle with its dual character circle. It is a topological identification
over the base, not an asserted holomorphic equivalence, canonical geometric
T-duality or mirror-symmetry theorem. Identifying the coordinate lattice with
actual H_1 and identifying characters with flat connections remain separate.

The homogeneous moment formula uses the coordinate convention [x:1], hence
|X0|^2 in the numerator. Relative to Cannas da Silva's displayed convention
this interchanges the homogeneous coordinates and rescales H by 2*L.
Homogeneous-representative independence, extension to boundary values, and
continuity on the compactified projective quotient are distinct targets.
The divisor equation X0*X1 and its zero set are defined and checked in the
geometry module; its interpretation as an anticanonical sheaf section is
not inferred by naming the present module SYZ.
-/

@[expose] public noncomputable section
open Complex Topology
open scoped LinearAlgebra.Projectivization
namespace Toric.ProjectiveLineSYZStatements

/-- The actual projection from the projective boundary complement to the open moment interval.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2*L
[source] Auroux2007
[locator] Section 4.1 and Lemma 4.1, p.14; Proposition 4.2, pp.14-15.
[relation] rank-one topological part of the toric fibration picture
[status] definition; actual construction or checked supporting law.
[scope] The complex projective quotient topology and its actual boundary complement are used. [x:1] places X0 in the numerator. The symplectic form and anticanonical sheaf identification are not inferred from the coordinate formula.
-/
def projectiveProjection (L : ℝ) (hL : 0 < L) (p : Toric.ProjectiveLineGeometryStatements.BoundaryComplement) : Toric.ProjectiveLineFibrationStatements.MomentBase L :=
  Toric.ProjectiveLineFibrationStatements.momentProjection L hL (Toric.ProjectiveLineGeometryStatements.torusComplementHomeomorph.symm p)

/-- The actual projective point with prescribed moment value and circle phase.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2*L
[source] Auroux2007
[locator] Section 4.1 and Lemma 4.1, p.14; Proposition 4.2, pp.14-15.
[relation] rank-one topological part of the toric fibration picture
[status] definition; actual construction or checked supporting law.
[scope] The complex projective quotient topology and its actual boundary complement are used. [x:1] places X0 in the numerator. The symplectic form and anticanonical sheaf identification are not inferred from the coordinate formula.
-/
def projectivePoint (L : ℝ) (b : Toric.ProjectiveLineFibrationStatements.MomentBase L) (θ : Circle) : Toric.ProjectiveLineGeometryStatements.BoundaryComplement :=
  Toric.ProjectiveLineGeometryStatements.torusComplementHomeomorph (Toric.ProjectiveLineFibrationStatements.primalPoint L b θ)

/-- The actual global coordinate homeomorphism of the projective boundary complement.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2*L
[source] Auroux2007
[locator] Section 4.1 and Lemma 4.1, p.14; Proposition 4.2, pp.14-15.
[relation] rank-one topological part of the toric fibration picture
[status] definition; actual construction or checked supporting law.
[scope] The complex projective quotient topology and its actual boundary complement are used. [x:1] places X0 in the numerator. The symplectic form and anticanonical sheaf identification are not inferred from the coordinate formula.
-/
def projectiveTrivialization (L : ℝ) (hL : 0 < L) :
    Toric.ProjectiveLineGeometryStatements.BoundaryComplement ≃ₜ Toric.ProjectiveLineFibrationStatements.MomentBase L × Circle :=
  Toric.ProjectiveLineGeometryStatements.torusComplementHomeomorph.symm.trans (Toric.ProjectiveLineFibrationStatements.primalTrivialization L hL)

/-- The primal projection recovers the prescribed moment value.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2*L
[status] proved; actual construction or checked supporting law.
[scope] The complex projective quotient topology and its actual boundary complement are used. [x:1] places X0 in the numerator. The symplectic form and anticanonical sheaf identification are not inferred from the coordinate formula.
-/
theorem projectiveProjection_point (L : ℝ) (hL : 0 < L) (b : Toric.ProjectiveLineFibrationStatements.MomentBase L) (θ : Circle) :
    projectiveProjection L hL (projectivePoint L b θ) = b := by
  unfold projectiveProjection projectivePoint
  rw [Toric.ProjectiveLineGeometryStatements.torusComplementHomeomorph.symm_apply_apply]
  exact Subtype.ext (Toric.ProjectiveLineFibrationStatements.momentValue_primalPoint L b θ)

/-- The moment value and angular coordinate reconstruct the projective point.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2*L
[status] proved; actual construction or checked supporting law.
[scope] The complex projective quotient topology and its actual boundary complement are used. [x:1] places X0 in the numerator. The symplectic form and anticanonical sheaf identification are not inferred from the coordinate formula.
-/
theorem projectivePoint_coordinates (L : ℝ) (hL : 0 < L) (p : Toric.ProjectiveLineGeometryStatements.BoundaryComplement) :
    projectivePoint L (projectiveProjection L hL p)
      (Toric.SemiFlatTorusStatements.phase (Toric.ProjectiveLineGeometryStatements.torusComplementHomeomorph.symm p)) = p := by
  unfold projectivePoint projectiveProjection
  rw [Toric.ProjectiveLineFibrationStatements.primalPoint_moment_phase, Toric.ProjectiveLineGeometryStatements.torusComplementHomeomorph.apply_symm_apply]

/-- The projection on the actual projective boundary complement is continuous.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2*L
[status] proved; actual construction or checked supporting law.
[scope] The complex projective quotient topology and its actual boundary complement are used. [x:1] places X0 in the numerator. The symplectic form and anticanonical sheaf identification are not inferred from the coordinate formula.
-/
theorem continuous_projectiveProjection (L : ℝ) (hL : 0 < L) :
    Continuous (projectiveProjection L hL) :=
  (Toric.ProjectiveLineFibrationStatements.continuous_momentProjection L hL).comp Toric.ProjectiveLineGeometryStatements.torusComplementHomeomorph.symm.continuous

/-- The reconstruction into the projective boundary complement is continuous.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2*L
[status] proved; actual construction or checked supporting law.
[scope] The complex projective quotient topology and its actual boundary complement are used. [x:1] places X0 in the numerator. The symplectic form and anticanonical sheaf identification are not inferred from the coordinate formula.
-/
theorem continuous_projectivePoint (L : ℝ) :
    Continuous (fun p : Toric.ProjectiveLineFibrationStatements.MomentBase L × Circle => projectivePoint L p.1 p.2) :=
  Toric.ProjectiveLineGeometryStatements.torusComplementHomeomorph.continuous.comp (Toric.ProjectiveLineFibrationStatements.continuous_primalPoint L)

/-- The actual Mathlib circle-bundle trivialization of the projective-complement projection.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2*L
[source] Auroux2007
[locator] Section 4.1 and Lemma 4.1, p.14; Proposition 4.2, pp.14-15.
[relation] rank-one topological part of the toric fibration picture
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Trivialization.lean, Bundle.Trivialization and Trivialization.preimageSingletonHomeomorph.
[relation] existing bundle and fiber API
[status] definition; actual construction or checked supporting law.
[scope] The complex projective quotient topology and its actual boundary complement are used. [x:1] places X0 in the numerator. The symplectic form and anticanonical sheaf identification are not inferred from the coordinate formula.
-/
def projectiveBundleTrivialization (L : ℝ) (hL : 0 < L) :
    Bundle.Trivialization Circle (projectiveProjection L hL) where
  toFun p := (projectiveProjection L hL p, Toric.SemiFlatTorusStatements.phase (Toric.ProjectiveLineGeometryStatements.torusComplementHomeomorph.symm p))
  invFun p := projectivePoint L p.1 p.2
  source := Set.univ
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' _ _ := Set.mem_univ _
  left_inv' p _ := projectivePoint_coordinates L hL p
  right_inv' p _ := by
    apply Prod.ext
    · exact projectiveProjection_point L hL p.1 p.2
    · change Toric.SemiFlatTorusStatements.phase (Toric.ProjectiveLineGeometryStatements.torusComplementHomeomorph.symm
        (Toric.ProjectiveLineGeometryStatements.torusComplementHomeomorph (Toric.ProjectiveLineFibrationStatements.primalPoint L p.1 p.2))) = p.2
      rw [Toric.ProjectiveLineGeometryStatements.torusComplementHomeomorph.symm_apply_apply, Toric.ProjectiveLineFibrationStatements.phase_primalPoint]
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := ((continuous_projectiveProjection L hL).prodMk
    (Toric.SemiFlatTorusStatements.continuous_phase.comp Toric.ProjectiveLineGeometryStatements.torusComplementHomeomorph.symm.continuous)).continuousOn
  continuousOn_invFun := (continuous_projectivePoint L).continuousOn
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := by ext p; simp
  proj_toFun _ _ := rfl

/-- Each actual fiber in the projective boundary complement is homeomorphic to the unit circle.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2*L
[source] Auroux2007
[locator] Section 4.1 and Lemma 4.1, p.14; Proposition 4.2, pp.14-15.
[relation] rank-one topological part of the toric fibration picture
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Trivialization.lean, Bundle.Trivialization and Trivialization.preimageSingletonHomeomorph.
[relation] existing bundle and fiber API
[status] definition; actual construction or checked supporting law.
[scope] The complex projective quotient topology and its actual boundary complement are used. [x:1] places X0 in the numerator. The symplectic form and anticanonical sheaf identification are not inferred from the coordinate formula.
-/
def projectiveFiberHomeomorph (L : ℝ) (hL : 0 < L) (b : Toric.ProjectiveLineFibrationStatements.MomentBase L) :
    (projectiveProjection L hL ⁻¹' {b}) ≃ₜ Circle :=
  (projectiveBundleTrivialization L hL).preimageSingletonHomeomorph (by trivial)

/-- The chosen coordinate-basis identification of the primal total space with the mirror annulus.

[source] Auroux2007
[locator] Section 2.2, pp.4-6; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] explicit composition of constructed coordinate maps
[status] definition; actual construction or checked supporting law.
[scope] The actual coordinate-character model uses a fixed lattice basis. No homology calculation, connection-moduli classification, holomorphic equivalence or canonical T-duality is assumed.
-/
def chosenDualHomeomorph (L : ℝ) (hL : 0 < L) :
    Toric.ProjectiveLineGeometryStatements.BoundaryComplement ≃ₜ Toric.ProjectiveLineFibrationStatements.MirrorAnnulus L :=
  (projectiveTrivialization L hL).trans (Toric.ProjectiveLineFibrationStatements.mirrorTrivialization L).symm

/-- The chosen total-space identification preserves the specified projections to the base.

[source] Auroux2007
[locator] Section 2.2, pp.4-6; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] explicit composition of constructed coordinate maps
[status] proved; actual construction or checked supporting law.
[scope] The actual coordinate-character model uses a fixed lattice basis. No homology calculation, connection-moduli classification, holomorphic equivalence or canonical T-duality is assumed.
-/
theorem chosenDual_over_base (L : ℝ) (hL : 0 < L) (p : Toric.ProjectiveLineGeometryStatements.BoundaryComplement) :
    Toric.ProjectiveLineFibrationStatements.mirrorProjection L (chosenDualHomeomorph L hL p) = projectiveProjection L hL p := by
  apply Subtype.ext
  exact Toric.SemiFlatTorusStatements.logRadius_polarUnit _ _

/-- The actual product of the open moment interval with rank-one unitary lattice characters.

[source] Auroux2007
[locator] Section 2.2, pp.4-6; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] explicit composition of constructed coordinate maps
[status] definition; actual construction or checked supporting law.
[scope] The actual coordinate-character model uses a fixed lattice basis. No homology calculation, connection-moduli classification, holomorphic equivalence or canonical T-duality is assumed.
-/
abbrev projectiveHolonomySpace (L : ℝ) := Toric.ProjectiveLineFibrationStatements.MomentBase L × Toric.SemiFlatTorusStatements.UnitaryCharacter 1

/-- The actual coordinate homeomorphism between the mirror annulus and the base-character product.

[source] Auroux2007
[locator] Section 2.2, pp.4-6; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] explicit composition of constructed coordinate maps
[status] definition; actual construction or checked supporting law.
[scope] The actual coordinate-character model uses a fixed lattice basis. No homology calculation, connection-moduli classification, holomorphic equivalence or canonical T-duality is assumed.
-/
def holonomyModuliHomeomorph (L : ℝ) :
    Toric.ProjectiveLineFibrationStatements.MirrorAnnulus L ≃ₜ projectiveHolonomySpace L :=
  (Toric.ProjectiveLineFibrationStatements.mirrorTrivialization L).trans
    (Homeomorph.prodCongr (Homeomorph.refl _) Toric.ProjectiveLineFibrationStatements.circleCharacterHomeomorph)

/-- The projection forgetting the actual unitary lattice character.

[source] Auroux2007
[locator] Section 2.2, pp.4-6; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] explicit composition of constructed coordinate maps
[status] definition; actual construction or checked supporting law.
[scope] The actual coordinate-character model uses a fixed lattice basis. No homology calculation, connection-moduli classification, holomorphic equivalence or canonical T-duality is assumed.
-/
def holonomyProjection (L : ℝ) : projectiveHolonomySpace L → Toric.ProjectiveLineFibrationStatements.MomentBase L := Prod.fst

/-- The character-coordinate homeomorphism commutes with the mirror projection.

[source] Auroux2007
[locator] Section 2.2, pp.4-6; Proposition 4.2 and equation (4.1), pp.14-15.
[relation] explicit composition of constructed coordinate maps
[status] proved; actual construction or checked supporting law.
[scope] The actual coordinate-character model uses a fixed lattice basis. No homology calculation, connection-moduli classification, holomorphic equivalence or canonical T-duality is assumed.
-/
theorem holonomyModuli_over_base (L : ℝ) (z : Toric.ProjectiveLineFibrationStatements.MirrorAnnulus L) :
    holonomyProjection L (holonomyModuliHomeomorph L z) = Toric.ProjectiveLineFibrationStatements.mirrorProjection L z := rfl

/-- The displayed homogeneous moment expression evaluated on an actual projective representative.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2*L
[status] definition; actual construction or checked supporting law.
[scope] The complex projective quotient topology and its actual boundary complement are used. [x:1] places X0 in the numerator. The symplectic form and anticanonical sheaf identification are not inferred from the coordinate formula.
-/
def homogeneousMoment (L : ℝ) (p : Toric.ProjectiveLineGeometryStatements.ComplexProjectiveLine) : ℝ :=
  L * ‖p.rep 0‖ ^ 2 / (‖p.rep 0‖ ^ 2 + ‖p.rep 1‖ ^ 2)

/-- The homogeneous expression is invariant under nonzero scalar rescaling of a nonzero representative.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2*L
[status] statement; target proposition defined, no proof supplied.
[scope] The complex projective quotient topology and its actual boundary complement are used. [x:1] places X0 in the numerator. The symplectic form and anticanonical sheaf identification are not inferred from the coordinate formula.
-/
def homogeneousMomentScalingStatement (L : ℝ) : Prop :=
  ∀ (a : ℂˣ) (v : Fin 2 → ℂ), v ≠ 0 →
    L * ‖(a : ℂ) * v 0‖ ^ 2 /
      (‖(a : ℂ) * v 0‖ ^ 2 + ‖(a : ℂ) * v 1‖ ^ 2) =
    L * ‖v 0‖ ^ 2 / (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)

/-- The projection on the boundary complement equals the homogeneous-coordinate expression.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2*L
[status] statement; target proposition defined, no proof supplied.
[scope] The complex projective quotient topology and its actual boundary complement are used. [x:1] places X0 in the numerator. The symplectic form and anticanonical sheaf identification are not inferred from the coordinate formula.
-/
def projectionHomogeneousFormulaStatement (L : ℝ) (hL : 0 < L) : Prop :=
  ∀ p : Toric.ProjectiveLineGeometryStatements.BoundaryComplement, (projectiveProjection L hL p).val = homogeneousMoment L p.val

/-- The two distinguished projective points have moment values 0 and L.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2*L
[status] statement; target proposition defined, no proof supplied.
[scope] The complex projective quotient topology and its actual boundary complement are used. [x:1] places X0 in the numerator. The symplectic form and anticanonical sheaf identification are not inferred from the coordinate formula.
-/
def boundaryMomentValuesStatement (L : ℝ) : Prop :=
  homogeneousMoment L Toric.ProjectiveLineGeometryStatements.zeroPoint = 0 ∧ homogeneousMoment L Toric.ProjectiveLineGeometryStatements.infinityPoint = L

/-- The homogeneous expression defines a continuous function on the actual projective quotient.

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2*L
[status] statement; target proposition defined, no proof supplied.
[scope] The complex projective quotient topology and its actual boundary complement are used. [x:1] places X0 in the numerator. The symplectic form and anticanonical sheaf identification are not inferred from the coordinate formula.
-/
def homogeneousMomentContinuousStatement (L : ℝ) : Prop :=
  Continuous (homogeneousMoment L)

/-- For L>0 the homogeneous moment map has image exactly the closed interval [0,L].

[source] Cannas2019
[locator] Section 3, examples (1) and (1'), pp.126-127, especially the homogeneous moment formula on p.127.
[relation] coordinate interchange and scaling by 2*L
[status] statement; target proposition defined, no proof supplied.
[scope] The complex projective quotient topology and its actual boundary complement are used. [x:1] places X0 in the numerator. The symplectic form and anticanonical sheaf identification are not inferred from the coordinate formula.
-/
def compactifiedMomentRangeStatement (L : ℝ) (_hL : 0 < L) : Prop :=
  Set.range (homogeneousMoment L) = Set.Icc 0 L

end Toric.ProjectiveLineSYZStatements
