module
public import Toric.SemiFlatTorusStatements
public import Mathlib.Topology.FiberBundle.Basic

/-!
# Lattice local systems and their actual dual character bundles

A LatticeCocycle consists of an open cover and locally constant transition
automorphisms of Z^n, with identity and cocycle laws. Local constancy is
expressed as continuity into the discrete automorphism group. No affine
atlas, tangent lattice, Hessian metric, geometric H_1 identification or
singular-fiber extension is included in this input.

The dual transition is phi |-> phi o A^(-1). It is a proved homeomorphism of
the character torus, and the cocycle constructs an actual FiberBundleCore.
The original lattice bundle and the dual character bundle carry an actual
continuous evaluation pairing over their common base. Identity characters
give a proved continuous zero section. Matrix coordinates use columns
A_ij=(A e_j)_i; dual angular coordinates therefore use inverse transpose.

Gross's Definition 1.1 distinguishes tropical affine transitions
R^n semidirect GL_n(Z) from integral affine transitions with integral
translation parts. This file imposes neither affine structure: it extracts
only the lattice-local-system and duality component of Definition 2.1.
The source's TB/Lambda and T*B/check-Lambda are not asserted equal to this
character bundle without an additional comparison. The topology on the
character space is the actual basis-evaluation topology constructed in
SemiFlatTorusStatements, with its proved torus homeomorphism.
-/

@[expose] public noncomputable section
open Topology Toric Toric.SemiFlatTorusStatements
namespace Toric.DualLatticeBundleStatements
variable {n : ℕ}

/-- The actual group of additive automorphisms of the rank-n integer lattice.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[status] definition; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
abbrev LatticeAutomorphism (n : ℕ) := Lattice n ≃+ Lattice n

/-- The discrete topology on integral lattice automorphisms.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[status] definition; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
instance latticeAutomorphismTopology : TopologicalSpace (LatticeAutomorphism n) := ⊥
/-- The specified automorphism topology is discrete.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[status] proved; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
instance latticeAutomorphismDiscrete : DiscreteTopology (LatticeAutomorphism n) := ⟨rfl⟩

/-- An additive lattice automorphism regarded as a multiplicative group equivalence.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[status] definition; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
def latticeMultiplicativeEquiv (e : LatticeAutomorphism n) :
    Multiplicative (Lattice n) ≃* Multiplicative (Lattice n) where
  toFun x := Multiplicative.ofAdd (e x.toAdd)
  invFun x := Multiplicative.ofAdd (e.symm x.toAdd)
  left_inv x := congrArg Multiplicative.ofAdd (e.symm_apply_apply x.toAdd)
  right_inv x := congrArg Multiplicative.ofAdd (e.apply_symm_apply x.toAdd)
  map_mul' x y := congrArg Multiplicative.ofAdd (e.map_add x.toAdd y.toAdd)

/-- Transport of unitary characters by precomposition with the inverse lattice automorphism.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Auroux2007
[locator] Section 2.2, pp.4-6, unitary local systems and holonomy; Remark 2.10, p.6.
[relation] character-space model; no geometric homology or gauge-moduli classification inferred
[status] definition; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established. Lattice vectors are columns; phi transports by phi o A^(-1), so angular exponent coordinates use (A^(-1))^T.
-/
def characterTransport (e : LatticeAutomorphism n) (φ : UnitaryCharacter n) :
    UnitaryCharacter n := φ.comp (latticeMultiplicativeEquiv e.symm).toMonoidHom

/-- The pointwise formula for inverse character transport.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Auroux2007
[locator] Section 2.2, pp.4-6, unitary local systems and holonomy; Remark 2.10, p.6.
[relation] character-space model; no geometric homology or gauge-moduli classification inferred
[status] proved; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
theorem characterTransport_apply (e : LatticeAutomorphism n) (φ : UnitaryCharacter n)
    (m : Multiplicative (Lattice n)) :
    characterTransport e φ m = φ (Multiplicative.ofAdd (e.symm m.toAdd)) := rfl

/-- Identity lattice transport induces identity character transport.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Auroux2007
[locator] Section 2.2, pp.4-6, unitary local systems and holonomy; Remark 2.10, p.6.
[relation] character-space model; no geometric homology or gauge-moduli classification inferred
[status] proved; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
theorem characterTransport_refl (φ : UnitaryCharacter n) :
    characterTransport (AddEquiv.refl (Lattice n)) φ = φ := by
  ext m
  rfl

/-- Inverse character transport respects the ordered transition cocycle.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Auroux2007
[locator] Section 2.2, pp.4-6, unitary local systems and holonomy; Remark 2.10, p.6.
[relation] character-space model; no geometric homology or gauge-moduli classification inferred
[status] proved; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
theorem characterTransport_trans (e f : LatticeAutomorphism n) (φ : UnitaryCharacter n) :
    characterTransport f (characterTransport e φ) = characterTransport (e.trans f) φ := by
  ext m
  rfl

/-- The transport by the inverse automorphism is inverse character transport.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Auroux2007
[locator] Section 2.2, pp.4-6, unitary local systems and holonomy; Remark 2.10, p.6.
[relation] character-space model; no geometric homology or gauge-moduli classification inferred
[status] proved; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
theorem characterTransport_symm (e : LatticeAutomorphism n) (φ : UnitaryCharacter n) :
    characterTransport e.symm (characterTransport e φ) = φ := by
  ext m
  simp [characterTransport_apply]

/-- Transport by a fixed lattice automorphism is continuous on the actual character torus.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Auroux2007
[locator] Section 2.2, pp.4-6, unitary local systems and holonomy; Remark 2.10, p.6.
[relation] character-space model; no geometric homology or gauge-moduli classification inferred
[status] proved; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
theorem continuous_characterTransport (e : LatticeAutomorphism n) :
    Continuous (characterTransport e) := by
  change @Continuous _ _ _ (TopologicalSpace.induced (holonomyCoordinates (n := n))
    (inferInstanceAs (TopologicalSpace (AngularTorus n)))) (characterTransport e)
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  exact unitaryCharacter_evaluation_continuous
    (Multiplicative.ofAdd (e.symm (Pi.single i 1)))

/-- The actual character-torus homeomorphism induced by a lattice automorphism.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Auroux2007
[locator] Section 2.2, pp.4-6, unitary local systems and holonomy; Remark 2.10, p.6.
[relation] character-space model; no geometric homology or gauge-moduli classification inferred
[status] definition; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
def characterTransportHomeomorph (e : LatticeAutomorphism n) :
    UnitaryCharacter n ≃ₜ UnitaryCharacter n where
  toFun := characterTransport e
  invFun := characterTransport e.symm
  left_inv := characterTransport_symm e
  right_inv φ := by simpa using characterTransport_symm e.symm φ
  continuous_toFun := continuous_characterTransport e
  continuous_invFun := continuous_characterTransport e.symm

/-- Character transport is jointly continuous with a discrete automorphism parameter.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Auroux2007
[locator] Section 2.2, pp.4-6, unitary local systems and holonomy; Remark 2.10, p.6.
[relation] character-space model; no geometric homology or gauge-moduli classification inferred
[status] proved; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
theorem continuous_characterTransport_uncurry :
    Continuous (fun p : LatticeAutomorphism n × UnitaryCharacter n =>
      characterTransport p.1 p.2) :=
  continuous_prod_of_discrete_left.mpr continuous_characterTransport

/-- An open-cover presentation of a rank-n lattice local system, with genuine transition and cocycle data.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[status] definition; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established. The structure fields are explicit local-system data and cocycle laws, not an opaque witness of a desired mirror theorem.
-/
structure LatticeCocycle (ι B : Type*) [TopologicalSpace B] (n : ℕ) where
  baseSet : ι → Set B
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  indexAt : B → ι
  mem_baseSet_at : ∀ b, b ∈ baseSet (indexAt b)
  transition : ι → ι → B → LatticeAutomorphism n
  transition_self : ∀ i, ∀ b ∈ baseSet i, transition i i b = AddEquiv.refl _
  continuousOn_transition : ∀ i j, ContinuousOn (transition i j) (baseSet i ∩ baseSet j)
  transition_comp : ∀ i j k, ∀ b ∈ baseSet i ∩ baseSet j ∩ baseSet k,
    (transition i j b).trans (transition j k b) = transition i k b

variable {ι B : Type*} [TopologicalSpace B]

/-- The actual dual-character fiber-bundle core constructed from inverse transition maps.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Auroux2007
[locator] Section 2.2, pp.4-6, unitary local systems and holonomy; Remark 2.10, p.6.
[relation] character-space model; no geometric homology or gauge-moduli classification inferred
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Basic.lean, FiberBundleCore, localTriv, continuous_const_section, continuous_proj and isOpenMap_proj; Mathlib/Topology/FiberBundle/Trivialization.lean, preimageSingletonHomeomorph.
[relation] actual existing topological bundle API
[status] definition; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
def dualCharacterCore (c : LatticeCocycle ι B n) : FiberBundleCore ι B (UnitaryCharacter n) where
  baseSet := c.baseSet
  isOpen_baseSet := c.isOpen_baseSet
  indexAt := c.indexAt
  mem_baseSet_at := c.mem_baseSet_at
  coordChange i j b φ := characterTransport (c.transition i j b) φ
  coordChange_self i b hb φ := by rw [c.transition_self i b hb]; exact characterTransport_refl φ
  continuousOn_coordChange i j := by
    change ContinuousOn ((fun p : LatticeAutomorphism n × UnitaryCharacter n =>
      characterTransport p.1 p.2) ∘
        fun p : B × UnitaryCharacter n => (c.transition i j p.1, p.2)) _
    apply continuous_characterTransport_uncurry.comp_continuousOn
    exact ((c.continuousOn_transition i j).comp continuous_fst.continuousOn
      (fun (p : B × UnitaryCharacter n) (hp : p ∈ ((c.baseSet i ∩ c.baseSet j) ×ˢ Set.univ)) => hp.1)).prodMk continuous_snd.continuousOn
  coordChange_comp i j k b hb φ := by
    rw [characterTransport_trans, c.transition_comp i j k b hb]

/-- The actual topological total space of the dual character bundle.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Auroux2007
[locator] Section 2.2, pp.4-6, unitary local systems and holonomy; Remark 2.10, p.6.
[relation] character-space model; no geometric homology or gauge-moduli classification inferred
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Basic.lean, FiberBundleCore, localTriv, continuous_const_section, continuous_proj and isOpenMap_proj; Mathlib/Topology/FiberBundle/Trivialization.lean, preimageSingletonHomeomorph.
[relation] actual existing topological bundle API
[status] definition; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
abbrev DualCharacterTotalSpace (c : LatticeCocycle ι B n) := (dualCharacterCore c).TotalSpace

/-- The actual projection of the dual character bundle to its base.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Basic.lean, FiberBundleCore, localTriv, continuous_const_section, continuous_proj and isOpenMap_proj; Mathlib/Topology/FiberBundle/Trivialization.lean, preimageSingletonHomeomorph.
[relation] actual existing topological bundle API
[status] definition; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
def dualProjection (c : LatticeCocycle ι B n) : DualCharacterTotalSpace c → B :=
  (dualCharacterCore c).proj

/-- An actual local trivialization of the dual character bundle.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Basic.lean, FiberBundleCore, localTriv, continuous_const_section, continuous_proj and isOpenMap_proj; Mathlib/Topology/FiberBundle/Trivialization.lean, preimageSingletonHomeomorph.
[relation] actual existing topological bundle API
[status] definition; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
def dualLocalTrivialization (c : LatticeCocycle ι B n) (i : ι) :
    Bundle.Trivialization (UnitaryCharacter n) (dualProjection c) :=
  (dualCharacterCore c).localTriv i

/-- Each fiber is homeomorphic to the unitary character group of the fixed rank-n lattice.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Auroux2007
[locator] Section 2.2, pp.4-6, unitary local systems and holonomy; Remark 2.10, p.6.
[relation] character-space model; no geometric homology or gauge-moduli classification inferred
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Basic.lean, FiberBundleCore, localTriv, continuous_const_section, continuous_proj and isOpenMap_proj; Mathlib/Topology/FiberBundle/Trivialization.lean, preimageSingletonHomeomorph.
[relation] actual existing topological bundle API
[status] definition; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
def dualFiberHomeomorph (c : LatticeCocycle ι B n) (b : B) :
    (dualProjection c ⁻¹' {b}) ≃ₜ UnitaryCharacter n :=
  (dualLocalTrivialization c (c.indexAt b)).preimageSingletonHomeomorph (c.mem_baseSet_at b)

/-- Each dual fiber is homeomorphic to the standard n-dimensional angular torus.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Auroux2007
[locator] Section 2.2, pp.4-6, unitary local systems and holonomy; Remark 2.10, p.6.
[relation] character-space model; no geometric homology or gauge-moduli classification inferred
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Basic.lean, FiberBundleCore, localTriv, continuous_const_section, continuous_proj and isOpenMap_proj; Mathlib/Topology/FiberBundle/Trivialization.lean, preimageSingletonHomeomorph.
[relation] actual existing topological bundle API
[status] definition; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
def dualFiberTorusHomeomorph (c : LatticeCocycle ι B n) (b : B) :
    (dualProjection c ⁻¹' {b}) ≃ₜ AngularTorus n :=
  (dualFiberHomeomorph c b).trans (holonomyHomeomorph n).symm

/-- Lattice transport and inverse character transport preserve their evaluation pairing.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Auroux2007
[locator] Section 2.2, pp.4-6, unitary local systems and holonomy; Remark 2.10, p.6.
[relation] character-space model; no geometric homology or gauge-moduli classification inferred
[status] proved; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
theorem evaluation_transport (e : LatticeAutomorphism n) (φ : UnitaryCharacter n)
    (m : Lattice n) :
    characterTransport e φ (Multiplicative.ofAdd (e m)) = φ (Multiplicative.ofAdd m) := by
  simp [characterTransport_apply]

/-- Every character transition fixes the identity character.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Auroux2007
[locator] Section 2.2, pp.4-6, unitary local systems and holonomy; Remark 2.10, p.6.
[relation] character-space model; no geometric homology or gauge-moduli classification inferred
[status] proved; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
theorem characterTransport_one (e : LatticeAutomorphism n) :
    characterTransport e (1 : UnitaryCharacter n) = 1 := by
  ext m
  rfl

/-- The lattice action is jointly continuous with the discrete automorphism parameter.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[status] proved; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
theorem continuous_latticeTransport_uncurry :
    Continuous (fun p : LatticeAutomorphism n × Lattice n => p.1 p.2) := by
  apply continuous_prod_of_discrete_left.mpr
  intro e
  exact continuous_of_discreteTopology

/-- The actual discrete lattice fiber-bundle core constructed from the given cocycle.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Basic.lean, FiberBundleCore, localTriv, continuous_const_section, continuous_proj and isOpenMap_proj; Mathlib/Topology/FiberBundle/Trivialization.lean, preimageSingletonHomeomorph.
[relation] actual existing topological bundle API
[status] definition; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
def latticeCore (c : LatticeCocycle ι B n) : FiberBundleCore ι B (Lattice n) where
  baseSet := c.baseSet
  isOpen_baseSet := c.isOpen_baseSet
  indexAt := c.indexAt
  mem_baseSet_at := c.mem_baseSet_at
  coordChange i j b m := c.transition i j b m
  coordChange_self i b hb m := by rw [c.transition_self i b hb]; rfl
  continuousOn_coordChange i j := by
    change ContinuousOn ((fun p : LatticeAutomorphism n × Lattice n => p.1 p.2) ∘
      fun p : B × Lattice n => (c.transition i j p.1, p.2)) _
    apply continuous_latticeTransport_uncurry.comp_continuousOn
    exact ((c.continuousOn_transition i j).comp continuous_fst.continuousOn
      (fun (p : B × Lattice n) (hp : p ∈ ((c.baseSet i ∩ c.baseSet j) ×ˢ Set.univ)) => hp.1)).prodMk continuous_snd.continuousOn
  coordChange_comp i j k b hb m := by
    exact DFunLike.congr_fun (c.transition_comp i j k b hb) m

/-- The actual total space of the discrete lattice bundle.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Basic.lean, FiberBundleCore, localTriv, continuous_const_section, continuous_proj and isOpenMap_proj; Mathlib/Topology/FiberBundle/Trivialization.lean, preimageSingletonHomeomorph.
[relation] actual existing topological bundle API
[status] definition; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
abbrev LatticeTotalSpace (c : LatticeCocycle ι B n) := (latticeCore c).TotalSpace

/-- The actual projection of the lattice bundle to the common base.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Basic.lean, FiberBundleCore, localTriv, continuous_const_section, continuous_proj and isOpenMap_proj; Mathlib/Topology/FiberBundle/Trivialization.lean, preimageSingletonHomeomorph.
[relation] actual existing topological bundle API
[status] definition; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
def latticeProjection (c : LatticeCocycle ι B n) : LatticeTotalSpace c → B :=
  (latticeCore c).proj

/-- An actual local trivialization of the lattice bundle.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Basic.lean, FiberBundleCore, localTriv, continuous_const_section, continuous_proj and isOpenMap_proj; Mathlib/Topology/FiberBundle/Trivialization.lean, preimageSingletonHomeomorph.
[relation] actual existing topological bundle API
[status] definition; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
def latticeLocalTrivialization (c : LatticeCocycle ι B n) (i : ι) :
    Bundle.Trivialization (Lattice n) (latticeProjection c) := (latticeCore c).localTriv i

/-- The actual section given by the identity character in every fiber.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Auroux2007
[locator] Section 2.2, pp.4-6, unitary local systems and holonomy; Remark 2.10, p.6.
[relation] character-space model; no geometric homology or gauge-moduli classification inferred
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Basic.lean, FiberBundleCore, localTriv, continuous_const_section, continuous_proj and isOpenMap_proj; Mathlib/Topology/FiberBundle/Trivialization.lean, preimageSingletonHomeomorph.
[relation] actual existing topological bundle API
[status] definition; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
def dualZeroSection (c : LatticeCocycle ι B n) (b : B) : DualCharacterTotalSpace c :=
  ⟨b, (show (dualCharacterCore c).Fiber b from (1 : UnitaryCharacter n))⟩

/-- The identity-character section projects to the prescribed base point.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[status] proved; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
theorem dualZeroSection_projection (c : LatticeCocycle ι B n) (b : B) :
    dualProjection c (dualZeroSection c b) = b := rfl

/-- The actual fiber product of lattice and character total spaces, with the subspace topology.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Auroux2007
[locator] Section 2.2, pp.4-6, unitary local systems and holonomy; Remark 2.10, p.6.
[relation] character-space model; no geometric homology or gauge-moduli classification inferred
[status] definition; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
abbrev EvaluationDomain (c : LatticeCocycle ι B n) :=
  {p : LatticeTotalSpace c × DualCharacterTotalSpace c //
    latticeProjection c p.1 = dualProjection c p.2}

/-- The evaluation pairing in the preferred common local lattice coordinates.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Auroux2007
[locator] Section 2.2, pp.4-6, unitary local systems and holonomy; Remark 2.10, p.6.
[relation] character-space model; no geometric homology or gauge-moduli classification inferred
[status] definition; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
def bundleEvaluation (c : LatticeCocycle ι B n) (p : EvaluationDomain c) : Circle :=
  (show UnitaryCharacter n from p.val.2.2)
    (Multiplicative.ofAdd (show Lattice n from p.val.1.2))

/-- The identity-character section is globally continuous.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Auroux2007
[locator] Section 2.2, pp.4-6, unitary local systems and holonomy; Remark 2.10, p.6.
[relation] character-space model; no geometric homology or gauge-moduli classification inferred
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Basic.lean, FiberBundleCore, localTriv, continuous_const_section, continuous_proj and isOpenMap_proj; Mathlib/Topology/FiberBundle/Trivialization.lean, preimageSingletonHomeomorph.
[relation] actual existing topological bundle API
[status] proved; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
theorem dualZeroSection_continuous (c : LatticeCocycle ι B n) :
    Continuous (dualZeroSection c) :=
  (dualCharacterCore c).continuous_const_section 1 (fun i j b _ =>
    characterTransport_one (c.transition i j b))

/-- Evaluation is jointly continuous on a discrete lattice and its character torus.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Auroux2007
[locator] Section 2.2, pp.4-6, unitary local systems and holonomy; Remark 2.10, p.6.
[relation] character-space model; no geometric homology or gauge-moduli classification inferred
[status] proved; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
theorem continuous_evaluation :
    Continuous (fun p : Lattice n × UnitaryCharacter n => p.2 (Multiplicative.ofAdd p.1)) :=
  continuous_prod_of_discrete_left.mpr (fun m =>
    unitaryCharacter_evaluation_continuous (Multiplicative.ofAdd m))

/-- In every common local chart the global pairing is the usual lattice-character evaluation.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Auroux2007
[locator] Section 2.2, pp.4-6, unitary local systems and holonomy; Remark 2.10, p.6.
[relation] character-space model; no geometric homology or gauge-moduli classification inferred
[status] proved; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
theorem bundleEvaluation_local (c : LatticeCocycle ι B n) (i : ι)
    (p : EvaluationDomain c) :
    (dualLocalTrivialization c i p.val.2).2
      (Multiplicative.ofAdd (latticeLocalTrivialization c i p.val.1).2) =
        bundleEvaluation c p := by
  rcases p with ⟨⟨⟨b, m⟩, ⟨b', φ⟩⟩, h⟩
  change b = b' at h
  subst b'
  exact evaluation_transport (c.transition (c.indexAt b) i b) φ m

/-- The actual global pairing on the fiber product is continuous.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Auroux2007
[locator] Section 2.2, pp.4-6, unitary local systems and holonomy; Remark 2.10, p.6.
[relation] character-space model; no geometric homology or gauge-moduli classification inferred
[status] proved; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
theorem bundleEvaluation_continuous (c : LatticeCocycle ι B n) :
    Continuous (bundleEvaluation c) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let i := c.indexAt (latticeProjection c p.val.1)
  have hl : p.val.1 ∈ (latticeLocalTrivialization c i).source := c.mem_baseSet_at _
  have hd : p.val.2 ∈ (dualLocalTrivialization c i).source := by
    change dualProjection c p.val.2 ∈ c.baseSet i
    rw [← p.property]
    exact c.mem_baseSet_at _
  have h1 := ((latticeLocalTrivialization c i).continuousAt hl).comp (f := fun q : EvaluationDomain c => q.val.1)
    (continuous_fst.comp continuous_subtype_val).continuousAt
  have h2 := ((dualLocalTrivialization c i).continuousAt hd).comp (f := fun q : EvaluationDomain c => q.val.2)
    (continuous_snd.comp continuous_subtype_val).continuousAt
  have h := continuous_evaluation.continuousAt.comp (h1.snd.prodMk h2.snd)
  change ContinuousAt (fun q : EvaluationDomain c =>
    (dualLocalTrivialization c i q.val.2).2
      (Multiplicative.ofAdd (latticeLocalTrivialization c i q.val.1).2)) p at h
  simpa only [bundleEvaluation_local] using h

/-- The actual dual-bundle projection is continuous.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Basic.lean, FiberBundleCore, localTriv, continuous_const_section, continuous_proj and isOpenMap_proj; Mathlib/Topology/FiberBundle/Trivialization.lean, preimageSingletonHomeomorph.
[relation] actual existing topological bundle API
[status] proved; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
theorem dualProjection_continuous (c : LatticeCocycle ι B n) :
    Continuous (dualProjection c) := (dualCharacterCore c).continuous_proj

/-- The actual dual-bundle projection is an open map.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Mathlib401d
[locator] Mathlib/Topology/FiberBundle/Basic.lean, FiberBundleCore, localTriv, continuous_const_section, continuous_proj and isOpenMap_proj; Mathlib/Topology/FiberBundle/Trivialization.lean, preimageSingletonHomeomorph.
[relation] actual existing topological bundle API
[status] proved; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
theorem dualProjection_open (c : LatticeCocycle ι B n) :
    IsOpenMap (dualProjection c) := (dualCharacterCore c).isOpenMap_proj

/-- The integer matrix of a lattice automorphism in the standard column convention.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Mathlib401d
[locator] Mathlib/Algebra/Module/Equiv/Basic.lean, AddEquiv.toIntLinearEquiv; Mathlib/LinearAlgebra/Matrix/ToLin.lean, LinearMap.toMatrix', toMatrix'_comp and toMatrix'_id.
[relation] checked comparison with actual matrix coordinates
[status] definition; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established. Lattice vectors are columns; phi transports by phi o A^(-1), so angular exponent coordinates use (A^(-1))^T.
-/
def integralMatrix (e : LatticeAutomorphism n) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => e (Pi.single j 1) i

/-- The dual angular-coordinate transition uses the inverse transpose matrix.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Auroux2007
[locator] Section 2.2, pp.4-6, unitary local systems and holonomy; Remark 2.10, p.6.
[relation] character-space model; no geometric homology or gauge-moduli classification inferred
[status] proved; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established. Lattice vectors are columns; phi transports by phi o A^(-1), so angular exponent coordinates use (A^(-1))^T.
-/
theorem characterTransport_coordinates (e : LatticeAutomorphism n) (φ : UnitaryCharacter n)
    (i : Fin n) : holonomyCoordinates (characterTransport e φ) i =
      ∏ j, holonomyCoordinates φ j ^ integralMatrix e.symm j i := by
  change φ (Multiplicative.ofAdd (e.symm (Pi.single i 1))) = _
  exact (DFunLike.congr_fun (coordinateHolonomy_holonomyCoordinates φ)
    (Multiplicative.ofAdd (e.symm (Pi.single i 1)))).symm

/-- The explicitly defined integer matrix agrees with Mathlib linear-map coordinates.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Mathlib401d
[locator] Mathlib/Algebra/Module/Equiv/Basic.lean, AddEquiv.toIntLinearEquiv; Mathlib/LinearAlgebra/Matrix/ToLin.lean, LinearMap.toMatrix', toMatrix'_comp and toMatrix'_id.
[relation] checked comparison with actual matrix coordinates
[status] proved; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
theorem integralMatrix_toMatrix (e : LatticeAutomorphism n) :
    integralMatrix e = LinearMap.toMatrix' e.toIntLinearEquiv.toLinearMap := rfl

/-- The matrix of the inverse lattice automorphism is a right inverse.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Mathlib401d
[locator] Mathlib/Algebra/Module/Equiv/Basic.lean, AddEquiv.toIntLinearEquiv; Mathlib/LinearAlgebra/Matrix/ToLin.lean, LinearMap.toMatrix', toMatrix'_comp and toMatrix'_id.
[relation] checked comparison with actual matrix coordinates
[status] proved; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
theorem integralMatrix_mul_inverse (e : LatticeAutomorphism n) :
    integralMatrix e * integralMatrix e.symm = 1 := by
  rw [integralMatrix_toMatrix, integralMatrix_toMatrix, ← LinearMap.toMatrix'_comp]
  have h : e.toIntLinearEquiv.toLinearMap.comp e.symm.toIntLinearEquiv.toLinearMap =
      LinearMap.id := by
    apply LinearMap.ext
    intro m
    funext i
    exact congrFun (e.apply_symm_apply m) i
  rw [h, LinearMap.toMatrix'_id]

/-- The matrix of the inverse lattice automorphism is a left inverse.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[source] Mathlib401d
[locator] Mathlib/Algebra/Module/Equiv/Basic.lean, AddEquiv.toIntLinearEquiv; Mathlib/LinearAlgebra/Matrix/ToLin.lean, LinearMap.toMatrix', toMatrix'_comp and toMatrix'_id.
[relation] checked comparison with actual matrix coordinates
[status] proved; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
theorem integralMatrix_inverse_mul (e : LatticeAutomorphism n) :
    integralMatrix e.symm * integralMatrix e = 1 := by
  simpa using integralMatrix_mul_inverse e.symm

/-- The one-chart identity cocycle on any topological base.

[source] Gross2013
[locator] Definition 1.1, p.5; Definition 2.1(1)-(2), pp.8-9; dual inverse-transpose monodromy discussion in Section 3, p.13.
[relation] derived construction of the lattice-local-system character model
[status] definition; actual construction or checked supporting law.
[scope] This is the regular topological lattice-character component of SYZ. The cocycle permits locally constant nontrivial transitions; no affine atlas, tangent or homology identification, singular fibers, symplectic form, complex structure or instanton correction is assumed or established.
-/
def trivialLatticeCocycle (B : Type*) [TopologicalSpace B] (n : ℕ) :
    LatticeCocycle Unit B n where
  baseSet _ := Set.univ
  isOpen_baseSet _ := isOpen_univ
  indexAt _ := ()
  mem_baseSet_at _ := Set.mem_univ _
  transition _ _ _ := AddEquiv.refl _
  transition_self _ _ _ := rfl
  continuousOn_transition _ _ := continuousOn_const
  transition_comp _ _ _ _ _ := rfl

end Toric.DualLatticeBundleStatements
