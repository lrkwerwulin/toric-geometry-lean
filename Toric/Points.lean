module
public import Toric.Torus
public import Toric.Cone

/-!
# Points and torus action (§§1.2–1.3)

Points are unital semigroup homomorphisms into the multiplicative monoid
of the ground ring. The monoid algebra universal property identifies
these with algebra homomorphisms. The action is multiplication by the
restricted torus character.
-/

@[expose] public noncomputable section

namespace Toric

variable {k M N P : Type*} [CommRing k]
variable [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]

abbrev SemigroupPoint (k M : Type*) [CommRing k] [AddCommMonoid M] :=
  Multiplicative M →* k

def pointEquiv : SemigroupPoint k M ≃ (AddMonoidAlgebra k M →ₐ[k] k) :=
  AddMonoidAlgebra.lift k k M

@[simp] theorem pointEquiv_chi (p : SemigroupPoint k M) (m : M) :
    pointEquiv p (chi m) = p (Multiplicative.ofAdd m) := by
  simp [pointEquiv, chi]

def mapPoint (f : M →+ N) (p : SemigroupPoint k N) : SemigroupPoint k M :=
  p.comp f.toMultiplicative

@[simp] theorem mapPoint_apply (f : M →+ N) (p : SemigroupPoint k N) (m : M) :
    mapPoint f p (.ofAdd m) = p (.ofAdd (f m)) := rfl

@[simp] theorem mapPoint_id (p : SemigroupPoint k M) : mapPoint (AddMonoidHom.id M) p = p := rfl

theorem mapPoint_comp (f : M →+ N) (g : N →+ P) (p : SemigroupPoint k P) :
    mapPoint (g.comp f) p = mapPoint f (mapPoint g p) := rfl

theorem pointEquiv_mapPoint (f : M →+ N) (p : SemigroupPoint k N) :
    pointEquiv (mapPoint f p) = (pointEquiv p).comp (algebraMapOf f) := by
  apply AddMonoidAlgebra.algHom_ext
  · intro m
    change pointEquiv (mapPoint f p) (chi m) = pointEquiv p (algebraMapOf f (chi m))
    simp
  · ext

variable {n : ℕ} (S : AddSubmonoid (Lattice n))

def restrictTorus (t : Torus k n) : SemigroupPoint k S :=
  (torusEvaluation t).comp S.subtype.toMultiplicative

def torusAction (t : Torus k n) (p : SemigroupPoint k S) : SemigroupPoint k S :=
  restrictTorus S t * p

@[simp] theorem torusAction_apply (t : Torus k n) (p : SemigroupPoint k S) (m : S) :
    torusAction S t p (.ofAdd m) = (character (m : Lattice n) t : k) * p (.ofAdd m) := rfl

@[simp] theorem torusAction_one (p : SemigroupPoint k S) : torusAction S 1 p = p := by
  apply MonoidHom.ext
  intro m
  change (character (k := k) (m.toAdd : Lattice n) 1 : k) * p m = p m
  simp

theorem torusAction_mul (t u : Torus k n) (p : SemigroupPoint k S) :
    torusAction S (t * u) p = torusAction S t (torusAction S u p) := by
  apply MonoidHom.ext
  intro m
  change (character (m.toAdd : Lattice n) (t * u) : k) * p m =
    (character (m.toAdd : Lattice n) t : k) *
      ((character (m.toAdd : Lattice n) u : k) * p m)
  simp only [map_mul, Units.val_mul, mul_assoc]

/-- The distinguished point exists when zero has no nontrivial additive decomposition. -/
def distinguishedPoint (hS : ∀ x y : S, x + y = 0 → x = 0 ∧ y = 0) :
    SemigroupPoint k S where
  toFun m := if m.toAdd = 0 then 1 else 0
  map_one' := by simp
  map_mul' x y := by
    change (if x.toAdd + y.toAdd = 0 then (1 : k) else 0) = _
    by_cases hx : x.toAdd = 0 <;> by_cases hy : y.toAdd = 0
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
    · have hxy : x.toAdd + y.toAdd ≠ 0 := fun h => hx (hS _ _ h).1
      simp [hx, hy, hxy]

theorem distinguishedPoint_fixed (hS : ∀ x y : S, x + y = 0 → x = 0 ∧ y = 0)
    (t : Torus k n) : torusAction S t (distinguishedPoint S hS) = distinguishedPoint S hS := by
  ext m
  change (character (m : Lattice n) t : k) *
    (if m = 0 then 1 else 0) = (if m = 0 then 1 else 0)
  by_cases hm : m = 0
  · simp [hm]
  · simp [hm]

theorem stronglyConvex_no_nontrivial_sum {C : Cone n} (hC : StronglyConvex C)
    (x y : latticePoints C) (hxy : x + y = 0) : x = 0 ∧ y = 0 := by
  have hsum : (x : Lattice n) + (y : Lattice n) = 0 := congrArg Subtype.val hxy
  have hneg : realize (y : Lattice n) = -realize (x : Lattice n) := by
    rw [eq_neg_of_add_eq_zero_right hsum, map_neg]
  have hx : realize (x : Lattice n) = 0 :=
    hC _ x.property (hneg ▸ y.property)
  have hx0 : (x : Lattice n) = 0 := realize_injective (by simpa using hx)
  have hy0 : (y : Lattice n) = 0 := by simpa [hx0] using hsum
  exact ⟨Subtype.ext hx0, Subtype.ext hy0⟩

end Toric
