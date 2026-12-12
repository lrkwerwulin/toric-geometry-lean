module
public import Toric.DualGordan
public import Toric.Presentation
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Affine schemes from semigroups and cones (§§1.1–1.2)

These are actual mathlib schemes, not a new stand-in for `Spec`.
The semigroup model is integral and of finite type over the ground field.
`coneScheme` is `Spec k[σ∨ ∩ M]`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Toric

universe u
variable (k : Type u) [CommRing k] {n r s : ℕ}

abbrev AffineSemigroup.toScheme (S : AffineSemigroup n) : Scheme :=
  Spec (CommRingCat.of (S.Algebra k))

instance (S : AffineSemigroup n) : IsAffine (S.toScheme k) :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (S.Algebra k))))

instance [IsDomain k] (S : AffineSemigroup n) : AlgebraicGeometry.IsIntegral (S.toScheme k) :=
  inferInstanceAs (AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of (S.Algebra k))))

def AffineSemigroup.structureMap (S : AffineSemigroup n) :
    S.toScheme k ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (S.Algebra k)))

instance (S : AffineSemigroup n) : LocallyOfFiniteType (S.structureMap k) := by
  apply HasRingHomProperty.Spec_iff.mpr
  exact RingHom.finiteType_algebraMap.mpr inferInstance

instance (S : AffineSemigroup n) : QuasiCompact (S.structureMap k) := by
  infer_instance

def toricSchemeMap {S : AffineSemigroup n} {T : AffineSemigroup r} (f : S →+ T) :
    T.toScheme k ⟶ S.toScheme k :=
  Spec.map (CommRingCat.ofHom (algebraMapOf (k := k) f).toRingHom)

@[simp] theorem toricSchemeMap_id (S : AffineSemigroup n) :
    toricSchemeMap k (AddMonoidHom.id S) = 𝟙 (S.toScheme k) := by
  simp [toricSchemeMap]

theorem toricSchemeMap_comp {S : AffineSemigroup n} {T : AffineSemigroup r}
    {U : AffineSemigroup s} (f : S →+ T) (g : T →+ U) :
    toricSchemeMap k (g.comp f) = toricSchemeMap k g ≫ toricSchemeMap k f := by
  unfold toricSchemeMap
  rw [← Spec.map_comp]
  congr 1
  exact congrArg (fun f => CommRingCat.ofHom f.toRingHom)
    (algebraMapOf_comp (k := k) f g)

def coneScheme {C : Cone n} (hC : RationalPolyhedral C) : Scheme :=
  hC.dualAffineSemigroup.toScheme k

instance {C : Cone n} (hC : RationalPolyhedral C) [IsDomain k] :
    AlgebraicGeometry.IsIntegral (coneScheme k hC) := inferInstanceAs
      (AlgebraicGeometry.IsIntegral (hC.dualAffineSemigroup.toScheme k))

theorem cone_semigroup_saturated (C : Cone n) : IsSaturated (latticePoints (dualCone C)) :=
  latticePoints_saturated _

end Toric
