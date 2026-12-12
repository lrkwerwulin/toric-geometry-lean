module

public import Toric.FullBook.Polyhedra
public import Toric.FullBook.FanSubdivisions
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Generalized fans, support functions, and the actual GKZ cones

The coefficient space, its quotient by linear functions, and the cones
are constructed. The support-function description and the finite system
of slope inequalities are kept separate, with their equality a statement
to prove. No toric variety or semiprojectivity is identified by definition.
-/

@[expose] public noncomputable section
namespace Toric.FullBook.SecondaryFan

open scoped BigOperators Classical
open Toric.CLS.Chapter02.Polytopes

variable {n r : ℕ}

/-- [source] CLS2011 [locator] §6.2; §14.4, generalized fans.
[status] definition [scope] finite rational cones with face and intersection
axioms; cones are allowed to contain a common nonzero linear subspace. -/
structure GeneralizedFan (n : ℕ) where
  cones : Finset (Cone n)
  nonempty : cones.Nonempty
  rational : ∀ C ∈ cones, RationalPolyhedral C
  face_closed : ∀ C ∈ cones, ∀ D : Cone n, D.IsFaceOf C → D ∈ cones
  intersection_face : ∀ C ∈ cones, ∀ D ∈ cones,
    (C ⊓ D).IsFaceOf C ∧ (C ⊓ D).IsFaceOf D

/-- [source] CLS2011 [locator] §14.4, support of a generalized fan.
[status] definition [scope] the actual union of its cones. -/
def support (F : GeneralizedFan n) : Set (RealSpace n) :=
  {x | ∃ C ∈ F.cones, x ∈ C}

/-- [source] CLS2011 [locator] equation (14.4.3), maximal cones.
[status] definition [scope] maximality in the actual finite cone collection. -/
def IsMaximal (F : GeneralizedFan n) (C : Cone n) : Prop :=
  C ∈ F.cones ∧ ∀ D ∈ F.cones, C ≤ D → D = C

/-- [source] CLS2011 [locator] Definition 4.2.11 extended in §14.4.
[status] definition [scope] an actual continuous function on the support,
linear on each cone. Values outside the support are not additional data. -/
structure SupportFunction (F : GeneralizedFan n) where
  value : {x : RealSpace n // x ∈ support F} → ℝ
  continuous : Continuous value
  linear_on : ∀ C (hC : C ∈ F.cones), ∃ m : RealSpace n,
    ∀ x (hx : x ∈ C), value ⟨x, C, hC, hx⟩ = realPairing m x

/-- [source] CLS2011 [locator] §14.4, evaluation of support functions.
[status] definition [scope] zero extension is only a convenience; all
support-function conditions are imposed on the actual support. -/
def SupportFunction.valueAt {F : GeneralizedFan n} (φ : SupportFunction F)
    (x : RealSpace n) : ℝ :=
  if h : x ∈ support F then φ.value ⟨x, h⟩ else 0

/-- [source] CLS2011 [locator] equation (14.4.2), CSF.
[status] definition [scope] the book's inward-normal convention calls
the minimum-of-linear-forms condition convex; it is ConcaveOn in Mathlib. -/
def SupportFunction.IsConvex {F : GeneralizedFan n} (φ : SupportFunction F) : Prop :=
  ConcaveOn ℝ (support F) φ.valueAt

/-- [source] CLS2011 [locator] §14.4, P_a and its virtual facets.
[status] definition [scope] the actual finite system of inward inequalities. -/
def coefficientPolyhedron (ν : Fin r → Lattice n) (a : RealSpace r) : Set (RealSpace n) :=
  {m | ∀ i, -a i ≤ realPairing m (realize (ν i))}

/-- [source] CLS2011 [locator] §14.4, F_i,a.
[status] definition [scope] the face cut out by equality in the i-th inequality. -/
def virtualFacet (ν : Fin r → Lattice n) (a : RealSpace r) (i : Fin r) : Set (RealSpace n) :=
  coefficientPolyhedron ν a ∩ {m | realPairing m (realize (ν i)) = -a i}

/-- [source] CLS2011 [locator] Proposition 14.4.1, the pairs that occur.
[status] definition [scope] literal realization by an integral coefficient
vector, its actual normal fan, and the exact set of empty virtual facets. -/
def IsRealizable (ν : Fin r → Lattice n) (F : GeneralizedFan n)
    (I : Finset (Fin r)) : Prop :=
  ∃ a : Lattice r,
    (coefficientPolyhedron ν (realize a)).Nonempty ∧
    Polyhedra.normalFan (coefficientPolyhedron ν (realize a)) = (F.cones : Set (Cone n)) ∧
    ∀ i, i ∈ I ↔ virtualFacet ν (realize a) i = ∅

/-- [source] CLS2011 [locator] Definition 14.4.2.
[status] definition [scope] the literal support-function model of the lifted GKZ cone. -/
def supportFunctionGKZ (ν : Fin r → Lattice n) (F : GeneralizedFan n)
    (I : Finset (Fin r)) : Set (RealSpace r) :=
  {a | ∃ φ : SupportFunction F, φ.IsConvex ∧
    (∀ i, i ∉ I → φ.valueAt (realize (ν i)) = -a i) ∧
    (∀ i, i ∈ I → -a i ≤ φ.valueAt (realize (ν i)))}

/-- [source] CLS2011 [locator] equation (14.4.3).
[status] definition [scope] every maximal-cone slope satisfies every
inequality, with equality on its non-omitted generators. -/
def SlopeConditions (ν : Fin r → Lattice n) (F : GeneralizedFan n)
    (I : Finset (Fin r)) (a : RealSpace r)
    (m : {C : Cone n // IsMaximal F C} → RealSpace n) : Prop :=
  ∀ C i, -a i ≤ realPairing (m C) (realize (ν i)) ∧
    (realize (ν i) ∈ C.val → i ∉ I → realPairing (m C) (realize (ν i)) = -a i)

/-- [source] CLS2011 [locator] equations (14.4.3)--(14.4.4).
[status] definition [scope] actual cone obtained by projecting the finite
slope constraints. Closure under addition and nonnegative scaling is proved. -/
def liftedGKZCone (ν : Fin r → Lattice n) (F : GeneralizedFan n)
    (I : Finset (Fin r)) : Cone r where
  carrier := {a | ∃ m, SlopeConditions ν F I a m}
  zero_mem' := by
    refine ⟨fun _ => 0, ?_⟩
    intro C i
    simp
  add_mem' := by
    rintro a b ⟨ma, ha⟩ ⟨mb, hb⟩
    refine ⟨fun C => ma C + mb C, ?_⟩
    intro C i
    constructor
    · simpa only [Pi.add_apply, map_add, LinearMap.add_apply, neg_add] using
        add_le_add (ha C i).1 (hb C i).1
    · intro hCi hi
      simpa only [Pi.add_apply, map_add, LinearMap.add_apply, neg_add] using
        congrArg₂ (· + ·) ((ha C i).2 hCi hi) ((hb C i).2 hCi hi)
  smul_mem' := by
    rintro t a ⟨ma, ha⟩
    refine ⟨fun C => (t : ℝ) • ma C, ?_⟩
    intro C i
    constructor
    · simpa only [← Nonneg.coe_smul, Pi.smul_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul, mul_neg, neg_mul] using
        mul_le_mul_of_nonneg_left (ha C i).1 t.property
    · intro hCi hi
      simpa only [← Nonneg.coe_smul, Pi.smul_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul, mul_neg, neg_mul] using
        congrArg ((t : ℝ) * ·) ((ha C i).2 hCi hi)

/-- [source] CLS2011 [locator] equation (14.4.4).
[status] statement [scope] identifies the two explicit models; the
realizability and spanning hypotheses are not silently assumed. -/
def slopeModelStatement (ν : Fin r → Lattice n) (F : GeneralizedFan n)
    (I : Finset (Fin r)) : Prop :=
  Submodule.span ℝ (Set.range (fun i => realize (ν i))) = ⊤ → IsRealizable ν F I →
    (liftedGKZCone ν F I : Set (RealSpace r)) = supportFunctionGKZ ν F I

/-- [source] CLS2011 [locator] Proposition 14.4.3(a).
[status] statement [scope] rational polyhedrality of the constructed coefficient cone. -/
def liftedRationalityStatement (ν : Fin r → Lattice n) (F : GeneralizedFan n)
    (I : Finset (Fin r)) : Prop := RationalPolyhedral (liftedGKZCone ν F I)

/-- [source] CLS2011 [locator] Proposition 14.4.3(b), δ_R.
[status] definition [scope] the actual vector of pairings with the integral ν_i. -/
def linearCoefficientMap (ν : Fin r → Lattice n) : RealSpace n →ₗ[ℝ] RealSpace r where
  toFun m i := realPairing m (realize (ν i))
  map_add' a b := by ext i; simp
  map_smul' t a := by ext i; simp

/-- [source] CLS2011 [locator] Proposition 14.4.3(b).
[status] statement [scope] the actual lineality subspace equals the range
of the explicit pairing map. -/
def linealityStatement (ν : Fin r → Lattice n) (F : GeneralizedFan n)
    (I : Finset (Fin r)) : Prop :=
  Submodule.span ℝ (Set.range (fun i => realize (ν i))) = ⊤ → IsRealizable ν F I →
    (liftedGKZCone ν F I).lineal = LinearMap.range (linearCoefficientMap ν)

/-- [source] CLS2011 [locator] §14.4, passage from R^r to G-hat_R.
[status] definition [scope] actual quotient of coefficient space by the
linear-function subspace, including its canonical quotient map. -/
abbrev ClassSpace (ν : Fin r → Lattice n) :=
  RealSpace r ⧸ LinearMap.range (linearCoefficientMap ν)

def classMap (ν : Fin r → Lattice n) : RealSpace r →ₗ[ℝ] ClassSpace ν :=
  (LinearMap.range (linearCoefficientMap ν)).mkQ

/-- [source] CLS2011 [locator] §14.4, Γ_Sigma,I.
[status] definition [scope] actual linear image of the lifted GKZ cone. -/
def gkzCone (ν : Fin r → Lattice n) (F : GeneralizedFan n) (I : Finset (Fin r)) :
    PointedCone ℝ (ClassSpace ν) :=
  PointedCone.map (classMap ν) (liftedGKZCone ν F I)

/-- [source] CLS2011 [locator] Theorem 14.4.7, secondary fan.
[status] definition [scope] exactly the cones from the realizable pairs,
with no extra arbitrary choice of a fan or a chamber decomposition. -/
def secondaryFan (ν : Fin r → Lattice n) : Set (PointedCone ℝ (ClassSpace ν)) :=
  {C | ∃ (F : GeneralizedFan n) (I : Finset (Fin r)), IsRealizable ν F I ∧ C = gkzCone ν F I}

/-- [source] CLS2011 [locator] Theorem 14.4.7, finite fan clauses.
[status] statement [scope] actual finiteness, strong convexity, faces,
and intersections for the constructed quotient-space cones. -/
def secondaryFanAxiomsStatement (ν : Fin r → Lattice n) : Prop :=
  Submodule.span ℝ (Set.range (fun i => realize (ν i))) = ⊤ →
    (secondaryFan ν).Finite ∧
    (∀ C ∈ secondaryFan ν, ∀ x ∈ C, -x ∈ C → x = 0) ∧
    (∀ C ∈ secondaryFan ν, ∀ D, D.IsFaceOf C → D ∈ secondaryFan ν) ∧
    (∀ C ∈ secondaryFan ν, ∀ D ∈ secondaryFan ν,
      (C ⊓ D).IsFaceOf C ∧ (C ⊓ D).IsFaceOf D)

/-- [source] CLS2011 [locator] §14.3, the coefficient weights β_i.
[status] definition [scope] images of the actual standard coefficient vectors. -/
def weight (ν : Fin r → Lattice n) (i : Fin r) : ClassSpace ν :=
  classMap ν (Pi.single i 1)

/-- [source] CLS2011 [locator] Definition 14.3.13.
[status] definition [scope] avoids every cone spanned by a lower-dimensional
subfamily of the actual weights. This also defines the real extension of genericity. -/
def IsGeneric (ν : Fin r → Lattice n) (χ : ClassSpace ν) : Prop :=
  χ ∈ PointedCone.hull ℝ (Set.range (weight ν)) ∧
    ∀ J : Finset (Fin r),
      Submodule.span ℝ ((weight ν) '' (J : Set (Fin r))) ≠ ⊤ →
      χ ∉ PointedCone.hull ℝ ((weight ν) '' (J : Set (Fin r)))

/-- [source] CLS2011 [locator] Lemma 14.4.6; Theorem 14.4.7(b).
[status] definition [scope] refinement of actual generalized fans;
strong convexity is not imposed on their common linear subspace. -/
def Refines (F G : GeneralizedFan n) : Prop :=
  support F = support G ∧ ∀ C ∈ F.cones, ∃ D ∈ G.cones, C ≤ D

/-- [source] CLS2011 [locator] Theorem 14.4.7(b).
[status] statement [scope] face order reverses fan refinement, with
the source's direction I' subset I retained exactly. -/
def faceOrderStatement (ν : Fin r → Lattice n) (F G : GeneralizedFan n)
    (I J : Finset (Fin r)) : Prop :=
  Submodule.span ℝ (Set.range (fun i => realize (ν i))) = ⊤ →
    IsRealizable ν F I → IsRealizable ν G J →
      ((gkzCone ν G J).IsFaceOf (gkzCone ν F I) ↔ Refines F G ∧ J ⊆ I)

/-- [source] CLS2011 [locator] Proposition 14.4.9(b),(c).
[status] statement [scope] full-dimensional GKZ cone iff the fan is
simplicial and the non-omitted vectors enumerate its distinct rays. -/
def chamberCriterionStatement (ν : Fin r → Lattice n) (F : GeneralizedFan n)
    (I : Finset (Fin r)) : Prop :=
  Submodule.span ℝ (Set.range (fun i => realize (ν i))) = ⊤ → IsRealizable ν F I →
    (Submodule.span ℝ (gkzCone ν F I : Set (ClassSpace ν)) = ⊤ ↔
      (∀ C ∈ F.cones, FanSubdivisions.IsSimplicial C) ∧
      Function.Injective (fun i : {i : Fin r // i ∉ I} => ConeFaceStatements.rayOf (ν i.val)) ∧
      Set.range (fun i : {i : Fin r // i ∉ I} => ConeFaceStatements.rayOf (ν i.val)) =
        {C | C ∈ F.cones ∧ ConeFaceStatements.coneDimension C = 1})

/-- [source] CLS2011 [locator] §15.1, geometric configurations.
[status] definition [scope] nonzero vectors generating pairwise distinct rays. -/
def IsGeometric (ν : Fin r → Lattice n) : Prop :=
  (∀ i, ν i ≠ 0) ∧ Function.Injective (fun i => ConeFaceStatements.rayOf (ν i))

/-- [source] CLS2011 [locator] §15.1, primitive geometric configurations.
[status] definition [scope] primitivity is with respect to the actual integral lattice. -/
def IsPrimitiveGeometric (ν : Fin r → Lattice n) : Prop :=
  IsGeometric ν ∧ ∀ i, ConeFaceStatements.PrimitiveLatticeVector (ν i)

/-- [source] CLS2011 [locator] Proposition 15.1.6.
[status] statement [scope] existence of a full-dimensional cone from a
realizable pair with no empty virtual facets. -/
def emptyOmissionChamberStatement (ν : Fin r → Lattice n) : Prop :=
  Submodule.span ℝ (Set.range (fun i => realize (ν i))) = ⊤ →
    ((∃ F : GeneralizedFan n, IsRealizable ν F ∅ ∧
      Submodule.span ℝ (gkzCone ν F ∅ : Set (ClassSpace ν)) = ⊤) ↔ IsGeometric ν)

/-- [source] CLS2011 [locator] Theorem 14.4.7, support clause.
[status] statement [scope] the actual union equals the nonnegative cone of weights. -/
def secondarySupportStatement (ν : Fin r → Lattice n) : Prop :=
  Submodule.span ℝ (Set.range (fun i => realize (ν i))) = ⊤ →
    {x | ∃ C ∈ secondaryFan ν, x ∈ C} =
      (PointedCone.hull ℝ (Set.range (weight ν)) : Set (ClassSpace ν))

/-- [source] CLS2011 [locator] §15.1, Mov_GKZ.
[status] definition [scope] union of the actual GKZ cones with no empty virtual facets. -/
def movingLocus (ν : Fin r → Lattice n) : Set (ClassSpace ν) :=
  {x | ∃ F : GeneralizedFan n, IsRealizable ν F ∅ ∧ x ∈ gkzCone ν F ∅}

/-- [source] CLS2011 [locator] Proposition 15.2.4.
[status] definition [scope] intersection of the cones omitting one actual weight at a time. -/
def movingIntersection (ν : Fin r → Lattice n) : PointedCone ℝ (ClassSpace ν) :=
  ⨅ i : Fin r, PointedCone.hull ℝ ((weight ν) '' {j | j ≠ i})

/-- [source] CLS2011 [locator] Proposition 15.2.4.
[status] statement [scope] equality with the independently defined
GKZ union, rather than defining that union to be the desired intersection. -/
def movingIntersectionStatement (ν : Fin r → Lattice n) : Prop :=
  Submodule.span ℝ (Set.range (fun i => realize (ν i))) = ⊤ →
    movingLocus ν = (movingIntersection ν : Set (ClassSpace ν))

end Toric.FullBook.SecondaryFan
