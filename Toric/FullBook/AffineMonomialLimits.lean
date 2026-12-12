module

public import Toric.FullBook.ComplexFanPoints

/-! # Actual complex affine monomial limits, including ARBITRARY torus-valued functions -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ConeMorphismStatements
open scoped Topology

namespace Toric.FullBook.AffineMonomialLimits

variable {n : ℕ} (C : Cone n)

/-- [source] CLS2011 [locator] ORIGINAL U_sigma complex points inProposition3.2.2/Exercise3.2.2.
[relation] actual original dual-semigroup characters, equivalently native C-algebra evaluations.
[status] definition reuse [scope] arbitrary original cone, not a freely selected affine variety. -/
abbrev Points := SemigroupPoint ℂ (dualSemigroup C)

/-- [source] CLS2011 [locator] ALL original monomial coordinates inExercise3.2.2(a),(b).
[relation] value at each actual original dual-semigroup exponent.
[status] construction [scope] no basis-only or selected-coordinate replacement. -/
def values (p : Points C) : dualSemigroup C → ℂ := fun m => p (Multiplicative.ofAdd m)

/-- [source] CLS2011 [locator] original semigroup character determined by ALL values,Exercise3.2.2(b).
[relation] actual original point is determined by the actual original monomial coordinates.
[status] proved [scope] no finite generation hypothesis needed. -/
theorem values_injective : Function.Injective (values C) := by
  intro p q he
  apply MonoidHom.ext
  intro m
  exact congrFun he m.toAdd

/-- [source] CLS2011 [locator] ordinary complex affine topology inProposition3.2.2/Exercise3.2.2.
[relation] topology induced by ALL original complex monomial values.
[status] construction [scope] finite-generator closed-embedding comparisons are separate conclusions, not an arbitrary topology parameter. -/
@[instance_reducible] def classicalTopology : TopologicalSpace (Points C) :=
  TopologicalSpace.induced (values C) inferInstance

/-- [source] CLS2011 [locator] SAME original affine topology used in3.2.2 and3.2.6.
[relation] literal equality with the already constructed original native fan-chart topology.
[status] proved [scope] no topology equivalence or replacement affine model assumed. -/
theorem topology_fan (fan : FiniteRationalFan n) (σ : ConeIndex fan) :
    classicalTopology σ.val = ComplexFanPoints.affineClassicalTopology fan σ := rfl

/-- [source] CLS2011 [locator] coordinate limits of an actual affine point path,Exercise3.2.2.
[relation] native topological convergence iff convergence of EVERY original monomial to its SAME point value.
[status] proved [scope] any source filter and any point path; no preselected limit values or finite-generator hypothesis. -/
theorem tendsto_iff {A : Type*} (l : Filter A) (f : A → Points C) (p : Points C) :
    Tendsto f l (@nhds _ (classicalTopology C) p) ↔
      ∀ m : dualSemigroup C, Tendsto (fun a => values C (f a) m) l (𝓝 (values C p m)) := by
  rw [classicalTopology, nhds_induced, tendsto_comap_iff]
  exact tendsto_pi_nhds

/-- [source] CLS2011 [locator] punctured complex t->0 inProposition3.2.2/Exercise3.2.2.
[relation] actual ordinary complex neighbourhood filter excluding ZERO.
[status] construction [scope] no arbitrary or trivial limit filter substituted. -/
def atZero : Filter ℂ := 𝓝[≠] (0 : ℂ)

/-- [source] CLS2011 [locator] genuine punctured complex limit in3.2.2.
[relation] the actual complex punctured neighbourhood filter is nontrivial.
[status] proved [scope] prevents vacuous convergence of every path to every point. -/
theorem atZero_neBot : NeBot atZero := by
  change NeBot (𝓝[≠] (0 : ℂ))
  infer_instance

/-- [source] CLS2011 [locator] ARBITRARY f:C-star->T_N inExercise3.2.2.
[relation] canonical auxiliary extension at the OMITTED argument zero, using original torus identity.
[status] construction [scope] all nonzero values are the supplied f; convergence uses atZero, so the auxiliary zero value does not prescribe the limit. -/
def extend (f : ℂˣ → Torus ℂ n) (z : ℂ) : Torus ℂ n := by
  classical
  exact if hz : z = 0 then 1 else f (Units.mk0 z hz)

/-- [source] CLS2011 [locator] original arbitrary torus path inExercise3.2.2.
[relation] EVERY nonzero complex parameter retains the SAME original supplied function value.
[status] proved [scope] no continuity, algebraicity or one-parameter assumption on f. -/
theorem extend_of_ne (f : ℂˣ → Torus ℂ n) (z : ℂ) (hz : z ≠ 0) :
    extend f z = f (Units.mk0 z hz) := by
  simp [extend, hz]

/-- [source] CLS2011 [locator] original torus inclusion inU_sigma,Exercise3.2.2.
[relation] actual restriction of ALL original lattice characters at the supplied torus point.
[status] construction [scope] arbitrary f, same actual original affine semigroup point. -/
def torusPath (f : ℂˣ → Torus ℂ n) (z : ℂ) : Points C :=
  restrictTorus (dualSemigroup C) (extend f z)

/-- [source] CLS2011 [locator] actual T_N action and torus identity,Proposition3.2.2.
[relation] same path is the original torus action on its original identity point.
[status] proved [scope] actual action, not a free parametrization. -/
theorem torusPath_action (f : ℂˣ → Torus ℂ n) (z : ℂ) :
    torusPath C f z = torusAction (dualSemigroup C) (extend f z) 1 := by
  simp [torusPath, torusAction]

/-- [source] CLS2011 [locator] chi^m(f(t)) inExercise3.2.2(a),(b).
[relation] actual original lattice character of the SAME supplied torus path.
[status] construction [scope] all original lattice characters, with punctured-filter convention explicit. -/
def characterPath (f : ℂˣ → Torus ℂ n) (m : Lattice n) (z : ℂ) : ℂ :=
  (character m (extend f z) : ℂ)

/-- [source] CLS2011 [locator] exact monomial evaluations inExercise3.2.2.
[relation] EVERY original affine coordinate equals the SAME original torus character value.
[status] proved [scope] actual original exponent, no coordinate change. -/
@[simp] theorem torusPath_value (f : ℂˣ → Torus ℂ n) (z : ℂ) (m : dualSemigroup C) :
    values C (torusPath C f z) m = characterPath f m.val z := rfl

/-- [source] CLS2011 [locator] limit exists inORIGINAL U_sigma,Exercise3.2.2(a).
[relation] existential native convergence in the actual constructed classical affine topology.
[status] definition [scope] no uninterpreted HasLimit predicate or free affine point as a premise. -/
def HasLimit (f : ℂˣ → Torus ℂ n) : Prop :=
  ∃ p : Points C, Tendsto (torusPath C f) atZero (@nhds _ (classicalTopology C) p)

/-- [source] CLS2011 [locator] EVERY original character limit exists inC,Exercise3.2.2(a).
[relation] literal ALL-exponent native convergence of actual supplied character functions.
[status] definition [scope] individual limit values are existential conclusions, not arbitrary input values. -/
def HasCoordinateLimits (f : ℂˣ → Torus ℂ n) : Prop :=
  ∀ m : dualSemigroup C, ∃ a : ℂ, Tendsto (characterPath f m.val) atZero (𝓝 a)

/-- [source] CLS2011 [locator] FULLExercise3.2.2(b).
[relation] SAME actual semigroup limit point maps EVERY original exponent to its actual complex limit.
[status] proved [scope] arbitrary f and actual limit; no finiteness or continuity of f assumed. -/
theorem limit_values (f : ℂˣ → Torus ℂ n) (p : Points C)
    (hp : Tendsto (torusPath C f) atZero (@nhds _ (classicalTopology C) p)) :
    ∀ m : dualSemigroup C, Tendsto (characterPath f m.val) atZero (𝓝 (values C p m)) :=
  (tendsto_iff C atZero _ p).mp hp

/-- [source] CLS2011 [locator] UNIQUE actual complex affine limit,Exercise3.2.2(b).
[relation] equality of SAME original semigroup points follows from equality of ALL coordinate limits.
[status] proved [scope] actual nontrivial punctured complex filter and native Hausdorff complex topology used. -/
theorem limit_unique (f : ℂˣ → Torus ℂ n) (p q : Points C)
    (hp : Tendsto (torusPath C f) atZero (@nhds _ (classicalTopology C) p))
    (hq : Tendsto (torusPath C f) atZero (@nhds _ (classicalTopology C) q)) : p = q := by
  let := atZero_neBot
  apply values_injective C
  funext m
  exact tendsto_nhds_unique (limit_values C f p hp m) (limit_values C f q hq m)

/-- [source] CLS2011 [locator] finite generating characters hint inExercise3.2.2(a).
[relation] generating-list existence and closed embeddings for EVERY original finite semigroup generating list.
[status] statement; unproved [scope] original complex coordinates/semigroup retained, all existence/embedding results are outputs. -/
def finiteCoordinateStatement : Prop :=
  (∃ (r : ℕ) (u : Fin r → dualSemigroup C), AddSubmonoid.closure (Set.range u) = ⊤) ∧
  ∀ (r : ℕ) (u : Fin r → dualSemigroup C), AddSubmonoid.closure (Set.range u) = ⊤ →
    @Topology.IsClosedEmbedding _ _ (classicalTopology C) inferInstance
      (fun p : Points C => fun i : Fin r => values C p (u i))

/-- [source] CLS2011 [locator] FULLExercise3.2.2(a),(b), required general limit criterion inProposition3.2.2.
[relation] ARBITRARY torus-valued function has a unique actual affine limit iff ALL original character limits exist, with every prescribed value.
[status] statement; unproved [scope] source strong-convex rational-polyhedral hypotheses retained; finite coordinates and actual limit point are conclusions. -/
def originalInputStatement : Prop := StronglyConvex C → RationalPolyhedral C →
  finiteCoordinateStatement C ∧ ∀ f : ℂˣ → Torus ℂ n,
    (HasLimit C f ↔ HasCoordinateLimits C f) ∧
    (HasLimit C f → ∃! p : Points C,
      Tendsto (torusPath C f) atZero (@nhds _ (classicalTopology C) p) ∧
      ∀ m : dualSemigroup C, Tendsto (characterPath f m.val) atZero (𝓝 (values C p m)))

end Toric.FullBook.AffineMonomialLimits
