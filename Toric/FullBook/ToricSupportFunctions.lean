module

public import Toric.PolytopeSupportStatements
public import Toric.CoefficientClassDefs

/-!
# CLS 4.2.8--4.2.12: actual groups of Cartier coefficients and support functions

Real support functions are piecewise linear functions on the actual fan support.
Integrality is the book's integer-value condition, rather than an assumed choice
of integral slopes. The equivalence with integral local equations is a target.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric Toric.FanoMirrorStatements Toric.PolytopeSupportStatements

namespace Toric.FullBook.ToricSupportFunctions

variable {n : ℕ} (fan : FiniteRationalFan n)

/-- [source] CLS2011 [locator] Definition 4.2.11(a).
[relation] the actual real vector space of functions linear on each cone of the fan.
[status] construction [scope] each linear piece is an actual ambient real linear form, restricted to its cone. -/
def supportFunctions : Submodule ℝ (fanSupport fan → ℝ) where
  carrier := {f | ∀ C ∈ fan.cones, ∃ m : RealSpace n,
    ∀ x : fanSupport fan, x.val ∈ C → f x = realPairing m x.val}
  zero_mem' := by
    intro C hC
    exact ⟨0,fun _ _ => by simp⟩
  add_mem' := by
    intro f g hf hg C hC
    obtain ⟨m,hm⟩ := hf C hC
    obtain ⟨l,hl⟩ := hg C hC
    refine ⟨m+l,?_⟩
    intro x hx
    change f x + g x = _
    simp [hm x hx,hl x hx]
  smul_mem' := by
    intro a f hf C hC
    obtain ⟨m,hm⟩ := hf C hC
    refine ⟨a • m,?_⟩
    intro x hx
    change a • f x = _
    simp [hm x hx]

/-- [source] CLS2011 [locator] Definition 4.2.11(b).
[relation] the actual additive subgroup of support functions taking integer values on support lattice points.
[status] construction [scope] no integral local linear forms are built into this definition. -/
def integralFunctions : AddSubgroup (supportFunctions fan) where
  carrier := {f | ∀ m : Lattice n, ∀ hm : realize m ∈ fanSupport fan,
    ∃ z : ℤ, f.val ⟨realize m,hm⟩ = z}
  zero_mem' := by intro m hm; exact ⟨0,by change (0 : ℝ) = ((0 : ℤ) : ℝ); simp⟩
  add_mem' := by
    intro f g hf hg m hm
    obtain ⟨a,ha⟩ := hf m hm
    obtain ⟨b,hb⟩ := hg m hm
    refine ⟨a+b,?_⟩
    change f.val ⟨realize m,hm⟩ + g.val ⟨realize m,hm⟩ = ((a+b : ℤ) : ℝ)
    rw [ha,hb,Int.cast_add]
  neg_mem' := by
    intro f hf m hm
    obtain ⟨a,ha⟩ := hf m hm
    refine ⟨-a,?_⟩
    change -f.val ⟨realize m,hm⟩ = ((-a : ℤ) : ℝ)
    rw [ha,Int.cast_neg]

/-- [source] CLS2011 [locator] linear support functions in equation (4.2.10).
[relation] an actual ambient real linear form gives a support function.
[status] construction [scope] the same form is used on every cone. -/
def linearSupport (m : RealSpace n) : supportFunctions fan :=
  ⟨fun x => realPairing m x.val,fun _ _ => ⟨m,fun _ _ => rfl⟩⟩

/-- [source] CLS2011 [locator] integral linear support functions in equation (4.2.10).
[relation] the integer lattice pairing yields an actual integer-valued support function.
[status] construction [scope] integrality is proved at each support lattice point. -/
def integralLinearSupport (m : Lattice n) : integralFunctions fan :=
  ⟨linearSupport fan (realize m),fun l hl => ⟨pairing m l,by
    change realPairing (realize m) (realize l) = (pairing m l : ℝ)
    simp [realPairing,realize,pairing]⟩⟩

/-- [source] CLS2011 [locator] equation (4.2.10).
[relation] the character m maps to the support function -pairing(m,-).
[status] construction [scope] the minus sign agrees with the principal-divisor convention. -/
def principalSupportMap : Lattice n →+ integralFunctions fan where
  toFun m := integralLinearSupport fan (-m)
  map_zero' := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    simp [integralLinearSupport,linearSupport,realize,realPairing]
  map_add' m l := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    simp [integralLinearSupport,linearSupport,realize,realPairing,Pi.add_apply,Pi.neg_apply,
      add_mul,Finset.sum_add_distrib]
    exact add_comm _ _

/-- [source] CLS2011 [locator] support-function form of equation (4.2.10).
[relation] the actual quotient by integral globally linear support functions.
[status] construction [scope] identification with the geometric Picard group is a separate target. -/
abbrev SupportClassGroup := integralFunctions fan ⧸ (principalSupportMap fan).range

/-- [source] CLS2011 [locator] Theorem 4.2.8(c).
[relation] the actual subgroup of invariant coefficient tuples admitting integral local equations.
[status] construction [scope] this is the combinatorial side of the Cartier criterion, not an assumed definition of geometric Cartierness. -/
def cartierCoefficients (R : RayEnumeration fan) : AddSubgroup (DivisorCoefficients R) where
  carrier := {a | HasIntegralLocalEquations fan R a}
  zero_mem' := by
    intro C hC
    refine ⟨0,?_⟩
    intro i hi
    simp [pairing]
  add_mem' := by
    intro a b ha hb C hC
    obtain ⟨m,hm⟩ := ha C hC
    obtain ⟨l,hl⟩ := hb C hC
    refine ⟨m+l,?_⟩
    intro i hi
    change pairing (m+l) (R.vector i) = -(a i+b i)
    calc
      _ = pairing m (R.vector i) + pairing l (R.vector i) := by
        simp [pairing,add_mul,Finset.sum_add_distrib]
      _ = _ := by rw [hm i hi,hl i hi]; omega
  neg_mem' := by
    intro a ha C hC
    obtain ⟨m,hm⟩ := ha C hC
    refine ⟨-m,?_⟩
    intro i hi
    change pairing (-m) (R.vector i) = -(-a i)
    calc
      _ = -pairing m (R.vector i) := by simp [pairing,Finset.sum_neg_distrib]
      _ = _ := by rw [hm i hi]

/-- [source] CLS2011 [locator] Theorem 4.2.1, first map.
[relation] principal character coefficients lie in the constructed Cartier coefficient subgroup.
[status] construction [scope] the local linear equation for div(chi^m) is -m. -/
def principalCartierMap (R : RayEnumeration fan) : Lattice n →+ cartierCoefficients fan R where
  toFun m := ⟨Toric.ToricClassStatements.principalCoefficientHom R m,by
    intro C hC
    refine ⟨-m,?_⟩
    intro i hi
    simp [Toric.ToricClassStatements.principalCoefficientHom,principalCoefficients,pairing,
      Finset.sum_neg_distrib]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' m l := Subtype.ext (map_add _ m l)

/-- [source] CLS2011 [locator] Theorem 4.2.1, quotient of invariant Cartier coefficients.
[relation] the actual combinatorial quotient by principal character coefficients.
[status] construction [scope] the geometric Picard comparison has not been assumed. -/
abbrev CartierCoefficientClass (R : RayEnumeration fan) :=
  cartierCoefficients fan R ⧸ (principalCartierMap fan R).range

/-- [source] CLS2011 [locator] integral local slopes in the proof of Theorem 4.2.12(c).
[relation] integer values on lattice points imply existence of integral local linear forms.
[status] statement; unproved [scope] this is the lattice-extension step, not hidden in integralFunctions. -/
def integralLocalFormStatement (f : integralFunctions fan) : Prop :=
  ∀ C ∈ fan.cones, ∃ m : Lattice n, ∀ x : fanSupport fan,
    x.val ∈ C → f.val.val x = realPairing (realize m) x.val

/-- [source] CLS2011 [locator] Theorem 4.2.12(a)--(c).
[relation] the actual Cartier coefficient group is identified with integer-valued support functions using the prescribed local data and ray coefficients.
[status] statement; unproved [scope] the isomorphism must agree with every choice of local equations; the negative coefficient sign is explicit. -/
def coefficientSupportComparisonStatement (R : RayEnumeration fan) : Prop :=
  ∃ e : cartierCoefficients fan R ≃+ integralFunctions fan,
    (∀ (a : cartierCoefficients fan R) (d : LocalCartierData fan R a.val)
      (x : fanSupport fan), (e a).val.val x = chosenSupportFunction d x) ∧
    (∀ (a : cartierCoefficients fan R) (i : Fin R.count)
      (hi : realize (R.vector i) ∈ fanSupport fan),
      (e a).val.val ⟨realize (R.vector i),hi⟩ = -(a.val i : ℝ))

/-- [source] CLS2011 [locator] support functions in Definition 4.2.11 and Theorem 4.2.12.
[relation] the actual piecewise linear functions are continuous on the finite fan support.
[status] statement; unproved [scope] continuity is not inserted into the defining predicate. -/
def continuityStatement (f : supportFunctions fan) : Prop := Continuous f.val

/-- [source] CLS2011 [locator] Proposition 4.2.5 in the support-function quotient model.
[relation] the quotient is free abelian when the fan has a full-dimensional cone.
[status] statement; unproved [scope] identifying this quotient with the geometric Picard group remains separate. -/
def freeSupportClassStatement : Prop :=
  (∃ C ∈ fan.cones, Toric.ConeFaceStatements.coneDimension C = n) →
    Module.Free ℤ (SupportClassGroup fan)

end Toric.FullBook.ToricSupportFunctions
