module

public import Toric.FullBook.ConeLinealityQuotient
public import Toric.FullBook.FanSubdivisions

/-! # Generalized fans and the actual integral quotient by their common lineality

The source definition permits cones containing lines. No strong-convexity
condition is silently added. The empty collection satisfies the three printed
axioms; assertions about its minimal member explicitly require nonemptiness.
The quotient is taken in the ORIGINAL lattice, not in a freely chosen lattice.
-/

@[expose] public noncomputable section

open Toric
open scoped TensorProduct

namespace Toric.FullBook.GeneralizedFans

variable {n : ℕ}

/-- [source] CLS2011 [locator] Definition 6.2.2(a)--(c).
[relation] the actual finite rational cone collection with face closure and common-face intersections.
[status] definition [scope] strong convexity is deliberately absent; the printed axioms allow the empty collection. -/
def IsGeneralizedFan (S : Set (Cone n)) : Prop :=
  S.Finite ∧ (∀ C ∈ S, RationalPolyhedral C) ∧
  (∀ C ∈ S, ∀ F : Cone n, CLS.Chapter01.Cones.IsFace F C → F ∈ S) ∧
  ∀ C ∈ S, ∀ D ∈ S,
    CLS.Chapter01.Cones.IsFace (C ⊓ D) C ∧ CLS.Chapter01.Cones.IsFace (C ⊓ D) D

/-- [source] CLS2011 [locator] paragraph after Definition 6.2.2.
[relation] support is the union of the actual cones.
[status] definition reuse [scope] applies equally to ordinary and generalized fans. -/
abbrev support (S : Set (Cone n)) : Set (RealSpace n) := FanSubdivisions.support S

/-- [source] CLS2011 [locator] completeness after Definition 6.2.2.
[relation] all generalized fan axioms together with support equal to the whole original space.
[status] definition [scope] covering alone does not imply fan incidence. -/
def IsComplete (S : Set (Cone n)) : Prop := IsGeneralizedFan S ∧ support S = Set.univ

/-- [source] CLS2011 [locator] nondegenerate/degenerate after Definition 6.2.2.
[relation] every constituent cone is strongly convex.
[status] definition [scope] the generalized fan axioms are included. -/
def IsNondegenerate (S : Set (Cone n)) : Prop :=
  IsGeneralizedFan S ∧ ∀ C ∈ S, StronglyConvex C

/-- [source] CLS2011 [locator] nondegenerate fans after Definition 6.2.2.
[relation] the printed nondegenerate condition recovers the existing ordinary fan predicate.
[status] proved [scope] only the order of the constituent conjunctions changes. -/
theorem nondegenerate_iff (S : Set (Cone n)) :
    IsNondegenerate S ↔ CLS.Chapter02.NormalFans.IsFan S := by
  constructor
  · rintro ⟨⟨hfin, hrat, hface, hint⟩, hstrong⟩
    exact ⟨hfin, fun C hC => ⟨hrat C hC, hstrong C hC⟩, hface, hint⟩
  · rintro ⟨hfin, hcone, hface, hint⟩
    exact ⟨⟨hfin, fun C hC => (hcone C hC).1, hface, hint⟩,
      fun C hC => (hcone C hC).2⟩

/-- [source] CLS2011 [locator] sigma_0 immediately after Definition 6.2.2.
[relation] the actual intersection in the complete lattice of nonnegative cones.
[status] construction [scope] for the empty collection this is the whole space; minimal-member claims below require nonemptiness. -/
def minimalCone (S : Set (Cone n)) : Cone n := sInf S

/-- [source] CLS2011 [locator] the subspace sigma_0 and Exercise 6.2.1.
[relation] actual real lineality subspace of the intersection cone.
[status] construction [scope] equality of its carrier with the intersection is an output target. -/
abbrev commonLineality (S : Set (Cone n)) := ConeLinealityQuotient.lineality (minimalCone S)

/-- [source] CLS2011 [locator] N/(sigma_0 intersect N) after Definition 6.2.2.
[relation] the quotient by the full kernel of the original lattice realization into the real quotient.
[status] construction reuse [scope] no choice of generators replaces the integral intersection. -/
abbrev QuotientLattice (S : Set (Cone n)) :=
  ConeLinealityQuotient.LatticeQuotient (minimalCone S)

/-- [source] CLS2011 [locator] N_R/sigma_0 after Definition 6.2.2.
[relation] the actual real quotient by common lineality.
[status] construction reuse [scope] compatibility with the integral quotient is retained below. -/
abbrev QuotientSpace (S : Set (Cone n)) := ConeLinealityQuotient.RealQuotient (minimalCone S)

/-- [source] CLS2011 [locator] the integral quotient map pi in Exercise 6.2.1.
[relation] canonical map from every original lattice vector to its quotient class.
[status] construction reuse [scope] not a map supplied as unrelated data. -/
abbrev latticeProjection (S : Set (Cone n)) :=
  ConeLinealityQuotient.latticeProjection (minimalCone S)

/-- [source] CLS2011 [locator] the real quotient map pi_R in Exercise 6.2.1.
[relation] the actual quotient linear map.
[status] construction [scope] uses the same common-lineality submodule as the integral quotient. -/
def realProjection (S : Set (Cone n)) : RealSpace n →ₗ[ℝ] QuotientSpace S :=
  (commonLineality S).mkQ

/-- [source] CLS2011 [locator] (N/(sigma_0 intersect N))_R=N_R/sigma_0.
[relation] canonical realization of actual quotient lattice classes.
[status] construction reuse [scope] injectivity is already proved for the exact kernel quotient. -/
abbrev quotientRealization (S : Set (Cone n)) :=
  ConeLinealityQuotient.realization (minimalCone S)

/-- [source] CLS2011 [locator] quotient-map compatibility after Definition 6.2.2.
[relation] both routes send each original integral vector to its original real quotient class.
[status] proved [scope] no rationality or fan theorem is assumed. -/
theorem realization_projection (S : Set (Cone n)) (u : Lattice n) :
    quotientRealization S (latticeProjection S u) = realProjection S (realize u) := rfl

/-- [source] CLS2011 [locator] sigma/sigma_0 in Exercise 6.2.1.
[relation] actual nonnegative hull of the image of the specified original cone.
[status] construction [scope] equality with the raw image is concluded separately. -/
def quotientCone (S : Set (Cone n)) (C : Cone n) : PointedCone ℝ (QuotientSpace S) :=
  PointedCone.hull ℝ (realProjection S '' (C : Set (RealSpace n)))

/-- [source] CLS2011 [locator] quotient fan in Exercise 6.2.1.
[relation] image cones of ALL original members, in the actual quotient vector space.
[status] construction [scope] no incidence, strong convexity or rationality is assumed. -/
def quotientFan (S : Set (Cone n)) : Set (PointedCone ℝ (QuotientSpace S)) :=
  quotientCone S '' S

/-- [source] CLS2011 [locator] Definition 1.2.5 reused in Exercise 6.2.1.
[relation] actual exposed-face relation in the quotient space using its real linear dual.
[status] definition [scope] works without a coordinate basis or an arbitrary pairing on quotient classes. -/
def QuotientFace (S : Set (Cone n)) (F C : PointedCone ℝ (QuotientSpace S)) : Prop :=
  ∃ f : QuotientSpace S →ₗ[ℝ] ℝ,
    (∀ x ∈ C, 0 ≤ f x) ∧ F = C ⊓ f.ker.restrictScalars (Nonneg ℝ)

/-- [source] CLS2011 [locator] rationality of sigma/sigma_0 in Exercise 6.2.1.
[relation] finite generation by the canonical realizations of actual quotient lattice vectors.
[status] definition [scope] rationality is relative to the original integral quotient. -/
def QuotientRational (S : Set (Cone n)) (C : PointedCone ℝ (QuotientSpace S)) : Prop :=
  ∃ (r : ℕ) (a : Fin r → QuotientLattice S),
    C = PointedCone.hull ℝ (Set.range (fun i => quotientRealization S (a i)))

/-- [source] CLS2011 [locator] quotient fan in Exercise 6.2.1.
[relation] every ordinary fan axiom on the constructed quotient cones, with actual quotient rationality.
[status] definition [scope] the strong-convexity condition quantifies all real quotient points. -/
def QuotientIsFan (S : Set (Cone n)) : Prop :=
  (quotientFan S).Finite ∧
  (∀ C ∈ quotientFan S, QuotientRational S C ∧ ∀ x ∈ C, -x ∈ C → x = 0) ∧
  (∀ C ∈ quotientFan S, ∀ F, QuotientFace S F C → F ∈ quotientFan S) ∧
  ∀ C ∈ quotientFan S, ∀ D ∈ quotientFan S,
    QuotientFace S (C ⊓ D) C ∧ QuotientFace S (C ⊓ D) D

/-- [source] CLS2011 [locator] minimal cone after Definition 6.2.2 and Exercise 6.2.1(a).
[relation] the actual intersection is a member, is exactly a subspace, and detects ordinary fans.
[status] statement; unproved [scope] nonemptiness is explicit because the printed three axioms also admit an empty collection. -/
def minimalStatement (S : Set (Cone n)) : Prop :=
  IsGeneralizedFan S → S.Nonempty →
    minimalCone S ∈ S ∧
    (minimalCone S : Set (RealSpace n)) = (commonLineality S : Set (RealSpace n)) ∧
    (∀ C ∈ S, CLS.Chapter01.Cones.IsFace (minimalCone S) C) ∧
    (CLS.Chapter02.NormalFans.IsFan S ↔ minimalCone S = ⊥)

/-- [source] CLS2011 [locator] Exercise 6.2.1(b),(c).
[relation] exact image and full inverse-image properties for EVERY original cone, and all quotient fan axioms.
[status] statement; unproved [scope] the same integral and real quotient constructions serve the whole collection. -/
def quotientStatement (S : Set (Cone n)) : Prop :=
  IsGeneralizedFan S → S.Nonempty →
    QuotientIsFan S ∧
    (∀ C ∈ S,
      (quotientCone S C : Set (QuotientSpace S)) = realProjection S '' (C : Set (RealSpace n)) ∧
      realProjection S ⁻¹' (quotientCone S C : Set (QuotientSpace S)) = (C : Set (RealSpace n))) ∧
    (support S = Set.univ ↔
      ∀ x : QuotientSpace S, ∃ C ∈ quotientFan S, x ∈ C)

/-- [source] CLS2011 [locator] quotient lattice and real-space identification after Definition 6.2.2.
[relation] actual quotient lattice freeness, rank formula and scalar-extension comparison fixing every original lattice class.
[status] statement; unproved [scope] both rationality and nonempty generalized incidence are original hypotheses; no freely chosen lattice is substituted. -/
def latticeStatement (S : Set (Cone n)) : Prop :=
  IsGeneralizedFan S → S.Nonempty →
    Module.Free ℤ (QuotientLattice S) ∧
    Module.finrank ℤ (QuotientLattice S) + Module.finrank ℝ (commonLineality S) = n ∧
    ∃ e : (ℝ ⊗[ℤ] QuotientLattice S) ≃ₗ[ℝ] QuotientSpace S,
      ∀ u : Lattice n,
        e ((1 : ℝ) ⊗ₜ[ℤ] latticeProjection S u) = quotientRealization S (latticeProjection S u)

end Toric.FullBook.GeneralizedFans
