module
public import Toric.CartierDivisorStatements

/-!
# Open-cover presentations of the constructed Cartier-divisor group

This module connects actual nonzero rational local equations on an open cover
to the locally representable quotient-germ model. The cover, overlap-unit
condition, assembly and independence proofs are explicit. No identification
with a separately implemented quotient sheaf is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Toric.CartierPresentationStatements

open CartierDivisorStatements

universe u v w
variable (X : Scheme.{u}) [IsIntegral X]

/-- A Cartier-divisor presentation by rational equations on an actual open cover.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual object, local data or map.
[scope] The compatibility condition is membership in the image of actual stalk units; it does not assume local freeness or Cartier-to-Weil compatibility.
-/
structure CartierPresentation (ι : Type v) where
  opens : ι → X.Opens
  equation : ι → X.functionFieldˣ
  covers : ∀ x : X, ∃ i, x ∈ opens i
  overlap : ∀ (i j : ι) (x : X), x ∈ opens i → x ∈ opens j →
    equation i / equation j ∈ stalkUnitSubgroup X x

/-- A chosen member of the specified open cover containing a point.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual object, local data or map.
[scope] Choice extracts an existing cover witness and adds no existence assumption.
-/
def coverIndex {ι : Type v} (P : CartierPresentation X ι) (x : X) : ι :=
  Classical.choose (P.covers x)

/-- The chosen cover member contains the point.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] proved; well-definedness or comparison for the constructed objects.
[scope] A direct well-definedness property of the cover choice.
-/
theorem mem_coverIndex {ι : Type v} (P : CartierPresentation X ι) (x : X) :
    x ∈ P.opens (coverIndex X P x) := Classical.choose_spec (P.covers x)

/-- The Cartier germ obtained from one of the supplied local equations.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual object, local data or map.
[scope] Independence of the selected cover member is proved next.
-/
def presentationGerm {ι : Type v} (P : CartierPresentation X ι) (x : X) : CartierGerm X x :=
  quotientGerm X x (P.equation (coverIndex X P x))

/-- Every cover member gives the same quotient germ at a point of that member.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] proved; well-definedness or comparison for the constructed objects.
[scope] The proof uses the actual overlap-unit condition and the quotient-group equality criterion.
-/
theorem presentationGerm_eq {ι : Type v} (P : CartierPresentation X ι)
    (i : ι) (x : X) (hx : x ∈ P.opens i) :
    presentationGerm X P x = quotientGerm X x (P.equation i) := by
  exact QuotientGroup.eq_iff_div_mem.mpr
    (P.overlap (coverIndex X P x) i x (mem_coverIndex X P x) hx)

/-- The actual Cartier divisor assembled from an open-cover presentation.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual object, local data or map.
[scope] Local representability is proved from the specified equations; assembly introduces no axiom.
-/
def fromPresentation {ι : Type v} (P : CartierPresentation X ι) : CartierDivisor X :=
  Additive.ofMul ⟨presentationGerm X P, by
    intro x
    let i := coverIndex X P x
    refine ⟨P.opens i, mem_coverIndex X P x, P.equation i, ?_⟩
    intro y hy
    exact (presentationGerm_eq X P i y hy).symm⟩

/-- Each original local equation represents the assembled divisor on its own open set.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] proved; well-definedness or comparison for the constructed objects.
[scope] This is the essential local compatibility of the assembly map.
-/
theorem fromPresentation_represents {ι : Type v} (P : CartierPresentation X ι) (i : ι) :
    RepresentsOn X (fromPresentation X P) (P.opens i) (P.equation i) := by
  intro x hx
  exact (presentationGerm_eq X P i x hx).symm

/-- An actual point-indexed open-cover presentation of any constructed Cartier divisor.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual object, local data or map.
[scope] The data comes from its defining local rationality, and overlap compatibility is proved.
-/
def presentationOfDivisor (D : CartierDivisor X) : CartierPresentation X X where
  opens x := (localEquationAt X D x).neighborhood
  equation x := (localEquationAt X D x).equation
  covers x := ⟨x, (localEquationAt X D x).mem⟩
  overlap i j x hxi hxj := by
    apply QuotientGroup.eq_iff_div_mem.mp
    exact ((localEquationAt X D i).represents x hxi).trans
      ((localEquationAt X D j).represents x hxj).symm

/-- Presenting and reassembling a divisor returns that divisor.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] proved; well-definedness or comparison for the constructed objects.
[scope] Equality is proved in the actual constructed additive subgroup, not merely stated.
-/
theorem fromPresentationOfDivisor (D : CartierDivisor X) :
    fromPresentation X (presentationOfDivisor X D) = D := by
  apply Subtype.ext
  funext x
  change presentationGerm X (presentationOfDivisor X D) x = cartierGerm X D x
  rw [presentationGerm_eq X (presentationOfDivisor X D) x x (localEquationAt X D x).mem]
  exact (localEquationAt X D x).represents x (localEquationAt X D x).mem

/-- Two presentations describe the same divisor when all intersecting local equations differ by a local unit.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual object, local data or map.
[scope] This compares possibly different covers; no common index set or chosen refinement is required.
-/
def SameDivisor {ι : Type v} {κ : Type w}
    (P : CartierPresentation X ι) (Q : CartierPresentation X κ) : Prop :=
  ∀ (i : ι) (j : κ) (x : X), x ∈ P.opens i → x ∈ Q.opens j →
    P.equation i / Q.equation j ∈ stalkUnitSubgroup X x

/-- The overlap-unit relation exactly characterizes equality of assembled Cartier divisors.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] proved; well-definedness or comparison for the constructed objects.
[scope] Proves independence of covers and equations within the constructed stalkwise model.
-/
theorem sameDivisor_iff {ι : Type v} {κ : Type w}
    (P : CartierPresentation X ι) (Q : CartierPresentation X κ) :
    SameDivisor X P Q ↔ fromPresentation X P = fromPresentation X Q := by
  constructor
  · intro h
    apply Subtype.ext
    funext x
    exact QuotientGroup.eq_iff_div_mem.mpr
      (h (coverIndex X P x) (coverIndex X Q x) x
        (mem_coverIndex X P x) (mem_coverIndex X Q x))
  · intro h i j x hxi hxj
    apply QuotientGroup.eq_iff_div_mem.mp
    have hP := fromPresentation_represents X P i x hxi
    have hQ := fromPresentation_represents X Q j x hxj
    rw [h] at hP
    exact hP.trans hQ.symm

/-- Restriction of an equation presentation to an actual covering refinement.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] definition; actual object, local data or map.
[scope] The refined opens and covering witness are supplied; the equations and overlap law are inherited.
-/
def coverRestriction {ι : Type v} {κ : Type w} (P : CartierPresentation X ι)
    (r : κ → ι) (V : κ → X.Opens) (hV : ∀ j, V j ≤ P.opens (r j))
    (hc : ∀ x : X, ∃ j, x ∈ V j) : CartierPresentation X κ where
  opens := V
  equation j := P.equation (r j)
  covers := hc
  overlap i j x hxi hxj := P.overlap (r i) (r j) x (hV i hxi) (hV j hxj)

/-- Refining an equation cover leaves the represented Cartier divisor unchanged.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] proved; well-definedness or comparison for the constructed objects.
[scope] This proof verifies cover-refinement invariance without a sheafification comparison.
-/
theorem fromCoverRestriction {ι : Type v} {κ : Type w} (P : CartierPresentation X ι)
    (r : κ → ι) (V : κ → X.Opens) (hV : ∀ j, V j ≤ P.opens (r j))
    (hc : ∀ x : X, ∃ j, x ∈ V j) :
    fromPresentation X (coverRestriction X P r V hV hc) = fromPresentation X P := by
  apply (sameDivisor_iff X _ P).mp
  intro i j x hxi hxj
  exact P.overlap (r i) j x (hV i hxi) hxj

/-- An equation presentation is effective exactly when all its local equations are regular.

[source] Stacks02AR
[locator] Definition 111.49.1(6)-(7), tag 02AR.
[relation] derived
[source] Stacks01X5
[locator] Lemma 31.26.3, tag 01X5.
[relation] integral-scheme function-field specialization
[status] statement; target proposition defined, no proof supplied.
[scope] Relates the independently defined effectivity predicate to all equations on this cover.
-/
def presentationEffectiveStatement {ι : Type v} (P : CartierPresentation X ι) : Prop :=
  IsEffectiveCartier X (fromPresentation X P) ↔
    ∀ i, RegularOn X (P.opens i) (P.equation i : X.functionField)

end Toric.CartierPresentationStatements
