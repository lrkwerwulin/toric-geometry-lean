module

public import Toric.FullBook.AmpleToricPairs

/-! # The SPECIFIED forward/backward maps and actual equivalence in6.2.1

The forward choice is restricted to native canonical normal-fan/minimum
presentations. The backward map is the actual original ray-inequality
polyhedron, with no representative choice. Existence/fullness/inverse proofs
are CONCLUSIONS of the main statement, not supplied mathematical inputs.
-/

@[expose] public noncomputable section

open Toric
open Toric.PolytopeSupportStatements

namespace Toric.FullBook.PolytopeAmpleCorrespondence

open AmpleToricPairs

variable (n : ℕ)

/-- [source] CLS2011 [locator] P to (X_P,D_P) in Theorem6.2.1.
[relation] choose ONLY an ACTUAL native canonical original normal-fan/minimum ample presentation of the given original polytope.
[status] conditional construction [scope] the named canonical-existence proof is a conclusion in bijectionStatement; no arbitrary pair-valued function is supplied. -/
def canonicalPresentation (hc : canonicalExistenceStatement n) (P : FullPolytopes n) : Presentation n :=
  Classical.choose (hc P)

/-- [source] CLS2011 [locator] the ACTUAL canonical pair assigned to P in6.2.1.
[relation] the constructed presentation has EXACT original normal fan and EVERY specified original minimum coefficient.
[status] proved conditional construction law [scope] no inverse identity or canonical-existence theorem is claimed proved. -/
theorem canonicalPresentation_spec (hc : canonicalExistenceStatement n) (P : FullPolytopes n) :
    IsCanonical (canonicalPresentation n hc P) P := Classical.choose_spec (hc P)

/-- [source] CLS2011 [locator] the specified forward map in Theorem6.2.1.
[relation] quotient class of the ACTUAL canonical native normal-fan/minimum pair presentation.
[status] conditional construction [scope] retains the original fan and divisor coefficients; quotient forgets only technical presentations. -/
def forward (hc : canonicalExistenceStatement n) (P : FullPolytopes n) : Pairs n :=
  pairClass (canonicalPresentation n hc P)

/-- [source] CLS2011 [locator] X_P is the ORIGINAL normal-fan variety in6.2.1.
[relation] the constructed forward image retains EXACTLY the ORIGINAL normal fan of P.
[status] proved conditional construction law [scope] equality of original cone collections, not only arbitrary scheme isomorphism or dimension. -/
theorem forward_fan (hc : canonicalExistenceStatement n) (P : FullPolytopes n) :
    (pairKey n (forward n hc P)).1 = CLS.Chapter02.NormalFans.normalFan P.val :=
  (canonicalPresentation_spec n hc P).1

/-- [source] CLS2011 [locator] the specified backward map (X_Sigma,D) to P_D in6.2.1.
[relation] the ACTUAL original presentation-independent half-space polyhedron, packaged with its named lattice/full-dimensionality proof.
[status] conditional construction [scope] the fullness proof is a conclusion in bijectionStatement; it does not choose or replace the underlying set. -/
def backward (hf : fullPolytopeStatement n) (q : Pairs n) : FullPolytopes n :=
  ⟨pairPolytope n q, hf q⟩

/-- [source] CLS2011 [locator] the ACTUAL source map to P_D in6.2.1.
[relation] the backward map's underlying set is EXACTLY the original ray-inequality polyhedron.
[status] proved [scope] no choice of an isomorphic or translated polytope. -/
@[simp] theorem backward_val (hf : fullPolytopeStatement n) (q : Pairs n) :
    (backward n hf q).val = pairPolytope n q := rfl

/-- [source] CLS2011 [locator] the unambiguous backward map in6.2.1.
[relation] EVERY choice of fullness proof gives the SAME actual subtype polytope, not just isomorphic data.
[status] proved [scope] the underlying mathematical set is fixed independently of all proof witnesses. -/
theorem backward_proof_independent (h₁ h₂ : fullPolytopeStatement n) (q : Pairs n) :
    backward n h₁ q = backward n h₂ q := by
  apply Subtype.ext
  rfl

/-- [source] CLS2011 [locator] the canonical forward map in6.2.1.
[relation] EVERY two native canonical-existence witnesses give the SAME original pair class at EVERY original polytope.
[status] statement; unproved [scope] independence is required without quotienting translations, principal coefficients or lattice automorphisms. -/
def canonicalChoiceIndependenceStatement : Prop :=
  ∀ (h₁ h₂ : canonicalExistenceStatement n) (P : FullPolytopes n), forward n h₁ P = forward n h₂ P

/-- [source] CLS2011 [locator] P_(D_P)=P in the proof of Theorem6.2.1, referring to Exercise4.3.1.
[relation] EVERY ACTUAL canonical normal-fan/minimum Cartier presentation has EXACT native coefficient polyhedron equal to the ORIGINAL polytope.
[status] statement; unproved [scope] the inverse identity is a conclusion, not included as a field defining a canonical presentation. ALL full-dimensional original lattice polytopes, including rankzero. -/
def canonicalPolytopeStatement : Prop :=
  ∀ (P : FullPolytopes n) (p : Presentation n), IsCanonical p P →
    coefficientPolyhedron p.rays p.coefficients = P.val

/-- [source] CLS2011 [locator] the TWO stated inverse maps in Theorem6.2.1.
[relation] an ACTUAL Lean equivalence whose forward and inverse functions are EXACTLY the already constructed source maps.
[status] conditional construction [scope] inverse proof witnesses are conclusions of bijectionStatement; no free equivalence or unrelated functions are chosen. -/
def equivalence (hc : canonicalExistenceStatement n) (hf : fullPolytopeStatement n)
    (hl : Function.LeftInverse (backward n hf) (forward n hc))
    (hr : Function.RightInverse (backward n hf) (forward n hc)) : FullPolytopes n ≃ Pairs n where
  toFun := forward n hc
  invFun := backward n hf
  left_inv := hl
  right_inv := hr

/-- [source] CLS2011 [locator] specified forward formula of the equivalence in6.2.1.
[relation] the ACTUAL constructed equivalence uses the EXACT canonical original pair map.
[status] proved conditional construction law [scope] no forward map is silently substituted. -/
theorem equivalence_apply (hc : canonicalExistenceStatement n) (hf : fullPolytopeStatement n)
    (hl : Function.LeftInverse (backward n hf) (forward n hc))
    (hr : Function.RightInverse (backward n hf) (forward n hc)) (P : FullPolytopes n) :
    equivalence n hc hf hl hr P = forward n hc P := rfl

/-- [source] CLS2011 [locator] specified inverse formula of the equivalence in6.2.1.
[relation] the ACTUAL inverse equivalence recovers the SAME original half-space polyhedron at EVERY pair.
[status] proved conditional construction law [scope] not merely equality of cardinalities or an unspecified inverse. -/
theorem equivalence_symm_val (hc : canonicalExistenceStatement n) (hf : fullPolytopeStatement n)
    (hl : Function.LeftInverse (backward n hf) (forward n hc))
    (hr : Function.RightInverse (backward n hf) (forward n hc)) (q : Pairs n) :
    ((equivalence n hc hf hl hr).symm q).val = pairPolytope n q := rfl

/-- [source] CLS2011 [locator] ALL canonical-map/bijection/BOTH-inverse clauses of Theorem6.2.1.
[relation] native canonical-pair existence, actual polytope fullness and BOTH actual inverse identities give the ACTUAL constructed equivalence and bijectivity of the SPECIFIED map, with EVERY native representative's EXACT P_D and canonical-choice independence.
[status] statement; unproved [scope] ONLY original ambient rank n is input. ALL mathematical existence/fullness/inverse witnesses are existential conclusions. No arbitrary bijection, divisor-class quotient, polytope translation quotient or freely changed lattice replaces the source maps. -/
def bijectionStatement : Prop :=
  ∃ (hc : canonicalExistenceStatement n) (hf : fullPolytopeStatement n)
    (hl : Function.LeftInverse (backward n hf) (forward n hc))
    (hr : Function.RightInverse (backward n hf) (forward n hc)),
    let e := equivalence n hc hf hl hr
    Function.Bijective e.toFun ∧
    (∀ P : FullPolytopes n, (pairKey n (e P)).1 = CLS.Chapter02.NormalFans.normalFan P.val) ∧
    (∀ p : Presentation n, (e.symm (pairClass p)).val = coefficientPolyhedron p.rays p.coefficients) ∧
    canonicalChoiceIndependenceStatement n ∧ canonicalPolytopeStatement n

end Toric.FullBook.PolytopeAmpleCorrespondence
