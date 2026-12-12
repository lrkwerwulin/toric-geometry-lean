module

public import Toric.FullBook.QuadricConeData
public import Toric.FullBook.ConeSpanQuotient
public import Toric.CLS.Chapter02.Products
public import Toric.PolytopeSupportStatements

/-! # Algebraic reconstruction of the central subdivision in Example 3.2.8

The four outer rays are explicit in Chapter 1, Example 1.3.6 and Figure 2's
caption. The vector (1,1,1) is DERIVED from the intersection of the two
diagonals of their height-one parallelogram. Figure 7 has not been inspected:
this module does not claim a visual transcription of its central ray.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Toric
open Toric.FanoMirrorStatements Toric.FanSchemeStatements Toric.ConeFaceStatements

namespace Toric.FullBook.CentralQuadricSubdivision

/-- [source] CLS2011 [locator] Chapter1 Figure2 caption/Example1.3.6; Example3.2.8.
[relation] SAME four original outer rays, in original e1,e2,e1+e3,e2+e3 order.
[status] construction reuse [scope] actual printed coordinates; no Figure7 visual claim. -/
abbrev outerRay := QuadricConeData.ray

/-- [source] CLS2011 [locator] central subdivision inExample3.2.8, algebraic reconstruction.
[relation] primitive-direction candidate derived from the two opposite-ray sums.
[status] construction [scope] not claimed read from Figure7; exact source-ray identification remains a source gap. -/
def center : Lattice 3 := ![1,1,1]

/-- [source] CLS2011 [locator] original height-one parallelogram underlyingExample3.2.8.
[relation] BOTH opposite-ray sums give the SAME derived central vector.
[status] proved [scope] calculation using ALL four original printed rays. -/
theorem opposite_sums : outerRay 0 + outerRay 3 = center ∧
    outerRay 1 + outerRay 2 = center := by decide

/-- [source] CLS2011 [locator] center of the original cone section inExample3.2.8.
[relation] original height functional x1+x2 on every printed outer ray.
[status] proved [scope] center has heightTWO, so its heightONE representative is center/2. -/
theorem section_heights : (∀ i : Fin 4, (outerRay i) 0 + (outerRay i) 1 = 1) ∧
    center 0 + center 1 = 2 := by decide

/-- [source] CLS2011 [locator] derived central ray inExample3.2.8.
[relation] actual nonnegative real hull of the specified derived integral vector.
[status] construction [scope] dimension, primitive property and source Figure7 match are separate. -/
def centralCone : Cone 3 := rayOf center

/-- [source] CLS2011 [locator] central subdivision of original Chapter1 cone.
[relation] boundary edges in cyclic order(0,1),(1,3),(3,2),(2,0) of the original parallelogram.
[status] construction [scope] algebraically derived incidence, no visual labels claimed. -/
def edge : Fin 4 → Fin 2 → Fin 4 := ![![0,1],![1,3],![3,2],![2,0]]

/-- [source] CLS2011 [locator] derived subdivision used inExample3.2.8.
[relation] actual ordered triples central vector and the two endpoints of each original boundary edge.
[status] construction [scope] same original coordinates throughout. -/
def maximalRay (i : Fin 4) : Fin 3 → Lattice 3 :=
  ![center, outerRay (edge i 0), outerRay (edge i 1)]

/-- [source] CLS2011 [locator] derived central subdivision inExample3.2.8.
[relation] actual nonnegative real hull of each specified triple.
[status] construction [scope] fan, support and smoothness are outputs. -/
def maximalCone (i : Fin 4) : Cone 3 := coneOf (maximalRay i)

/-- [source] CLS2011 [locator] rational cones of the reconstructedExample3.2.8.
[relation] all specified maximal cones have actual original integral finite presentations.
[status] proved [scope] rationality alone, not fan incidence or source-figure identification. -/
theorem maximal_rational (i : Fin 4) : RationalPolyhedral (maximalCone i) :=
  ⟨3, maximalRay i, rfl⟩

/-- [source] CLS2011 [locator] central subdivision inExample3.2.8.
[relation] ALL native faces of the four specified maximal cones.
[status] construction [scope] actual native face predicate; fan/exposed-face bridges are explicit targets. -/
def sourceCones : Set (Cone 3) := {F | ∃ i : Fin 4, F.IsFaceOf (maximalCone i)}

/-- [source] CLS2011 [locator] collapsing the derived central ray inExample3.2.8.
[relation] fixed integral projection(a,b,c) maps to(a-c,b-c).
[status] construction [scope] equality to the ACTUAL whole-span quotient is an output. -/
def quotientMap : Lattice 3 →+ Lattice 2 where
  toFun u := ![u 0-u 2, u 1-u 2]
  map_zero' := by decide
  map_add' u v := by ext i; fin_cases i <;> simp [Pi.add_apply] <;> ring

/-- [source] CLS2011 [locator] original quotient coordinates in reconstructedExample3.2.8.
[relation] fixed integral section(a,b) maps to(a,b,0).
[status] construction [scope] not a free replacement quotient lattice. -/
def sectionMap : Lattice 2 →+ Lattice 3 where
  toFun u := ![u 0,u 1,0]
  map_zero' := by decide
  map_add' u v := by ext i; fin_cases i <;> rfl

/-- [source] CLS2011 [locator] rank-two quotient in reconstructedExample3.2.8.
[relation] specified projection followed by specified section is identity on EVERY rank-two vector.
[status] proved [scope] integral formula, not only a real rank calculation. -/
theorem quotient_section (u : Lattice 2) : quotientMap (sectionMap u) = u := by
  ext i
  fin_cases i <;> simp [quotientMap,sectionMap]

/-- [source] CLS2011 [locator] quotient lattice coordinates in reconstructedExample3.2.8.
[relation] specified original integral projection is surjective.
[status] proved [scope] actual section supplies a preimage of EVERY lattice point. -/
theorem quotient_surjective : Function.Surjective quotientMap :=
  fun u => ⟨sectionMap u, quotient_section u⟩

/-- [source] CLS2011 [locator] collapsed central direction in reconstructedExample3.2.8.
[relation] kernel condition on EVERY original vector is exactly a=c and b=c.
[status] proved [scope] no quotient-model or saturation certificate premise. -/
theorem quotient_zero_iff (u : Lattice 3) : quotientMap u = 0 ↔
    u 0 = u 2 ∧ u 1 = u 2 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simpa [quotientMap,sub_eq_zero] using And.intro h0 h1
  · rintro ⟨h0,h1⟩
    ext i
    fin_cases i <;> simp [quotientMap,h0,h1]

/-- [source] CLS2011 [locator] actual integral collapsed line in reconstructedExample3.2.8.
[relation] ENTIRE kernel consists of integer multiples of the SAME derived central vector.
[status] proved [scope] every original lattice point; not merely inclusion of the central generator. -/
theorem quotient_kernel (u : Lattice 3) : quotientMap u = 0 ↔
    ∃ k : ℤ, u = k • center := by
  rw [quotient_zero_iff]
  constructor
  · rintro ⟨h0,h1⟩
    refine ⟨u 2, ?_⟩
    ext i
    fin_cases i <;> simp [center,Pi.smul_apply,h0,h1]
  · rintro ⟨k,rfl⟩
    simp [center,Pi.smul_apply]

/-- [source] CLS2011 [locator] original dual quotient characters in reconstructedExample3.2.8.
[relation] fixed dual inclusion(m,n) maps to(m,n,-m-n).
[status] construction [scope] paired with the SAME explicit integral quotient, not a selected abstract dual. -/
def dualInclusion : Lattice 2 →+ Lattice 3 where
  toFun m := ![m 0,m 1,-m 0-m 1]
  map_zero' := by decide
  map_add' u v := by ext i; fin_cases i <;> simp [Pi.add_apply]; ring

/-- [source] CLS2011 [locator] quotient-character pairing in reconstructedExample3.2.8.
[relation] original pairing agrees with the SAME quotient/dual maps on EVERY original pair.
[status] proved [scope] actual integer pairing, all coefficients retained. -/
theorem pairing_quotient (m : Lattice 2) (u : Lattice 3) :
    pairing (dualInclusion m) u = pairing m (quotientMap u) := by
  simp [pairing,dualInclusion,quotientMap,Fin.sum_univ_succ]
  ring

/-- [source] CLS2011 [locator] projected boundary rays in reconstructedExample3.2.8.
[relation] SAME original four rays project to e1,e2,-e2,-e1 in original order, while center maps toZERO.
[status] proved [scope] finite original integral calculation; full-cone star equality is separate. -/
theorem projected_rays :
    (∀ i : Fin 4, quotientMap (outerRay i) =
      (![![1,0],![0,1],![0,-1],![-1,0]] : Fin 4 → Lattice 2) i) ∧
    quotientMap center = 0 := by decide

/-- [source] CLS2011 [locator] P1 times P1 fan inExample3.2.8; product fans in2.4.
[relation] ACTUAL coordinate product of the TWO independently defined rank-one simplex fans.
[status] construction reuse [scope] no desired star-fan equality inserted by definition. -/
def targetCones : Set (Cone 2) := CLS.Chapter02.Products.productFan
  (CLS.Chapter02.NormalFans.simplexFan 1) (CLS.Chapter02.NormalFans.simplexFan 1)

/-- [source] CLS2011 [locator] central subdivision inExample3.2.8, algebraic reconstruction.
[relation] actual native fan existence, original support, center ray/dimension and integral smoothness.
[status] statement; unproved [scope] reconstructed center only; no Figure7 transcription/completion claim. -/
def fanStatement : Prop := PrimitiveLatticeVector center ∧
  realize center ∈ CLS.Chapter01.Cones.relativeInterior QuadricConeData.primal ∧
  CLS.Chapter02.NormalFans.IsFan sourceCones ∧
  ∃ fan : FiniteRationalFan 3, (fan.cones : Set (Cone 3)) = sourceCones ∧
    IsSmooth fan ∧ Toric.PolytopeSupportStatements.fanSupport fan = (QuadricConeData.primal : Set (RealSpace 3)) ∧
    centralCone ∈ fan.cones ∧ coneDimension centralCone = 1

/-- [source] CLS2011 [locator] actual N/N_tau and Star(tau) inExample3.2.8.
[relation] whole integral span quotient/generator quotient agree, and SAME explicit projection sends ALL containing cones to independently fixed P1-product fan.
[status] statement; unproved [scope] quotient coordinate/fan witnesses are OUTPUTS; no arbitrary N(tau), source fan or successful star equality is a premise. -/
def quotientStatement : Prop :=
  ConeSpanQuotient.generatedLattice centralCone = ConeSpanQuotient.spanLattice centralCone ∧
  ConeSpanQuotient.spanLattice centralCone = quotientMap.ker ∧
  ∃ E : ConeSpanQuotient.Coordinates centralCone 2,
    ConeSpanQuotient.projection centralCone E = quotientMap ∧
    ConeSpanQuotient.realProjection centralCone E = Toric.ConeMorphismStatements.realExtension quotientMap ∧
    ∀ (fan : FiniteRationalFan 3) (_hc : (fan.cones : Set (Cone 3)) = sourceCones)
      (htau : centralCone ∈ fan.cones),
      ConeSpanQuotient.star fan ⟨centralCone,htau⟩ E = targetCones

end Toric.FullBook.CentralQuadricSubdivision
