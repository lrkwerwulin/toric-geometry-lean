module
public import Toric.PrzyjalkowskiHodgeComparisonStatements
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.AlgebraicGeometry.Limits

/-!
# Elliptic tame surfaces and the actual cohomological comparisons in VI.2

An elliptic surface has an actual section and a pointed genus-one generic
fiber.  Its infinity fiber is the actual scheme-theoretic pullback.  A wheel
is realized topologically by gluing infinity of each Riemann sphere to zero
of the next one, including the one-component nodal case.  The wheel condition
compares this quotient with the actual complex points of the infinity fiber.
It is not defined by assigning the desired Betti or Hodge numbers.

The targets cover Theorem 6.19(i,iii), Lemma 6.27, Proposition 6.33, and
Proposition 6.43.  The categorical AKO mirror hypothesis in 6.19(ii) is not
replaced by a free predicate here.  Fano type is recorded in the nonzero
middle relative cohomology degree, as in the computations in Proposition 6.33.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Toric.PrzyjalkowskiEllipticHodgeStatements
open ProjectiveLineCoordinateStatements ProjectiveLineGeometryStatements
open PrzyjalkowskiLogCompactificationStatements PrzyjalkowskiTameStatements
open PrzyjalkowskiK3Statements PrzyjalkowskiComplexPointsStatements
open PrzyjalkowskiRelativeMonodromyStatements PrzyjalkowskiRelativeCohomologyStatements
open PrzyjalkowskiAlgebraicMonodromyStatements PrzyjalkowskiHodgeComparisonStatements
open PrzyjalkowskiHodgeStatements PrzyjalkowskiMonodromyStatements

variable {h₀ : chartPolynomialBijectiveStatement 0}
  {h₁ : chartPolynomialBijectiveStatement 1}

/--
[source] Przyjalkowski2018v2
[locator] Theorem 6.19 and Section VI.2.3, cyclic arrangement of d rational components
[relation] Actual cyclic successor on the finite set of sphere components.
[status] definition
[scope] Defined also as an empty function when d=0; wheel hypotheses below require d>0.
-/
def wheelSuccessor {d : ℕ} (i : Fin d) : Fin d :=
  ⟨(i.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Lemma 6.27(ii), normalization by d rational components and d double points
[relation] The actual generating relation gluing infinity to the next component's zero.
[status] definition
[scope] Uses the one-point compactification of C, with its actual Riemann-sphere topology.
-/
def wheelRelation (d : ℕ) (p q : Fin d × OnePoint ℂ) : Prop :=
  p.2 = OnePoint.infty ∧ q.1 = wheelSuccessor p.1 ∧ q.2 = (0 : ℂ)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Lemma 6.27(ii), topology of the reduced infinity fiber
[relation] Actual quotient of the disjoint union of d Riemann spheres by cyclic node gluing.
[status] definition
[scope] Equivalence closure and quotient topology are the actual mathlib constructions; d=1 glues two points on one sphere.
-/
def rationalWheel (d : ℕ) : TopCat.{0} :=
  TopCat.of (Quotient (Relation.EqvGen.setoid (wheelRelation d)))

/--
[source] Przyjalkowski2018v2; Stacks01JO
[locator] Theorem 6.19, D=f^(-1)(infinity) as a complex curve
[relation] Actual complex structure map of the scheme-theoretic infinity fiber.
[status] definition
[scope] The second pullback projection retains the scheme-theoretic multiplicities before tameness implies reducedness.
-/
def infinityCurveStructureMap (C : TameCompactification 2 h₀) :
    infinityFiber h₀ C.extension ⟶ Spec (CommRingCat.of ℂ) :=
  pullback.snd C.extension (infinityPointMorphism h₀)

/--
[source] Przyjalkowski2018v2; Serre1956
[locator] Theorem 6.19 and Lemma 6.27(ii), reduced normal-crossings wheel
[relation] Compares the actual complex-point topology of the infinity fiber with the explicit wheel quotient.
[status] definition
[scope] The actual tame normal-crossings condition is already a field of C; no Betti numbers enter this predicate.
-/
def HasWheelInfinity (C : TameCompactification 2 h₀) (d : ℕ) : Prop :=
  0 < d ∧ Nonempty (complexPoints (infinityCurveStructureMap C) ≃ₜ rationalWheel d)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Lemma 6.27(ii), normalization as a disjoint union of d projective lines
[relation] Actual scheme coproduct of the rational components.
[status] definition
[scope] This is a scheme, not merely its set of components.
-/
def wheelBranches (d : ℕ) : Scheme.{0} :=
  ∐ fun _ : Fin d => projectiveLineScheme

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Lemma 6.27(ii), the d gluing points
[relation] Actual reduced finite scheme of nodes before the two branch maps.
[status] definition
[scope] Each point has residue field C.
-/
def wheelNodes (d : ℕ) : Scheme.{0} :=
  ∐ fun _ : Fin d => Spec (CommRingCat.of ℂ)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Lemma 6.27(ii), infinity branch at each node
[relation] Actual first map in the node-identification diagram of schemes.
[status] definition
[scope] Uses the actual infinity point in the projective-line charts.
-/
def wheelInfinityBranches (h₀ : chartPolynomialBijectiveStatement 0) (d : ℕ) :
    wheelNodes d ⟶ wheelBranches d :=
  Sigma.desc fun i : Fin d => infinityPointMorphism h₀ ≫
    Sigma.ι (fun _ : Fin d => projectiveLineScheme) i

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Lemma 6.27(ii), zero branch of the next rational component
[relation] Actual second map in the node-identification diagram of schemes.
[status] definition
[scope] The wraparound successor includes the self-identification when d=1.
-/
def wheelZeroBranches (h₁ : chartPolynomialBijectiveStatement 1) (d : ℕ) :
    wheelNodes d ⟶ wheelBranches d :=
  Sigma.desc fun i : Fin d => PrzyjalkowskiGeometryStatements.affineLinePoint (0 : ℂ) ≫
    finiteChartInclusion h₁ ≫ Sigma.ι (fun _ : Fin d => projectiveLineScheme) (wheelSuccessor i)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Lemma 6.27(ii), rational normalization and cyclic identification of branch points
[relation] Actual scheme-theoretic coequalizer presentation of the wheel.
[status] definition
[scope] The universal property is an IsColimit proof for the actual scheme diagram; no numerical or homological property is substituted.
-/
structure WheelSchemePresentation {D : Scheme.{0}}
    (sD : D ⟶ Spec (CommRingCat.of ℂ))
    (h₀ : chartPolynomialBijectiveStatement 0) (h₁ : chartPolynomialBijectiveStatement 1)
    (d : ℕ) where
  quotientMap : wheelBranches d ⟶ D
  overComplex : quotientMap ≫ sD = Sigma.desc fun _ : Fin d => projectiveLineStructureMap
  glue : wheelInfinityBranches h₀ d ≫ quotientMap = wheelZeroBranches h₁ d ≫ quotientMap
  universal : IsColimit (Cofork.ofπ quotientMap glue)

/--
[source] Przyjalkowski2018v2; Mathlib401d
[locator] Theorem 6.19, scheme-theoretic reduced wheel at infinity
[relation] The actual infinity scheme has an actual cyclic coequalizer presentation by projective lines.
[status] definition
[scope] This algebraic hypothesis is used in the Hodge comparisons; the weaker topological predicate is kept only for topological calculations.
-/
def HasAlgebraicWheelInfinity (C : TameCompactification 2 h₀)
    (h₁ : chartPolynomialBijectiveStatement 1) (d : ℕ) : Prop :=
  0 < d ∧ Nonempty (WheelSchemePresentation (infinityCurveStructureMap C) h₀ h₁ d)

/--
[source] Przyjalkowski2018v2; Serre1956; Mathlib401d
[locator] Lemma 6.27(ii), analytic topology of the algebraic normalization quotient
[relation] Well-definedness comparison between the actual scheme gluing and the actual topological wheel.
[status] statement
[scope] Establishes the geometric bridge needed to apply the topological wheel calculation to the algebraic fiber.
-/
def algebraicWheelTopologyStatement (C : TameCompactification 2 h₀)
    (h₁ : chartPolynomialBijectiveStatement 1) (d : ℕ)
    (_h : HasAlgebraicWheelInfinity C h₁ d) : Prop :=
  HasWheelInfinity C d

/--
[source] Przyjalkowski2018v2; Stacks072J
[locator] Theorem 6.19, smooth elliptic infinity fiber for d=0
[relation] The actual infinity curve is a smooth proper pointed genus-one curve.
[status] definition
[scope] Genus uses actual structure-sheaf cohomology, with no numerical input attached to an arbitrary type.
-/
def HasSmoothEllipticInfinity (C : TameCompactification 2 h₀) : Prop :=
  ∃ o : Spec (CommRingCat.of ℂ) ⟶ infinityFiber h₀ C.extension,
    IsEllipticCurve (infinityCurveStructureMap C) o

/--
[source] Przyjalkowski2018v2; Stacks072J
[locator] Theorem 6.19, elliptic surface with section and Y=Z minus the infinity fiber
[relation] Actual section of the surface fibration and actual elliptic generic fiber.
[status] definition
[scope] No horizontal boundary is allowed here; integrality of the actual projective line is an explicit well-definedness assumption.
-/
def IsEllipticTameSurfaceWithSection [IsIntegral projectiveLineScheme]
    (C : TameCompactification 2 h₀) : Prop :=
  C.horizontal.count = 0 ∧
    ∃ σ : projectiveLineScheme ⟶ C.totalSpace, ∃ hσ : σ ≫ C.extension = 𝟙 _,
      IsEllipticCurve (genericFiberStructureMap C.extension)
        (genericFiberSection C.extension σ hσ)

/--
[source] Hatcher2002; Mathlib401d
[locator] Hatcher Section 3.1, singular cochains with field coefficients
[relation] Actual absolute singular cohomology, formed from the dual of the actual singular chain complex.
[status] definition
[scope] A cohomology vector space is computed from X; none is supplied as independent data.
-/
def absoluteSingularCohomology (X : TopCat.{0}) (i : ℕ) : ModuleCat.{0} ℚ :=
  (dualCochainComplex ℚ (singularChains ℚ X)).homology i

/--
[source] Przyjalkowski2018v2; Hatcher2002
[locator] Lemma 6.27(ii), cohomology of a wheel
[relation] Computes the cohomology of the actual cyclic quotient of spheres.
[status] statement
[scope] Rank zero has an empty quotient and is excluded; all higher cohomological degrees are included.
-/
def rationalWheelCohomologyStatement (d : ℕ) (_hd : 0 < d) (i : ℕ) : Prop :=
  FiniteDimensional ℚ (absoluteSingularCohomology (rationalWheel d) i) ∧
  Module.finrank ℚ (absoluteSingularCohomology (rationalWheel d) i) =
    if i = 0 ∨ i = 1 then 1 else if i = 2 then d else 0

/--
[source] Przyjalkowski2018v2
[locator] Lemma 6.27(i), cohomology of the smooth elliptic infinity fiber
[relation] Actual singular cohomology dimensions of the actual infinity curve.
[status] statement
[scope] The hypothesis is actual smooth proper genus-one geometry, not the desired Betti-number conclusion.
-/
def smoothInfinityCohomologyStatement (C : TameCompactification 2 h₀)
    (_h : HasSmoothEllipticInfinity C) (i : ℕ) : Prop :=
  FiniteDimensional ℚ (absoluteSingularCohomology
      (complexPoints (infinityCurveStructureMap C)) i) ∧
  Module.finrank ℚ (absoluteSingularCohomology
      (complexPoints (infinityCurveStructureMap C)) i) =
    if i = 0 ∨ i = 2 then 1 else if i = 1 then 2 else 0

/--
[source] Przyjalkowski2018v2
[locator] Lemma 6.27(ii), cohomology of the actual infinity wheel
[relation] Transfers the actual wheel calculation to the actual scheme fiber's complex points.
[status] statement
[scope] The specified homeomorphism identifies spaces, not preselected cohomology groups.
-/
def wheelInfinityCohomologyStatement (C : TameCompactification 2 h₀)
    (d : ℕ) (_h : HasWheelInfinity C d) (i : ℕ) : Prop :=
  FiniteDimensional ℚ (absoluteSingularCohomology
      (complexPoints (infinityCurveStructureMap C)) i) ∧
  Module.finrank ℚ (absoluteSingularCohomology
      (complexPoints (infinityCurveStructureMap C)) i) =
    if i = 0 ∨ i = 1 then 1 else if i = 2 then d else 0

/--
[source] Przyjalkowski2018v2
[locator] Theorem 6.19(i), f=h and Fano type for 1<=d<=9
[relation] Actual f-adapted sheaf dimensions equal the actual geometric monodromy dimensions.
[status] statement
[scope] Fano type is asserted on the nonzero middle degree; the AKO mirror comparison in part (ii) is a separate unresolved categorical bridge.
-/
def ellipticWheelFHComparisonStatement [IsIntegral projectiveLineScheme]
    (C : TameCompactification 2 h₀) (S : TameHodgeComparisonData C h₁)
    (_hC : IsEllipticTameSurfaceWithSection C) (d : ℕ)
    (_hd : d ≤ 9) (_hD : HasAlgebraicWheelInfinity C h₁ d) : Prop :=
  TameFanoTypeInDegree C S.potential S.sweeping S.unipotent 0 ∧
    ∀ p q : ℤ, integerFHodgeNumber C S.logLift p q =
      tameHHodgeNumber C S.potential S.sweeping S.unipotent S.finite p q

/--
[source] Przyjalkowski2018v2
[locator] Theorem 6.19(iii) and Proposition 6.33(iii)
[relation] The actual logarithm on relative H^2 has insufficient nilpotency length for Fano type when d=0.
[status] statement
[scope] Uses the actual smooth elliptic infinity fiber and the actual constructed monodromy.
-/
def smoothEllipticInfinityNotFanoStatement [IsIntegral projectiveLineScheme]
    (C : TameCompactification 2 h₀) (S : TameHodgeComparisonData C h₁)
    (_hC : IsEllipticTameSurfaceWithSection C) (_hD : HasSmoothEllipticInfinity C) : Prop :=
  ¬ TameFanoTypeInDegree C S.potential S.sweeping S.unipotent 0

/--
[source] Przyjalkowski2018v2
[locator] Proposition 6.33(i), Equation (6.34)
[relation] Actual relative singular cohomology is concentrated in degree two with dimension 12-d.
[status] statement
[scope] Covers both a wheel with 1<=d<=9 and the smooth elliptic d=0 case.
-/
def ellipticRelativeCohomologyStatement [IsIntegral projectiveLineScheme]
    (C : TameCompactification 2 h₀) (S : TameHodgeComparisonData C h₁)
    (_hC : IsEllipticTameSurfaceWithSection C) (d : ℕ) (_hd : d ≤ 9)
    (_hD : (d = 0 ∧ HasSmoothEllipticInfinity C) ∨ HasAlgebraicWheelInfinity C h₁ d)
    (i : ℕ) : Prop :=
  Module.finrank ℚ (algebraicRelativeCohomology (tameOpenStructureMap C)
      (tameOpenPotential C S.potential) (S.sweeping.center + S.sweeping.radius) i) =
    if i = 2 then 12 - d else 0

/--
[source] Przyjalkowski2018v2
[locator] Proposition 6.33(ii), Equation (6.35)
[relation] Actual h-number dimensions of an elliptic wheel compactification.
[status] statement
[scope] The anti-diagonal indices are those of Definition 6.9 and Equation (6.35), without copying conflicting indices from later remarks.
-/
def ellipticWheelHHodgeDiamondStatement [IsIntegral projectiveLineScheme]
    (C : TameCompactification 2 h₀) (S : TameHodgeComparisonData C h₁)
    (_hC : IsEllipticTameSurfaceWithSection C) (d : ℕ)
    (_hd : d ≤ 9) (_hD : HasAlgebraicWheelInfinity C h₁ d) (p q : ℤ) : Prop :=
  tameHHodgeNumber C S.potential S.sweeping S.unipotent S.finite p q =
    if (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) then 1
    else if p = 1 ∧ q = 1 then 10 - d else 0

/--
[source] Przyjalkowski2018v2
[locator] Proposition 6.43, the f-adapted cohomology calculation
[relation] Actual sheaf-cohomological f-number dimensions for an elliptic wheel compactification.
[status] statement
[scope] This numerical formula uses the actual adapted sheaf, not a separately supplied Hodge diamond.
-/
def ellipticWheelFHodgeDiamondStatement [IsIntegral projectiveLineScheme]
    (C : TameCompactification 2 h₀) (S : TameHodgeComparisonData C h₁)
    (_hC : IsEllipticTameSurfaceWithSection C) (d : ℕ)
    (_hd : d ≤ 9) (_hD : HasAlgebraicWheelInfinity C h₁ d) (p q : ℤ) : Prop :=
  integerFHodgeNumber C S.logLift p q =
    if (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) then 1
    else if p = 1 ∧ q = 1 then 10 - d else 0

/--
[source] Przyjalkowski2018v2; Scholze2012; Mathlib401d
[locator] Proposition 6.33(iii), passage between T and N=log(T); MonodromyStatements.finiteExpLogStatement
[relation] The actual finite logarithm has the same kernel dimensions of powers as T minus identity.
[status] statement
[scope] This explicit linear-algebra target identifies the nilpotent Jordan block sizes of log(T) with the unipotent Jordan block sizes of T.
-/
def logarithmJordanKernelComparisonStatement {V : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (T : Module.End ℚ V) (r : ℕ)
    (_hr : 0 < r) (_hT : (T - 1) ^ r = 0) : Prop :=
  ∀ j : ℕ, LinearMap.ker ((finiteMonodromyLog T r) ^ j) =
    LinearMap.ker ((T - 1) ^ j)

/--
[source] Przyjalkowski2018v2
[locator] Proposition 6.33(iii), two size-two and eight size-one Jordan blocks
[relation] Specifies an actual basis of actual relative H^2 in which the actual logarithm has exactly the asserted two nonzero superdiagonal entries.
[status] statement
[scope] Coordinates 0,1 and 2,3 give the two nilpotent size-two blocks; coordinates 4 through 11 give the eight size-one zero blocks.
-/
def smoothInfinityLogJordanStatement [IsIntegral projectiveLineScheme]
    (C : TameCompactification 2 h₀) (S : TameHodgeComparisonData C h₁)
    (_hC : IsEllipticTameSurfaceWithSection C) (_hD : HasSmoothEllipticInfinity C) : Prop :=
  ∃ e : gradedRelativeCohomology (tameInfinityModel C S.potential S.sweeping) 2 ≃ₗ[ℚ]
      (Fin 12 → ℚ),
    ∀ v (i : Fin 12),
      e (relativeMonodromyLog (tameInfinityModel C S.potential S.sweeping)
        (tameUnipotenceWitness C S.potential S.sweeping S.unipotent) 2 v) i =
        if i = 0 then e v 1 else if i = 2 then e v 3 else 0

/--
[source] Przyjalkowski2018v2
[locator] Proposition 6.33(iii), the stated Jordan form of T itself
[relation] Specifies an actual basis in which the actual relative-cohomology monodromy is identity plus the two explicit size-two nilpotent blocks.
[status] statement
[scope] The relation with the preceding logarithmic form uses finiteExpLogStatement and logarithmJordanKernelComparisonStatement; no independently supplied matrix is identified with T by fiat.
-/
def smoothInfinityMonodromyJordanStatement [IsIntegral projectiveLineScheme]
    (C : TameCompactification 2 h₀) (S : TameHodgeComparisonData C h₁)
    (_hC : IsEllipticTameSurfaceWithSection C) (_hD : HasSmoothEllipticInfinity C) : Prop :=
  ∃ e : gradedRelativeCohomology (tameInfinityModel C S.potential S.sweeping) 2 ≃ₗ[ℚ]
      (Fin 12 → ℚ),
    ∀ v (i : Fin 12),
      e (gradedRelativeMonodromy (tameInfinityModel C S.potential S.sweeping) 2 v) i =
        e v i + (if i = 0 then e v 1 else if i = 2 then e v 3 else 0)

/--
[source] Przyjalkowski2018v2
[locator] Proposition 6.43, including the d=0 smooth elliptic infinity fiber
[relation] Actual adapted-sheaf cohomology gives the same displayed formula with central entry 10 when the infinity fiber is smooth elliptic.
[status] statement
[scope] Uses the actual pointed genus-one infinity scheme; a fictitious zero-component wheel is not used.
-/
def smoothInfinityFHodgeDiamondStatement [IsIntegral projectiveLineScheme]
    (C : TameCompactification 2 h₀) (S : TameHodgeComparisonData C h₁)
    (_hC : IsEllipticTameSurfaceWithSection C) (_hD : HasSmoothEllipticInfinity C)
    (p q : ℤ) : Prop :=
  integerFHodgeNumber C S.logLift p q =
    if (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) then 1
    else if p = 1 ∧ q = 1 then 10 else 0

end Toric.PrzyjalkowskiEllipticHodgeStatements
