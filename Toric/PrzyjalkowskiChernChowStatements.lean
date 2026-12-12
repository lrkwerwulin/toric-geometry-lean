module
public import Toric.PrzyjalkowskiChowStatements
public import Toric.PrzyjalkowskiPsiClassStatements

/-!
# Actual codimension-one Chow comparison and the family psi class

On an integral finite-type complex scheme of dimension k+1, Weil divisors are
k-cycles. The actual inclusion of these cycles descends from the actual
principal-divisor quotient to the constructed rational-equivalence quotient.
Both required well-definedness assertions are explicit theorem targets. This
constructs c_1(L) cap [X], and hence the corresponding class of a cotangent
line on an integral test-family base. It does not construct an operational
Chow ring of a stack, intersection powers, or a virtual fundamental class.
-/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace Toric.PrzyjalkowskiChernChowStatements
open PrzyjalkowskiChowStatements PrzyjalkowskiLineBundleStatements
open PrzyjalkowskiPsiClassStatements PrzyjalkowskiStableMapStatements
open PrzyjalkowskiStableMapFamilyStatements
open CartierDivisorStatements CartierSheafStatements CartierWeilStatements
open DivisorClassStatements PrincipalDivisorStatements

variable (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X]

/-- Weil divisors are cycles of the expected dimension on an integral complex variety.
[source] Stacks02SI; Stacks02QR; Mathlib401d
[locator] Stacks 42.16.1 and Definition 42.24.1
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Finite type and the explicit dimension k+1 prevent an unjustified identification of dimension and codimension.
-/
def weilDimensionStatement (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s]
    (k : ℕ) (_hdim : topologicalKrullDim X = ((k + 1 : ℕ) : WithBot ℕ∞)) : Prop :=
  ∀ D : AlgebraicCycle.weilDivisors X ℤ, (D : AlgebraicCycle X ℤ) ∈ cyclesOfDimension X k

/-- The actual inclusion of Weil cycles into dimension-k cycles.
[source] Stacks02SI; Stacks02QR; Mathlib401d
[locator] Stacks Definition 42.24.1; actual support subgroup inclusions
[relation] actual_quotient_comparison
[status] definition
[scope] The proof input concerns only the dimension of each prescribed actual Weil cycle.
-/
def weilToCycleGroup (k : ℕ)
    (hDim : ∀ D : AlgebraicCycle.weilDivisors X ℤ,
      (D : AlgebraicCycle X ℤ) ∈ cyclesOfDimension X k) :
    AlgebraicCycle.weilDivisors X ℤ →+ CycleGroup X k where
  toFun D := ⟨D, hDim D⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-- The actual cycle class of a Weil divisor in the Chow quotient.
[source] Stacks02SI; Stacks02RW; Mathlib401d
[locator] Stacks 42.24, Cl(X) = CH_(dim X - 1)(X)
[relation] actual_quotient_comparison
[status] definition
[scope] This composition uses the constructed rational-equivalence quotient map.
-/
def weilToChowOnDivisors (k : ℕ)
    (hDim : ∀ D : AlgebraicCycle.weilDivisors X ℤ,
      (D : AlgebraicCycle X ℤ) ∈ cyclesOfDimension X k) :
    AlgebraicCycle.weilDivisors X ℤ →+ ChowGroup X k :=
  (cycleClass X k).comp (weilToCycleGroup X k hDim)

/-- Principal Weil divisors vanish in the actual Chow quotient.
[source] Stacks02SI; Stacks02RW; Mathlib401d
[locator] Stacks Definition 42.19.1, using X itself as the integral closed subscheme
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Exact kernel containment for the specified cycle-class map, not an arbitrary quotient certificate.
-/
def weilChowDescentStatement (k : ℕ)
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (hDim : ∀ D : AlgebraicCycle.weilDivisors X ℤ,
      (D : AlgebraicCycle X ℤ) ∈ cyclesOfDimension X k) : Prop :=
  (principalWeilHom X hLF).range ≤ (weilToChowOnDivisors X k hDim).ker

/-- The actual homomorphism from the Weil class quotient to the Chow quotient.
[source] Stacks02SI; Stacks02RW; Mathlib401d
[locator] Stacks 42.24; QuotientAddGroup.lift
[relation] actual_quotient_comparison
[status] definition
[scope] All maps and both quotient relations are constructed. The only inputs are their precise dimension and descent proofs.
-/
def weilClassToChow (k : ℕ)
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (hDim : ∀ D : AlgebraicCycle.weilDivisors X ℤ,
      (D : AlgebraicCycle X ℤ) ∈ cyclesOfDimension X k)
    (hDesc : weilChowDescentStatement X k hLF hDim) :
    WeilClassGroup X hLF →+ ChowGroup X k :=
  QuotientAddGroup.lift (principalWeilHom X hLF).range
    (weilToChowOnDivisors X k hDim) hDesc

/-- The comparison evaluates to the actual Chow class of every Weil cycle.
[source] Stacks02SI; Stacks02RW; Mathlib401d
[locator] Stacks 42.24; actual quotient evaluation
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Explicit evaluation formula for the prescribed comparison homomorphism.
-/
def weilClassToChowEvaluationStatement (k : ℕ)
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (hDim : ∀ D : AlgebraicCycle.weilDivisors X ℤ,
      (D : AlgebraicCycle X ℤ) ∈ cyclesOfDimension X k)
    (hDesc : weilChowDescentStatement X k hLF hDim)
    (D : AlgebraicCycle.weilDivisors X ℤ) : Prop :=
  weilClassToChow X k hLF hDim hDesc (weilClassMap X hLF D) =
    cycleClass X k (weilToCycleGroup X k hDim D)

/-- The Weil-class/Chow comparison is bijective in codimension one.
[source] Stacks02SI; Stacks02RW; Mathlib401d
[locator] Stacks 42.24, paragraph following Definition 42.24.1
[relation] comparison_theorem
[status] statement; proposition defined, no proof supplied.
[scope] Finite-type complex integral schemes; no comparison with a stack Chow theory is implied.
-/
def weilClassToChowBijectionStatement (s : X ⟶ Spec (CommRingCat.of ℂ))
    [LocallyOfFiniteType s] [CompactSpace X] (k : ℕ)
    (_hdim : topologicalKrullDim X = ((k + 1 : ℕ) : WithBot ℕ∞))
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (hDim : ∀ D : AlgebraicCycle.weilDivisors X ℤ,
      (D : AlgebraicCycle X ℤ) ∈ cyclesOfDimension X k)
    (hDesc : weilChowDescentStatement X k hLF hDim) : Prop :=
  Function.Bijective (weilClassToChow X k hLF hDim hDesc)

/-- The actual codimension-one class c_1(L) cap [X].
[source] Stacks02SI; Stacks02SE; Mathlib401d
[locator] Stacks Definition 42.24.1(2)
[relation] actual_chern_class_construction
[status] definition
[scope] A Chow homology class of an actual integral scheme, not an assumed operational Chern class or numerical invariant.
-/
def firstChernChowClass (k : ℕ)
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (hDim : ∀ D : AlgebraicCycle.weilDivisors X ℤ,
      (D : AlgebraicCycle X ℤ) ∈ cyclesOfDimension X k)
    (hDesc : weilChowDescentStatement X k hLF hDim)
    (L : LineBundle X) (hRep : lineBundleCartierRepresentationStatement X L) : ChowGroup X k :=
  weilClassToChow X k hLF hDim hDesc (firstChernWeilClass X hLF L hRep)

/-- The computed Chern class is the Chow class of every genuine Cartier representative.
[source] Stacks02SI; Stacks02SE; Mathlib401d
[locator] Stacks Definition 42.24.1 and Lemma 31.28.3
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Genuine divisor-choice independence is expressed using actual sheaf isomorphisms and actual Cartier cycles.
-/
def firstChernChowFormulaStatement (k : ℕ)
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (hDim : ∀ D : AlgebraicCycle.weilDivisors X ℤ,
      (D : AlgebraicCycle X ℤ) ∈ cyclesOfDimension X k)
    (hDesc : weilChowDescentStatement X k hLF hDim)
    (L : LineBundle X) (hRep : lineBundleCartierRepresentationStatement X L)
    (D : CartierDivisor X) (_e : Nonempty (cartierSheaf X D ≅ L.sheaf)) : Prop :=
  firstChernChowClass X k hLF hDim hDesc L hRep =
    weilToChowOnDivisors X k hDim
      (cartierWeilDivisor X D (cartierCoefficient_locallyFinite_of_principal X hLF D))

/-- Isomorphic actual line bundles have the same constructed first Chern class.
[source] Stacks02SI; Stacks02SE; Mathlib401d
[locator] Stacks Definition 42.24.1; dependence only on the Picard class
[relation] well_definedness_dependency
[status] statement; proposition defined, no proof supplied.
[scope] Equality concerns constructed Chow classes and has no arbitrary class-valued function as input.
-/
def firstChernChowIsoInvariantStatement (k : ℕ)
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (hDim : ∀ D : AlgebraicCycle.weilDivisors X ℤ,
      (D : AlgebraicCycle X ℤ) ∈ cyclesOfDimension X k)
    (hDesc : weilChowDescentStatement X k hLF hDim)
    (L M : LineBundle X) (hL : lineBundleCartierRepresentationStatement X L)
    (hM : lineBundleCartierRepresentationStatement X M) (_e : Nonempty (L.sheaf ≅ M.sheaf)) : Prop :=
  firstChernChowClass X k hLF hDim hDesc L hL = firstChernChowClass X k hLF hDim hDesc M hM

/-- The actual cotangent Chern class capped with the fundamental class of a family base.
[source] Przyjalkowski2018v2; Stacks02SI; Stacks02SE; Mathlib401d
[locator] Definition 2.2 and Stacks Definition 42.24.1
[relation] actual_chern_class_construction
[status] definition
[scope] Integral locally Noetherian test-family base only. This does not assert the global moduli-stack psi class or any virtual integration.
-/
def familyPsiChowClass {Y : Scheme.{0}} {sY : Y ⟶ complexBase} {n : ℕ}
    (F : MarkedMapFamily sY n) [IsIntegral F.base] [IsLocallyNoetherian F.base]
    (k : ℕ) (hLF : ∀ f : F.base.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (hDim : ∀ D : AlgebraicCycle.weilDivisors F.base ℤ,
      (D : AlgebraicCycle F.base ℤ) ∈ cyclesOfDimension F.base k)
    (hDesc : weilChowDescentStatement F.base k hLF hDim)
    (i : Fin n) (h : IsLocallyRankOne F.base (familyCotangentSheaf F i))
    (hRep : familyPsiCartierRepresentationStatement F i h) : ChowGroup F.base k :=
  firstChernChowClass F.base k hLF hDim hDesc (familyPsiLineBundle F i h) hRep

/-- On a proper integral curve, the degree of an actual line bundle is constructed from its Chern cycle.
[source] Stacks02SI; Stacks0AZ2; Mathlib401d
[locator] Stacks 42.24 and 42.41; degree of a divisor class
[relation] actual_numerical_construction
[status] definition
[scope] A classical scheme-theoretic line-bundle degree. It is not a Gromov--Witten invariant and uses no virtual class.
-/
def lineBundleDegree (s : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper s]
    (hLF : ∀ f : X.functionFieldˣ, LocallyFiniteSupport (orderFunction f))
    (hDim : ∀ D : AlgebraicCycle.weilDivisors X ℤ,
      (D : AlgebraicCycle X ℤ) ∈ cyclesOfDimension X 0)
    (hDesc : weilChowDescentStatement X 0 hLF hDim)
    (hDegree : degreeDescendsStatement s)
    (L : LineBundle X) (hRep : lineBundleCartierRepresentationStatement X L) : ℤ :=
  chowZeroDegree s hDegree (firstChernChowClass X 0 hLF hDim hDesc L hRep)

end Toric.PrzyjalkowskiChernChowStatements
