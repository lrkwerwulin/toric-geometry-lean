module

public import Toric.FullBook.FiveRayFans

/-! # The SAME original character cokernel for all three five-ray fans -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 3

open Toric
open scoped BigOperators TensorProduct Classical

namespace Toric.FullBook.FiveRayClassSpace

/-- [source] CLS2011 [locator] the common class group in Example 6.4.12, using Theorem4.1.3.
[relation] the FIXED original integral character-to-five-ray coefficient homomorphism.
[status] construction [scope] depends ONLY on the exact original five vectors, not on a chosen triangulation or an abstract group. -/
def principal : Lattice 3 →+ (Fin 5 → ℤ) where
  toFun m i := pairing m (FiveRayFans.ray i)
  map_zero' := by ext i; simp [pairing]
  map_add' m l := by ext i; simp [pairing, add_mul, Finset.sum_add_distrib]

/-- [source] CLS2011 [locator] same class group for Sigma,Sigma-prime,Sigma-zero in Example6.4.12.
[relation] the ACTUAL quotient of original integer five-ray coefficients by the original character range.
[status] construction [scope] geometric comparison to EACH original scheme Weil class group is supplied separately, not assumed by a shared name. -/
abbrev Class := (Fin 5 → ℤ) ⧸ principal.range

/-- [source] CLS2011 [locator] original coefficient classes in Example6.4.12.
[relation] the native quotient map onto the SAME original character cokernel.
[status] construction [scope] all three fans use exactly this fixed map. -/
def classMap : (Fin 5 → ℤ) →+ Class := QuotientAddGroup.mk' principal.range

/-- [source] CLS2011 [locator] original [D_1],[D_2] coordinates in Example6.4.12.
[relation] the exact original coefficient coordinate homomorphism (2a0+a1+a3,2a0+a2+a4).
[status] construction [scope] obtained from original character relations; it is not chosen from a desired nef cone. -/
def coordinates : (Fin 5 → ℤ) →+ Lattice 2 where
  toFun a := ![2 * a 0 + a 1 + a 3, 2 * a 0 + a 2 + a 4]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' a b := by ext i; fin_cases i <;> simp <;> ring

/-- [source] CLS2011 [locator] the original coefficient class relations behind Example6.4.12.
[relation] every ORIGINAL principal character has ZERO original two-coordinate vector.
[status] proved [scope] direct integer calculation in the original fixed ray matrix. -/
theorem coordinates_principal (m : Lattice 3) : coordinates (principal m) = 0 := by
  ext i
  fin_cases i <;> norm_num [coordinates, principal, pairing, FiveRayFans.ray, Fin.sum_univ_succ] <;> ring

/-- [source] CLS2011 [locator] common original class coordinates in Example6.4.12.
[relation] the FIXED original coordinate homomorphism descends to the SAME actual integer character cokernel.
[status] proved construction [scope] well-definedness follows from the proved original principal calculation. -/
def classCoordinates : Class →+ Lattice 2 :=
  QuotientAddGroup.lift principal.range coordinates (by
    rintro a ⟨m, rfl⟩
    exact coordinates_principal m)

/-- [source] CLS2011 [locator] a[D_1]+b[D_2] in Example6.4.12.
[relation] the exact ORIGINAL coefficient representative (0,a,b,0,0).
[status] construction [scope] integer class coordinates are fixed before any Cartier/Picard assertion. -/
def basisCoefficients : Lattice 2 →+ (Fin 5 → ℤ) where
  toFun x := ![0, x 0, x 1, 0, 0]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp

/-- [source] CLS2011 [locator] original common classes [D_1],[D_2] in Example6.4.12.
[relation] the FIXED original integer linear combination in the SAME original coefficient quotient.
[status] construction [scope] the basis property is proved below, rather than being an unspecified chosen equivalence. -/
def basisMap : Lattice 2 →+ Class := classMap.comp basisCoefficients

/-- [source] CLS2011 [locator] original common class coordinates in Example6.4.12.
[relation] the ORIGINAL class-coordinate map recovers the two coefficients of EVERY original basis combination.
[status] proved [scope] identifies the exact original forward map. -/
theorem coordinates_basis (x : Lattice 2) : classCoordinates (basisMap x) = x := by
  ext i
  fin_cases i <;> simp [classCoordinates, basisMap, classMap, basisCoefficients, coordinates]

/-- [source] CLS2011 [locator] original character-cokernel calculation for Example6.4.12.
[relation] EVERY original coefficient vector differs from its fixed two-coordinate representative by this explicit ORIGINAL integral character.
[status] proved [scope] no Picard or geometric class-group identification is assumed. -/
theorem coefficient_residual (a : Fin 5 → ℤ) :
    a - basisCoefficients (coordinates a) = principal ![-a 0 - a 4, a 0 + a 3, -a 0] := by
  ext i
  fin_cases i <;> norm_num [basisCoefficients, coordinates, principal, pairing, FiveRayFans.ray,
    Fin.sum_univ_succ] <;> ring

/-- [source] CLS2011 [locator] original common class coordinates in Example6.4.12.
[relation] the actual quotient class of EVERY original five-entry vector equals its fixed original basis combination.
[status] proved [scope] equality is in the SAME actual coefficient quotient. -/
theorem class_basis_coordinates (a : Fin 5 → ℤ) : classMap a = basisMap (coordinates a) := by
  change (a : Class) = (basisCoefficients (coordinates a) : Class)
  apply (QuotientAddGroup.eq_iff_sub_mem).2
  exact ⟨![-a 0 - a 4, a 0 + a 3, -a 0], (coefficient_residual a).symm⟩

/-- [source] CLS2011 [locator] original common class coordinates in Example6.4.12.
[relation] the fixed basis map recovers EVERY actual original coefficient class from its original coordinates.
[status] proved [scope] this concerns all quotient classes, not just selected ray representatives. -/
theorem basis_coordinates (q : Class) : basisMap (classCoordinates q) = q := by
  refine Quotient.inductionOn q ?_
  intro a
  exact (class_basis_coordinates a).symm

/-- [source] CLS2011 [locator] the same rank-two class group in Example6.4.12.
[relation] the actual common integer coefficient quotient is equivalent to Z squared by the ALREADY FIXED original class coordinates.
[status] proved construction [scope] both inverse identities are proved from actual original representatives. No arbitrary coordinate identification is selected. -/
def coordinateEquiv : Class ≃+ Lattice 2 where
  toFun := classCoordinates
  invFun := basisMap
  left_inv := basis_coordinates
  right_inv := coordinates_basis
  map_add' := classCoordinates.map_add

/-- [source] CLS2011 [locator] the common real class space of Example6.4.12.
[relation] the native real scalar extension of the SAME original integral character cokernel.
[status] construction [scope] actual sheaf-Picard spaces of the three different schemes are NOT identified with it by definition. -/
abbrev Space := ℝ ⊗[ℤ] Class

/-- [source] CLS2011 [locator] common real original [D_1],[D_2] coordinates in Example6.4.12.
[relation] the original two actual coefficient classes tensor one determine this FIXED real-linear combination map.
[status] construction [scope] it is independent of all three nef cones and fan phases. -/
def realBasisMap : (Fin 2 → ℝ) →ₗ[ℝ] Space :=
  Fintype.linearCombination ℝ ![(1 : ℝ) ⊗ₜ[ℤ] classMap (Pi.single 1 1),
    (1 : ℝ) ⊗ₜ[ℤ] classMap (Pi.single 2 1)]

/-- [source] CLS2011 [locator] the same original real class coordinates in Example6.4.12.
[relation] turn the fixed original real basis map into an equivalence using its exact bijectivity proof.
[status] construction conditional on the named original basis proof [scope] the map remains the original class combination, not a chosen unrelated plane. -/
def realBasisEquiv (hb : Function.Bijective realBasisMap) : (Fin 2 → ℝ) ≃ₗ[ℝ] Space :=
  LinearEquiv.ofBijective realBasisMap hb

/-- [source] CLS2011 [locator] the BOTH-even abstract group model in the displayed Picard line of Example6.4.12.
[relation] the FIXED original common-class homomorphism (a,b) maps to 2a[D1]+2b[D2].
[status] construction [scope] the source ABSTRACT group isomorphism to its range is retained separately from a stronger equality with the natural Picard image. -/
def bothEvenHom : Lattice 2 →+ Class where
  toFun x := basisMap ((2 : ℤ) • x)
  map_zero' := by simp
  map_add' x y := by simp only [smul_add, map_add]

/-- [source] CLS2011 [locator] the BOTH-even group displayed in Example6.4.12.
[relation] the ACTUAL additive subgroup of the SAME original coefficient quotient with both original coordinates even.
[status] construction [scope] gives the displayed model its inherited native group structure; an abstract Picard isomorphism to it is NOT refuted by the natural-image parity calculation. -/
def bothEvenSubgroup : AddSubgroup Class := bothEvenHom.range

/-- [source] CLS2011 [locator] the BOTH-even Picard model in Example6.4.12.
[relation] the exact underlying common-class subset of the original BOTH-even subgroup.
[status] construction [scope] NOT identified by definition with the natural phase0 Picard image. The source abstract isomorphism can still hold; only the stronger embedded-image reading is separated. -/
def bothEven : Set Class := bothEvenSubgroup

/-- [source] CLS2011 [locator] parity scope check for the automatic Picard line in Example6.4.12.
[relation] the ORIGINAL coefficient class [D_1] is NOT in the exact both-even common-class subset.
[status] proved [scope] this is an integer character-quotient calculation, not a refutation of the displayed ABSTRACT group isomorphism or a geometric Picard-surjectivity proof. -/
theorem ray1_not_bothEven : basisMap ![1, 0] ∉ bothEven := by
  rintro ⟨x, hx⟩
  change basisMap ((2 : ℤ) • x) = basisMap ![1, 0] at hx
  have he := congrArg (fun q => classCoordinates q 0) hx
  simp only [coordinates_basis] at he
  change 2 * x 0 = 1 at he
  omega

/-- [source] CLS2011 [locator] local Cartier computation from the original rays in Examples6.4.8,6.4.12.
[relation] the original D_1 local part is (0,1,0) on maximal cones containing ray1, and zero on the other original maximal cones.
[status] construction [scope] a derived exact coordinate calculation, not an additional displayed source formula. -/
def ray1Part (s : Finset (Fin 5)) : Lattice 3 := if 1 ∈ s then ![0, 1, 0] else 0

/-- [source] CLS2011 [locator] integral Cartier-character scope check for Example6.4.12.
[relation] the ORIGINAL coefficient vector D_1 satisfies ALL exact original maximal-cone integral ray equations.
[status] proved [scope] this concerns the stronger natural-image interpretation of the both-even line, not its abstract group isomorphism. No original-PDF correction or geometric Cartier comparison proof is claimed. -/
theorem ray1_maximal_equations : ∀ s ∈ FiveRayFans.maximalLabels 0,
    ∀ i ∈ s, pairing (ray1Part s) (FiveRayFans.ray i) = -(if i = 1 then (1 : ℤ) else 0) := by
  intro s hs i hi
  change s ∈ ({{0, 1, 2}, {0, 1, 4}, {0, 2, 3}, {0, 3, 4}, {1, 2, 4}, {2, 3, 4}} :
    Finset (Finset (Fin 5))) at hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases i <;> norm_num [ray1Part, FiveRayFans.ray, pairing, Fin.sum_univ_succ] at *

end Toric.FullBook.FiveRayClassSpace
