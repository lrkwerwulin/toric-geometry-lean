module

public import Toric.FullBook.AbstractVarieties
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# CLS §3.0: fiber products, reduction and ramified fibers

The book's classical fiber product uses a reduced coordinate ring. The scheme
fiber product retains the full tensor product, including nilpotents. Both rings
and the canonical map between their spectra are constructed explicitly.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace Toric.FullBook.FiberProducts

universe u

/-- [source] CLS2011 [locator] equation (3.0.5), p.103.
[relation] the literal set-theoretic fiber product of the given maps.
[status] definition [scope] equality is in the given base, not in an unrelated replacement space. -/
abbrev Points {X Y S : Type u} (f : X → S) (g : Y → S) :=
  {p : X × Y // f p.1 = g p.2}

/-- [source] CLS2011 [locator] fiber-product universal mapping property, pp.103--104.
[relation] the actual map induced by a compatible pair.
[status] construction [scope] defined pointwise using the supplied commutativity equality. -/
def lift {X Y S W : Type u} (f : X → S) (g : Y → S)
    (a : W → X) (b : W → Y) (h : ∀ w, f (a w) = g (b w)) : W → Points f g :=
  fun w => ⟨(a w,b w),h w⟩

/-- [source] CLS2011 [locator] fiber-product universal mapping property, pp.103--104.
[relation] the constructed compatible map is the unique map with its two prescribed projections.
[status] proved construction [scope] the set-level property; the variety-level property remains separate. -/
theorem lift_unique {X Y S W : Type u} (f : X → S) (g : Y → S)
    (a : W → X) (b : W → Y) (h : ∀ w, f (a w) = g (b w)) :
    ∃! l : W → Points f g, (∀ w, (l w).val.1 = a w) ∧ (∀ w, (l w).val.2 = b w) := by
  refine ⟨lift f g a b h, ⟨fun _ => rfl,fun _ => rfl⟩, ?_⟩
  intro l hl
  funext w
  exact Subtype.ext (Prod.ext (hl.1 w) (hl.2 w))

/-- [source] CLS2011 [locator] intersections as fiber products, p.103.
[relation] the actual fiber product of inclusions is canonically equivalent to the intersection.
[status] construction [scope] arbitrary subsets of the same set. -/
def intersectionEquiv {S : Type u} (A B : Set S) :
    Points (fun x : A => (x : S)) (fun y : B => (y : S)) ≃ (A ∩ B : Set S) where
  toFun p := ⟨p.val.1.val,p.val.1.property, by
    change p.val.1.val ∈ B
    have h : p.val.1.val = p.val.2.val := p.property
    rw [h]
    exact p.val.2.property⟩
  invFun x := ⟨(⟨x.val,x.property.1⟩,⟨x.val,x.property.2⟩),rfl⟩
  left_inv p := by apply Subtype.ext; apply Prod.ext; rfl; exact Subtype.ext p.property
  right_inv _ := rfl

/-- [source] CLS2011 [locator] ordinary fibers as fiber products, p.103.
[relation] base change along the one-point map at s yields exactly the fiber of f over s.
[status] construction [scope] arbitrary maps of sets, with no topology assumed. -/
def fiberEquiv {X S : Type u} (f : X → S) (s : S) :
    Points f (fun _ : PUnit.{u+1} => s) ≃ {x : X // f x = s} where
  toFun p := ⟨p.val.1,p.property⟩
  invFun x := ⟨(x.val,PUnit.unit),x.property⟩
  left_inv p := by cases p with | mk p hp => cases p with | mk x y => cases y; rfl
  right_inv _ := rfl

/-- [source] CLS2011 [locator] ordinary products as fiber products, p.103.
[relation] the actual fiber product over a one-point base is the product.
[status] construction [scope] no separation hypothesis. -/
def productEquiv (X Y : Type u) :
    Points (fun _ : X => PUnit.unit) (fun _ : Y => PUnit.unit) ≃ X × Y where
  toFun p := p.val
  invFun p := ⟨p,rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- [source] CLS2011 [locator] affine fiber products, p.104; Stacks, schemes.tex, affine fiber products.
[relation] the actual tensor-product coordinate algebra of the scheme fiber product.
[status] construction [scope] no reduction or reducedness hypothesis is imposed. -/
abbrev TensorRing (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] := A ⊗[R] B

/-- [source] CLS2011 [locator] ideal N of all nilpotents, p.104.
[relation] the actual nilradical of the tensor-product ring.
[status] definition [scope] the ideal is defined intrinsically, not supplied as arbitrary data. -/
def nilpotents (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] : Ideal (TensorRing R A B) := nilradical (TensorRing R A B)

/-- [source] CLS2011 [locator] classical affine fiber-product coordinate ring, p.104.
[relation] the actual tensor product modulo all nilpotents.
[status] construction [scope] this differs from the scheme tensor ring when nilpotents occur. -/
abbrev ReducedTensorRing (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] := TensorRing R A B ⧸ nilpotents R A B

/-- [source] CLS2011 [locator] passage from scheme to classical fiber product, p.104.
[relation] the canonical quotient ring homomorphism removing nilpotents.
[status] construction [scope] its direction is contravariant to the induced map of spectra. -/
def reduction (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] : TensorRing R A B →+* ReducedTensorRing R A B :=
  Ideal.Quotient.mk (nilpotents R A B)

/-- [source] CLS2011 [locator] scheme fiber products, p.104.
[relation] the actual spectrum of the unreduced tensor product.
[status] construction [scope] includes nonclosed scheme points and infinitesimal structure. -/
def scheme (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] : Scheme := Spec (CommRingCat.of (TensorRing R A B))

/-- [source] CLS2011 [locator] reduced fiber products, p.104.
[relation] the spectrum of the actual reduced tensor-product ring.
[status] construction [scope] the classical complex points are a separate realization. -/
def reducedScheme (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] : Scheme := Spec (CommRingCat.of (ReducedTensorRing R A B))

/-- [source] CLS2011 [locator] passage to the reduced fiber product, p.104.
[relation] the actual canonical morphism induced by the nilradical quotient.
[status] construction [scope] source is the reduced spectrum and target is the unreduced spectrum. -/
def reductionMap (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] : reducedScheme R A B ⟶ scheme R A B :=
  Spec.map (CommRingCat.ofHom (reduction R A B))

/-- [source] CLS2011 [locator] affine scheme fiber-product formula, p.104.
[relation] Mathlib's actual categorical pullback is canonically isomorphic to the tensor spectrum.
[status] proved construction [scope] this is a scheme isomorphism, with no quotient by the nilradical. -/
def schemePullbackIso (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B))) ≅ scheme R A B :=
  pullbackSpecIso R A B

open Toric.CLS.Chapter01

/-- [source] CLS2011 [locator] classical affine fiber products, pp.103--104.
[relation] the actual fiber-product locus in the concatenated affine coordinates.
[status] definition [scope] points are pairs with equal images under the specified maps. -/
def affineLocus {n m s : ℕ} (V : Set (Fin n → ℂ)) (W : Set (Fin m → ℂ))
    (S : Set (Fin s → ℂ)) (f : V → S) (g : W → S) : Set (Fin (n+m) → ℂ) :=
  {z | ∃ (x : V) (y : W), z = Fin.append x.val y.val ∧ f x = g y}

/-- [source] CLS2011 [locator] equation (3.0.5), p.103.
[relation] a literal fiber-product pair determines its point in affine coordinates.
[status] construction [scope] the map uses the actual two coordinate blocks. -/
def affinePoint {n m s : ℕ} (V : Set (Fin n → ℂ)) (W : Set (Fin m → ℂ))
    (S : Set (Fin s → ℂ)) (f : V → S) (g : W → S) (p : Points f g) :
    affineLocus V W S f g :=
  ⟨Fin.append p.val.1.val p.val.2.val,p.val.1,p.val.2,rfl,p.property⟩

/-- [source] CLS2011 [locator] affine fiber-product construction, p.104.
[relation] the specified polynomial maps have an algebraic fiber-product locus.
[status] statement; unproved [scope] the literal locus, not an arbitrarily supplied affine variety. -/
def affineLocusStatement {n m s : ℕ} (V : Set (Fin n → ℂ)) (W : Set (Fin m → ℂ))
    (S : Set (Fin s → ℂ)) (f : V → S) (g : W → S) : Prop :=
  IsAffineVariety V → IsAffineVariety W → IsAffineVariety S →
    PolynomialMapOn V S f → PolynomialMapOn W S g → IsAffineVariety (affineLocus V W S f g)

/-- [source] CLS2011 [locator] reduced tensor-product coordinate-ring formula, p.104.
[relation] the actual coordinate ring of the literal affine locus is the nilradical quotient, compatibly with C and both projections.
[status] statement; unproved [scope] the two base algebra structures must realize the given point maps by evaluation. -/
def coordinateComparisonStatement {n m s : ℕ}
    (V : Set (Fin n → ℂ)) (W : Set (Fin m → ℂ)) (S : Set (Fin s → ℂ))
    [Algebra (CoordinateRing S) (CoordinateRing V)]
    [Algebra (CoordinateRing S) (CoordinateRing W)] (f : V → S) (g : W → S) : Prop :=
  IsAffineVariety V → IsAffineVariety W → IsAffineVariety S →
    PolynomialMapOn V S f → PolynomialMapOn W S g →
    (∀ (x : V) (a : CoordinateRing S),
      coordinateEvaluation V x (algebraMap (CoordinateRing S) (CoordinateRing V) a) =
        coordinateEvaluation S (f x) a) →
    (∀ (y : W) (a : CoordinateRing S),
      coordinateEvaluation W y (algebraMap (CoordinateRing S) (CoordinateRing W) a) =
        coordinateEvaluation S (g y) a) →
    ∃ e : CoordinateRing (affineLocus V W S f g) ≃+*
        ReducedTensorRing (CoordinateRing S) (CoordinateRing V) (CoordinateRing W),
      (∀ c : ℂ, e (algebraMap ℂ _ c) =
        reduction _ _ _ ((algebraMap ℂ (CoordinateRing V) c) ⊗ₜ[CoordinateRing S] 1)) ∧
      (∀ (p : Points f g) (a : CoordinateRing V),
        coordinateEvaluation _ (affinePoint V W S f g p)
          (e.symm (reduction _ _ _ (a ⊗ₜ[CoordinateRing S] 1))) =
        coordinateEvaluation V p.val.1 a) ∧
      (∀ (p : Points f g) (b : CoordinateRing W),
        coordinateEvaluation _ (affinePoint V W S f g p)
          (e.symm (reduction _ _ _ (1 ⊗ₜ[CoordinateRing S] b))) =
        coordinateEvaluation W p.val.2 b)

/-- [source] CLS2011 [locator] Exercise 3.0.9, p.105.
[relation] the actual quadratic fiber equation y^2-a in C[y].
[status] definition [scope] its special fiber at zero has the double-root equation y^2. -/
def quadraticIdeal (a : ℂ) : Ideal (Polynomial ℂ) :=
  Ideal.span {Polynomial.X ^ 2 - Polynomial.C a}

/-- [source] CLS2011 [locator] Exercise 3.0.9, p.105.
[relation] the actual quotient C[y]/(y^2-a).
[status] construction [scope] it retains the nilpotent class of y when a=0. -/
abbrev QuadraticFiber (a : ℂ) := Polynomial ℂ ⧸ quadraticIdeal a

/-- [source] CLS2011 [locator] Exercise 3.0.9(a), p.105.
[relation] the actual coordinate class of y in the fiber algebra.
[status] construction [scope] nonzero nilpotence at zero is asserted separately. -/
def fiberCoordinate (a : ℂ) : QuadraticFiber a := Ideal.Quotient.mk (quadraticIdeal a) Polynomial.X

/-- [source] CLS2011 [locator] Exercise 3.0.9(a), p.105.
[relation] the actual parabola ideal y^2-x in C[x,y].
[status] definition [scope] coordinate zero is x and coordinate one is y. -/
def parabolaIdeal : Ideal (MvPolynomial (Fin 2) ℂ) :=
  Ideal.span {MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0}

/-- [source] CLS2011 [locator] Exercise 3.0.9(a), p.105.
[relation] the actual quotient presentation C[x,y]/(y^2-x).
[status] construction [scope] its map from C[x] is specified below. -/
abbrev ParabolaRing := MvPolynomial (Fin 2) ℂ ⧸ parabolaIdeal

/-- [source] CLS2011 [locator] the projection to the x-axis in Exercise 3.0.9.
[relation] pullback sends the base coordinate to the actual x-coordinate class.
[status] construction [scope] this is the ring map defining the base change. -/
def parabolaBaseMap : Polynomial ℂ →+* ParabolaRing :=
  (Ideal.Quotient.mk parabolaIdeal).comp (Polynomial.aeval (MvPolynomial.X (0 : Fin 2))).toRingHom

/-- [source] CLS2011 [locator] Exercise 3.0.9, p.105.
[relation] the coordinate algebra of the base point a is C[x]/(x-a).
[status] construction [scope] the natural C[x]-algebra structure is the quotient map. -/
abbrev BasePoint (a : ℂ) := Polynomial ℂ ⧸ Ideal.span {Polynomial.X - Polynomial.C a}

/-- [source] CLS2011 [locator] displayed tensor products in Exercise 3.0.9.
[relation] the actual base-change tensor ring of the parabola projection over a.
[status] construction [scope] the right algebra action uses parabolaBaseMap, not an arbitrary instance. -/
abbrev BaseChangedFiber (a : ℂ) :=
  letI : Algebra (Polynomial ℂ) ParabolaRing := parabolaBaseMap.toAlgebra
  BasePoint a ⊗[Polynomial ℂ] ParabolaRing

/-- [source] CLS2011 [locator] complex-algebra structure of Exercise 3.0.9.
[relation] the actual complex scalar map into the constructed base-change ring.
[status] construction [scope] written explicitly so scalar compatibility is part of the comparison below. -/
def baseChangedScalar (a c : ℂ) : BaseChangedFiber a :=
  letI : Algebra (Polynomial ℂ) ParabolaRing := parabolaBaseMap.toAlgebra
  Algebra.TensorProduct.includeLeftRingHom (algebraMap ℂ (BasePoint a) c)

/-- [source] CLS2011 [locator] both displayed tensor-product identifications in Exercise 3.0.9.
[relation] the actual tensor ring is identified with C[y]/(y^2-a), preserving complex scalars.
[status] statement; unproved [scope] valid also at a=0, before any nilradical quotient is taken. -/
def quadraticBaseChangeStatement (a : ℂ) : Prop :=
  ∃ e : BaseChangedFiber a ≃+* QuadraticFiber a,
    ∀ c : ℂ, e (baseChangedScalar a c) = algebraMap ℂ (QuadraticFiber a) c

/-- [source] CLS2011 [locator] Exercise 3.0.9(a), p.105.
[relation] the constructed zero-fiber algebra has a nonzero square-zero coordinate.
[status] statement; unproved [scope] states nonreducedness, rather than silently replacing the fiber by a point. -/
def doublePointStatement : Prop := fiberCoordinate 0 ≠ 0 ∧ fiberCoordinate 0 ^ 2 = 0

/-- [source] CLS2011 [locator] Exercise 3.0.9(b), p.105.
[relation] each nonzero quadratic fiber splits into two complex points and is reduced.
[status] statement; unproved [scope] the displayed isomorphism respects complex scalars. -/
def nonzeroFiberStatement (a : ℂ) : Prop :=
  a ≠ 0 → Nonempty (QuadraticFiber a ≃ₐ[ℂ] ℂ × ℂ) ∧ IsReduced (QuadraticFiber a)

/-- [source] CLS2011 [locator] nilradical quotient in the affine fiber-product formula, p.104.
[relation] the explicitly constructed quotient ring is reduced.
[status] statement; unproved [scope] arbitrary commutative base algebras. -/
def reducedTensorStatement (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] : Prop := IsReduced (ReducedTensorRing R A B)

end Toric.FullBook.FiberProducts
