module
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Affine coordinate rings (§1.0)

The ground field is arbitrary unless algebraic closedness is required.
`CoordinateRing` is the quotient by the vanishing ideal, not by an arbitrary
possibly nonradical ideal defining the same zero set.
-/

@[expose] public noncomputable section

namespace Toric

variable {k : Type*} [Field k] {ι : Type*}

abbrev CoordinateRing (V : Set (ι → k)) :=
  MvPolynomial ι k ⧸ MvPolynomial.vanishingIdeal k V

theorem vanishing_zeroLocus [Finite ι] [IsAlgClosed k]
    (I : Ideal (MvPolynomial ι k)) :
    MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus k I) = I.radical :=
  MvPolynomial.vanishingIdeal_zeroLocus_eq_radical I

theorem vanishing_zeroLocus_prime [Finite ι] [IsAlgClosed k]
    (I : Ideal (MvPolynomial ι k)) [I.IsPrime] :
    MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus k I) = I := by
  exact MvPolynomial.IsPrime.vanishingIdeal_zeroLocus I

theorem coordinateRing_isDomain (V : Set (ι → k))
    [(MvPolynomial.vanishingIdeal k V).IsPrime] :
    IsDomain (CoordinateRing V) := inferInstance

end Toric
