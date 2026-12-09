module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace IsingDfinite

/-- Lower positive exponents give nonzero geometric denominators at a primitive root. -/
public theorem lowerOrderDenominatorNeZero {R : Type*} [CommRing R] {ζ : R} {j k : ℕ}
    (hζ : IsPrimitiveRoot ζ k) (hj : 0 < j) (hjk : j < k) : 1 - ζ ^ j ≠ 0 := by
  intro h
  exact hζ.pow_ne_one_of_pos_of_lt (Nat.ne_of_gt hj) hjk (sub_eq_zero.mp h).symm

end IsingDfinite
