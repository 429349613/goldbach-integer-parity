import Std

namespace RoughFifthGeometryCut

theorem pair_product_cube_le {r s t : Nat} (hrs : r ≤ s) (hst : s ≤ t) :
    (r * s) ^ 3 ≤ (r * s * t) ^ 2 := by
  have h : r * s ≤ t * t := Nat.mul_le_mul (Nat.le_trans hrs hst) hst
  calc
    (r * s) ^ 3 = (r * s) ^ 2 * (r * s) := by rw [Nat.pow_succ]
    _ ≤ (r * s) ^ 2 * (t * t) := Nat.mul_le_mul_left _ h
    _ = (r * s * t) ^ 2 := by simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]

theorem middle_square_window {N r s t K : Nat}
    (hst : s ≤ t) (hK : t ≤ K * s)
    (hleft : N < 3 * (r * s * t)) (hright : 3 * (r * s * t) < 2 * N) :
    N < 3 * r * K * s ^ 2 ∧ 3 * r * s ^ 2 < 2 * N := by
  have lower := Nat.mul_le_mul_left (3 * (r * s)) hst
  have upper := Nat.mul_le_mul_left (3 * (r * s)) hK
  constructor
  · apply Nat.lt_of_lt_of_le hleft
    simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using upper
  · apply Nat.lt_of_le_of_lt _ hright
    simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using lower

end RoughFifthGeometryCut

#print axioms RoughFifthGeometryCut.pair_product_cube_le
#print axioms RoughFifthGeometryCut.middle_square_window
