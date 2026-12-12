import Std

namespace Goldbach.TrimmedModulus

theorem missed_shapes (low high large : Nat)
    (composite : 2 ≤ low + high + large)
    (rough : low + high + large ≤ 4)
    (one_large : large ≤ 1)
    (large_room : large = 1 → 40 * low + 99 * high < 100)
    (no_large_min : large = 0 → 40 * low + 99 * high ≤ 200)
    (no_large_max : large = 0 → 199 < 41 * low + 100 * high) :
    (low = 1 ∧ high = 0 ∧ large = 1) ∨
    (low = 0 ∧ high + large = 2) ∨
    (low = 2 ∧ high = 0 ∧ large = 1) := by
  have casesLow : low = 0 ∨ low = 1 ∨ low = 2 ∨ low = 3 ∨ low = 4 := by omega
  rcases casesLow with h | h | h | h | h <;> subst low <;> omega

#print axioms missed_shapes

end Goldbach.TrimmedModulus
