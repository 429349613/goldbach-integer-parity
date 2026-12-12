import Std

namespace RoughFifthProductBudget

private def alpha : Rat := 1 / 5
private def lo : Rat := 251 / 600
private def hi : Rat := 33 / 50
private def kUpper : Rat := (41 / 20) / (2 * (1 / 5 + 1 / 375))
private def lowArea (x : Rat) : Rat := x^2 / 4 - x^3 / 6 + x^4 / 8

theorem low_check :
    kUpper * lowArea ((lo - 2*alpha)/alpha) / (1-lo)^2 < 297 / 10000 := by decide +kernel

theorem high_check :
    9 * kUpper * ((3/4) * (2/3-hi)^2) / (2*hi-1)^2 < 149 / 10000 := by decide +kernel

theorem archived_band_gain :
    lowArea (1/12) = 91 / 55296 ∧ 25 * lowArea (1/12) < 1 / 24 := by decide +kernel

theorem frozen_of_middle {M triples low middle high rep : Nat}
    (hsplit : triples ≤ low + middle + high + rep)
    (hl : 10000 * low ≤ 297 * M) (hh : 10000 * high ≤ 149 * M)
    (hr : 10000 * rep ≤ 4 * M) (hm : 200 * middle ≤ 51 * M) :
    10 * triples ≤ 3 * M := by omega

end RoughFifthProductBudget

#print axioms RoughFifthProductBudget.low_check
#print axioms RoughFifthProductBudget.high_check
#print axioms RoughFifthProductBudget.archived_band_gain
#print axioms RoughFifthProductBudget.frozen_of_middle
