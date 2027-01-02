import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace RoughFifthFourFactor

def pairSum (a b c d : ℝ) : ℝ :=
  a*b + a*c + a*d + b*c + b*d + c*d

theorem pairSum_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) : 0 ≤ pairSum a b c d := by
  unfold pairSum
  positivity

theorem pairSum_le {a b c d : ℝ} (h : a+b+c+d = 1) :
    pairSum a b c d ≤ 3/8 := by
  have hs : (a+b+c+d)^2 = 1 := by rw [h]; norm_num
  unfold pairSum
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]

theorem product_lower {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h : a+b+c+d = 1) :
    2 + pairSum a b c d ≤ (1+a)*(1+b)*(1+c)*(1+d) := by
  unfold pairSum
  nlinarith [mul_nonneg (mul_nonneg ha hb) hc, mul_nonneg (mul_nonneg ha hb) hd,
    mul_nonneg (mul_nonneg ha hc) hd, mul_nonneg (mul_nonneg hb hc) hd,
    mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc) hd]

theorem reciprocal_majorant {v : ℝ} (lo : 0 ≤ v) (hi : v ≤ 3/8) :
    1 / (2 + v) ≤ 1/2 - 4*v/19 := by
  apply (div_le_iff₀ (by linarith : 0 < 2 + v)).2
  nlinarith [mul_nonneg lo (show 0 ≤ 3 - 8*v by linarith)]

theorem moment_constants :
    (1/6 : ℚ) * (1/2 - 1 + 3/4 - 1/5) = 1/120 ∧
    (6 : ℚ) * (1/120) / (1/6) = 3/10 ∧
    ((5 : ℚ)^4 / 5^3) / 24 / 6 = 5/144 := by
  norm_num

theorem volume_constant :
    (5/144 : ℚ) * (1/2 - 4/19*(3/10)) = 83/5472 := by norm_num

theorem upper_bound_of_moment {I : ℝ}
    (h : I ≤ (5/144) * (1/2 - 4/19*(3/10))) :
    I ≤ 83/5472 := by norm_num at h ⊢; exact h

#print axioms reciprocal_majorant
#print axioms upper_bound_of_moment

end RoughFifthFourFactor
