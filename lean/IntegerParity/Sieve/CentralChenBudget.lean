import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Goldbach.CentralChenBudget

noncomputable def balancedVolume : ℝ := Real.log (21 / 19 : ℝ)
noncomputable def remainingVolume : ℝ := Real.log 5 - balancedVolume

private theorem log_five_lt : Real.log 5 < (161 / 100 : ℝ) := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).2
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (x := 161 / 100) (by norm_num) 9)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

private theorem log_ratio_lt : balancedVolume < (1001 / 10000 : ℝ) := by
  unfold balancedVolume
  apply (Real.log_lt_iff_lt_exp (by norm_num)).2
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (x := 1001 / 10000) (by norm_num) 5)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

theorem margin : 4 * balancedVolume + (26 / 25) * remainingVolume + 9 / 1000 <
    (99 / 50 : ℝ) := by
  unfold remainingVolume
  linarith only [log_five_lt, log_ratio_lt]

theorem prime_mass {G B M U errB errM : ℝ} (hU : 0 < U)
    (hTotal : (99 / 50) * U ≤ G + B + M)
    (hB : B ≤ 4 * balancedVolume * U + errB)
    (hM : M ≤ (26 / 25) * remainingVolume * U + errM) :
    (9 / 1000) * U < G + errB + errM := by
  have h := mul_lt_mul_of_pos_right margin hU
  linarith only [h, hTotal, hB, hM]

#print axioms margin
#print axioms prime_mass

end Goldbach.CentralChenBudget
