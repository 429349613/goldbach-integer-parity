import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Goldbach.WindowRichert

theorem weight_nonpos {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hcard : 15 ≤ s.card) (hsize : ∑ i ∈ s, x i ≤ (27 / 2 : ℝ)) :
    1 - (2 / 3 : ℝ) * ∑ i ∈ s, max 0 (1 - x i) ≤ 0 := by
  have hsum := Finset.sum_le_sum (s := s)
    (fun i _ => le_max_right (0 : ℝ) (1 - x i))
  rw [Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hc : (15 : ℝ) ≤ s.card := by exact_mod_cast hcard
  linarith

theorem parameter_slack :
    (11 / 24 : ℝ) < 459 / 1000 ∧
    (459 / 1000 : ℝ) + 409 / 10000 < 1 / 2 ∧
    ((13 / 24 : ℝ) / ((99 / 100) * (409 / 10000))) < 27 / 2 := by
  norm_num

theorem bracket_pos : 0 < Real.log 3 - (2 / 3 : ℝ) * Real.log 4 := by
  have h : Real.log ((4 : ℝ)^2) < Real.log ((3 : ℝ)^3) := by
    apply Real.log_lt_log <;> norm_num
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith

#print axioms weight_nonpos
#print axioms parameter_slack
#print axioms bracket_pos

end Goldbach.WindowRichert
