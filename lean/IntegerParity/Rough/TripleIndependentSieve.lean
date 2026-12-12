import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic

namespace TripleIndependentSieve

theorem exp_gamma_lower : (17/10 : ℝ) < Real.exp Real.eulerMascheroniConstant := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 10
  have hh : (harmonic 10 : ℝ) = 7381/2520 := by norm_num [harmonic, Finset.sum_range_succ]
  change (harmonic 10 : ℝ) - Real.log ((10:ℝ)+1) < _ at h
  rw [hh] at h
  norm_num at h
  have he := Real.exp_lt_exp.mpr h
  rw [Real.exp_sub, Real.exp_log (by norm_num : 0 < (11:ℝ))] at he
  have hsum := Real.sum_le_exp_of_nonneg (x := (7381/2520:ℝ)) (by norm_num) 14
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
  linarith only [he, hsum]

theorem log_three_halves_lower : (101/250:ℝ) ≤ Real.log (3/2) := by
  apply (Real.le_log_iff_exp_le (by norm_num)).mpr
  have he := Real.exp_bound_div_one_sub_of_interval (x:=(101:ℝ)/(250*128)) (by norm_num) (by norm_num)
  have hp := pow_le_pow_left₀ (Real.exp_pos _).le he 128
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp ⊢
  linarith only [hp]

theorem simultaneous_level_one_cap {I : ℝ}
    (hI : 9550288/10000000 * Real.log (3/2) ≤ I) :
    (2623/10000 : ℝ) < (2/5) * Real.exp Real.eulerMascheroniConstant * I := by
  have hI' : (9550288/10000000 : ℝ)*(101/250) ≤ I :=
    (mul_le_mul_of_nonneg_left log_three_halves_lower (by norm_num)).trans hI
  have hm := mul_le_mul exp_gamma_lower.le hI' (by norm_num) (Real.exp_pos _).le
  linarith only [hm]

#print axioms simultaneous_level_one_cap

end TripleIndependentSieve
