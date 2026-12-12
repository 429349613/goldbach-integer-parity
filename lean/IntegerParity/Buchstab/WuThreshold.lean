import IntegerParity.Buchstab.LogTaylor

namespace WuKernel

private theorem half_log_lower : (405464/1000000:ℝ) ≤ Real.log (3/2) := by
  have h₁ := log_lower (x:=1/5) (by norm_num)
  have h₂ := log_lower (x:=1/4) (by norm_num)
  have hsplit : (3/2:ℝ)=(1+1/5)*(1+1/4) := by norm_num
  rw [hsplit,Real.log_mul (by norm_num) (by norm_num)]
  linarith only [h₁,h₂]

private theorem fourth_log_lower : (223143/1000000:ℝ) ≤ Real.log (5/4) := by
  have h := log_lower (x:=1/4) (by norm_num)
  have hf : (5/4:ℝ) = 1+1/4 := by norm_num
  rw [hf]
  linarith only [h]

theorem wu_threshold : (1.0839:ℝ) <
    8/3*(Real.log (3/2)+(1/200)*Real.log (5/4)) := by
  linarith only [half_log_lower,fourth_log_lower]

theorem sharp_threshold : (1.08475:ℝ) <
    8/3*(Real.log (3/2)+(59177772/10000000000)*Real.log (5/4)) := by
  linarith only [half_log_lower,fourth_log_lower]

end WuKernel
#print axioms WuKernel.wu_threshold
#print axioms WuKernel.sharp_threshold
