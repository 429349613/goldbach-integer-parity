import IntegerParity.Buchstab.WuPublishedPsi

open MeasureTheory Set
namespace WuKernel
noncomputable section

private theorem log_cap : Real.log (1250/709:ℝ) ≤ 709/1250 := by
  have h₁ := log_upper (x:=1/3) (by norm_num)
  have h₂ := log_upper (x:=3*1250/(4*709)-1) (by norm_num)
  have hsplit : (1250/709:ℝ)=(1+1/3)*(1+(3*1250/(4*709)-1)) := by norm_num
  rw [hsplit,Real.log_mul (by norm_num) (by norm_num)]
  linarith only [h₁,h₂]

theorem buchstab_cap {W : ℝ → ℝ} (h : BuchstabData W) {t : ℝ} (ht : 2≤t) :
    W t ≤ 709/1250 := by
  apply buchstab_upper_of_start h _ ht
  intro x hl hu
  rw [h.start x hl hu]
  apply (div_le_iff₀ (by linarith : 0<x)).mpr
  have xp : 0<x-1 := by linarith
  have hy : 0<(709/1250)*(x-1) := by positivity
  have heq : x-1=(1250/709)*((709/1250)*(x-1)) := by ring
  rw [heq,Real.log_mul (by norm_num) hy.ne']
  linarith only [log_cap,Real.log_le_sub_one_of_pos hy]

private theorem scale_triple (c a b φ : ℝ) (W : ℝ → ℝ) :
    buchstabTriple a b φ (fun x => c*W x) = c*buchstabTriple a b φ W := by
  simp only [buchstabTriple,mul_div_assoc,intervalIntegral.integral_const_mul]

theorem sharperRemainder {W : ℝ → ℝ} (h : BuchstabData W) :
    publishedRemainder W ≤ (2127/2500:ℝ)*(6091/1000000) := by
  apply csSup_le (nonempty_Ici.image _)
  rintro _ ⟨φ,hφ,rfl⟩
  have hbound := wu_buchstab_triple_bound (fun x => (2500/2127:ℝ)*W x) hφ (by
    intro x hx
    have hh := buchstab_cap h (show 2≤x by linarith)
    linarith only [hh])
  rw [scale_triple] at hbound
  change buchstabTriple (1/wuV) (1/wuS) φ W ≤ _
  linarith only [hbound, remainder_bound]

theorem sharper_buchstab_psi : (59177772/10000000000:ℝ) ≤
    -integralA+integralB-publishedRemainder buchstab := by
  have ha : integralA ≤ (41851/1000000:ℝ) := a_bound
  linarith only [ha,b_bound,sharperRemainder buchstab_data]

end
end WuKernel
#print axioms WuKernel.sharper_buchstab_psi
