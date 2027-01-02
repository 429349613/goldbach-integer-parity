import IntegerParity.Buchstab.LogTaylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set
namespace WuKernel
noncomputable section

private def aPoly (x : ℝ) : ℝ :=
  x/2-x^2/2+5*x^3/12-x^4/3+4*x^5/15-13*x^6/60+151*x^7/840

private def aPrim (x : ℝ) : ℝ :=
  x^2/4-x^3/6+x^4/(48/5)-x^5/15+x^6/(45/2)-x^7/(420/13)+x^8/(6720/151)

private theorem aDeriv (x : ℝ) : HasDerivAt aPrim (aPoly x) x := by
  have h := ((hasDerivAt_pow 2 x).div_const 4).sub ((hasDerivAt_pow 3 x).div_const 6)
  have h := h.add ((hasDerivAt_pow 4 x).div_const (48/5))
  have h := h.sub ((hasDerivAt_pow 5 x).div_const 15)
  have h := h.add ((hasDerivAt_pow 6 x).div_const (45/2))
  have h := h.sub ((hasDerivAt_pow 7 x).div_const (420/13))
  have h := h.add ((hasDerivAt_pow 8 x).div_const (6720/151))
  convert h using 1
  · rfl
  · unfold aPoly
    norm_num
    ring

private theorem aMajor {x : ℝ} (hx : 0 ≤ x) : Real.log (1+x)/(2+x) ≤ aPoly x := by
  apply (div_le_iff₀ (by linarith)).2
  apply (log_upper hx).trans
  have e : aPoly x*(2+x) =
      x-x^2/2+x^3/3-x^4/4+x^5/5-x^6/6+x^7/7+151/840*x^8 := by
    unfold aPoly
    ring
  rw [e]
  exact le_add_of_nonneg_right (by positivity)

theorem a_bound :
    (∫ t in (2:ℝ)..(347/100-1), Real.log (t-1)/t) ≤ 41851/1000000 := by
  have hab : (2:ℝ) ≤ 347/100-1 := by norm_num
  have hp : Continuous (fun t : ℝ => aPoly (t-2)) := by unfold aPoly; fun_prop
  have hf : ContinuousOn (fun t : ℝ => Real.log (t-1)/t) (Icc 2 (347/100-1)) := by
    apply ContinuousOn.div
    · apply ContinuousOn.log (continuousOn_id.sub continuousOn_const)
      intro t ht
      change t-1 ≠ 0
      linarith [ht.1]
    · exact continuousOn_id
    · intro t ht
      change t ≠ 0
      linarith [ht.1]
  calc
    _ ≤ ∫ t in (2:ℝ)..(347/100-1), aPoly (t-2) := by
      apply intervalIntegral.integral_mono_on hab
        ((uIcc_of_le hab ▸ hf).intervalIntegrable)
        (hp.intervalIntegrable _ _)
      intro t ht
      convert aMajor (x:=t-2) (by linarith [ht.1]) using 1
      ring_nf
    _ = aPrim (347/100-1-2) - aPrim (2-2) := by
      have hd (t : ℝ) (_ : t ∈ uIcc (2:ℝ) (347/100-1)) :
          HasDerivAt (fun y => aPrim (y-2)) (aPoly (t-2)) t := by
        simpa [Function.comp_def] using (aDeriv (t-2)).comp t ((hasDerivAt_id t).sub_const 2)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hp.intervalIntegrable _ _)
    _ ≤ _ := by norm_num [aPrim]

#print axioms a_bound
end
end WuKernel
