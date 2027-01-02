import IntegerParity.Buchstab.LogTaylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open MeasureTheory Set
namespace WuKernel
noncomputable section

abbrev wuS : ℝ := 27/10
abbrev wuV : ℝ := 347/100
abbrev wuL : ℝ := 1-1/wuS
abbrev wuR : ℝ := 1-1/wuV

def minorantB (t : ℝ) : ℝ :=
  let y := wuV*t-2
  let q := 2*t-1
  (y-y^2/2+y^3/3-y^4/4+y^5/5-y^6/6+y^7/7-y^8/8) *
    (2*(1+q^2+q^4+q^6))

theorem minorantB_le (t : ℝ) (ht : t ∈ Icc wuL wuR) :
    minorantB t ≤ (1/2:ℝ)*(Real.log (wuV*t-1)/(t*(1-t))) := by
  obtain ⟨ht₁,ht₂⟩ := ht
  norm_num [wuL,wuR,wuS,wuV] at ht₁ ht₂
  have h0 : 0<t := by linarith
  have h1 : 0<1-t := by linarith
  let y := wuV*t-2
  let q := 2*t-1
  have hy : 0≤y := by dsimp [y,wuV]; linarith
  have hlog := log_lower hy
  have heq : 1+y=wuV*t-1 := by dsimp [y]; ring
  rw [heq] at hlog
  have hln : 0≤Real.log (wuV*t-1) := Real.log_nonneg (by linarith [heq])
  let R := 2*(1+q^2+q^4+q^6)
  have hR : 0≤R := by dsimp [R]; positivity
  have hD : 0<2*t*(1-t) := by positivity
  have hrem : R*(2*t*(1-t))=1-q^8 := by dsimp [R,q]; ring
  have hup : R ≤ 1/(2*t*(1-t)) := (le_div_iff₀ hD).mpr (by rw [hrem]; linarith [show 0≤q^8 by positivity])
  calc
    minorantB t ≤ Real.log (wuV*t-1)*R := mul_le_mul_of_nonneg_right hlog hR
    _ ≤ Real.log (wuV*t-1)*(1/(2*t*(1-t))) := mul_le_mul_of_nonneg_left hup hln
    _ = _ := by field_simp [h0.ne',h1.ne']

theorem minorantB_integral_le :
    (∫ t in wuL..wuR, minorantB t) ≤
      (1/2:ℝ) * ∫ t in wuL..wuR, Real.log (wuV*t-1)/(t*(1-t)) := by
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num [wuL,wuR,wuV,wuS])
  · exact Continuous.intervalIntegrable (by unfold minorantB; fun_prop) _ _
  · apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le (by norm_num [wuL,wuR,wuV,wuS] : wuL≤wuR)] at ht
    obtain ⟨ht1,ht2⟩ := ht
    norm_num [wuL,wuR,wuS,wuV] at ht1 ht2
    have htop : wuV*t-1 ≠ 0 := by dsimp [wuV]; linarith
    have hden : t*(1-t) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
    fun_prop (disch := assumption)
  · exact minorantB_le

theorem remainder_bound :
    wuV/9 * (Real.log (wuV/wuS))^3 ≤ (6091/1000000:ℝ) := by
  let y : ℝ := wuV/wuS-1
  have hy : 0≤y := by norm_num [y,wuV,wuS]
  have hu := log_upper hy
  rw [show 1+y=wuV/wuS by dsimp [y]; ring] at hu
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.log_nonneg (by norm_num [wuV,wuS])) hu 3) (by norm_num [wuV]))
  norm_num [y,wuS,wuV]

end
end WuKernel
#print axioms WuKernel.minorantB_integral_le
#print axioms WuKernel.remainder_bound
