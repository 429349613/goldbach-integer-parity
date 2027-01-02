import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Filter Set MeasureTheory
open scoped Topology
namespace WuOuter
noncomputable section

def rowKernel (θ a : ℝ) := θ / (a*(θ-a))

theorem primitive {θ a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < θ) :
    (∫ x in a..b, rowKernel θ x) =
      Real.log ((θ-a)/a) - Real.log ((θ-b)/b) := by
  let F := fun x : ℝ => Real.log x - Real.log (θ-x)
  have dom {x : ℝ} (hx : x ∈ uIcc a b) : 0 < x ∧ 0 < θ-x := by
    rw [uIcc_of_le hab] at hx
    exact ⟨ha.trans_le hx.1,sub_pos.mpr (hx.2.trans_lt hb)⟩
  have hd (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt F (rowKernel θ x) x := by
    have h := (Real.hasDerivAt_log (dom hx).1.ne').sub
      (((hasDerivAt_const x θ).sub (hasDerivAt_id x)).log (dom hx).2.ne')
    convert h using 1
    · rfl
    · unfold rowKernel
      change θ/(x*(θ-x)) = x⁻¹ - (0-1)/(θ-x)
      field_simp [(dom hx).1.ne',(dom hx).2.ne']
      ring
  have hc : ContinuousOn (rowKernel θ) (uIcc a b) :=
    continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      (fun x hx => mul_ne_zero (dom hx).1.ne' (dom hx).2.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  rw [Real.log_div (sub_pos.mpr (hab.trans_lt hb)).ne' ha.ne',
    Real.log_div (sub_pos.mpr hb).ne' (ha.trans_le hab).ne']
  dsimp [F]
  ring

theorem full_integral {θ : ℝ} (hθ : 1/3 < θ) (hθ' : θ ≤ 1/2) :
    (∫ x in 2*θ/7..(1/5:ℝ), rowKernel θ x) = Real.log (5/2) - Real.log (5*θ-1) := by
  rw [primitive (by linarith : 0 < 2*θ/7) (by linarith) (by linarith)]
  congr 2
  · field_simp [show θ ≠ 0 by linarith]
    ring
  · ring

theorem gain_integral {θ : ℝ} (hθ : 0 < θ) :
    (∫ x in 2*θ/7..θ/3, rowKernel θ x) = Real.log (5/4) := by
  rw [primitive (by linarith : 0 < 2*θ/7) (by linarith) (by linarith)]
  rw [← Real.log_div (div_ne_zero (show θ-2*θ/7 ≠ 0 by linarith) (by positivity))
    (div_ne_zero (show θ-θ/3 ≠ 0 by linarith) (by positivity))]
  congr 1
  field_simp [ne_of_gt hθ]
  ring

def outerCoefficient (θ : ℝ) : ℝ :=
  4/(3*θ)*(Real.log (5*θ-1) + 1/200 * Real.log (5/4))

theorem near_half {c : ℝ} (hc : c < (8/3:ℝ)*(Real.log (3/2)+1/200*Real.log (5/4))) :
    ∃ θ : ℝ, 499/1000 < θ ∧ θ < 1/2 ∧ c < outerCoefficient θ := by
  have heq : outerCoefficient (1/2) = (8/3:ℝ)*(Real.log (3/2)+1/200*Real.log (5/4)) := by
    norm_num [outerCoefficient]
  have hcont : ContinuousAt outerCoefficient (1/2:ℝ) := by
    unfold outerCoefficient
    fun_prop (disch := norm_num)
  have hlarge : ∀ᶠ θ in 𝓝[<] (1/2:ℝ), c < outerCoefficient θ :=
    (hcont.tendsto.eventually (eventually_gt_nhds (heq ▸ hc))).filter_mono nhdsWithin_le_nhds
  have hlow : ∀ᶠ θ in 𝓝[<] (1/2:ℝ), 499/1000 < θ :=
    (eventually_gt_nhds (by norm_num : (499/1000:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ θ in 𝓝[<] (1/2:ℝ), θ < 1/2 := self_mem_nhdsWithin
  exact (hlow.and (hlt.and hlarge)).exists

end
end WuOuter
#print axioms WuOuter.full_integral
#print axioms WuOuter.gain_integral
#print axioms WuOuter.near_half
