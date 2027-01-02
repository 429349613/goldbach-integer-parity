import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory
open scoped Interval

namespace WuSimplex

private theorem power_tail {a b : ℝ} (ha : 0<a) (hab : a≤b) (k : ℕ) :
    (∫ x in a..b, (1/x)*(Real.log b-Real.log x)^k) =
      (Real.log b-Real.log a)^(k+1)/(k+1:ℝ) := by
  let f := fun x : ℝ => -((Real.log b-Real.log x)^(k+1))/(k+1:ℝ)
  have hdom (x : ℝ) (hx : x∈uIcc a b) : 0<x :=
    ha.trans_le ((uIcc_of_le hab) ▸ hx).1
  have hcont : ContinuousOn (fun x => (1/x)*(Real.log b-Real.log x)^k) (uIcc a b) :=
    (continuousOn_const.div continuousOn_id (fun x hx => (hdom x hx).ne')).mul
      ((continuousOn_const.sub (fun x hx => (Real.continuousAt_log (hdom x hx).ne').continuousWithinAt)).pow k)
  have hder (x : ℝ) (hx : x∈uIcc a b) : HasDerivAt f ((1/x)*(Real.log b-Real.log x)^k) x := by
    have h := ((((hasDerivAt_const x (Real.log b)).sub (Real.hasDerivAt_log (hdom x hx).ne')).pow
      (k+1)).neg.div_const (k+1:ℝ))
    convert h using 1
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,zero_sub]
    field_simp
    rfl
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
  simpa [f,neg_div] using h

private theorem log_integral {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    (∫ t in a..b, 1/t) = Real.log b-Real.log a := by
  simpa using power_tail ha hab 0

theorem two {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    (∫ x in a..b, (1/x)*(∫ y in x..b, 1/y)) = (Real.log b-Real.log a)^2/2 := by
  calc
    _ = ∫ x in a..b, (1/x)*(Real.log b-Real.log x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hab] at hx
      dsimp only
      rw [log_integral (ha.trans_le hx.1) hx.2]
    _ = _ := by convert power_tail ha hab 1 using 1 <;> norm_num

theorem ordered {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    (∫ x in a..b, (1/x)*(∫ y in x..b, (1/y)*(∫ z in y..b, 1/z))) =
      (Real.log (b/a))^3/6 := by
  calc
    _ = ∫ x in a..b, ((1/x)*(Real.log b-Real.log x)^2)/2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hab] at hx
      dsimp only
      rw [two (ha.trans_le hx.1) hx.2]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_div, power_tail ha hab 2, Real.log_div (ha.trans_le hab).ne' ha.ne']
      norm_num
      ring

theorem scaled {a b v : ℝ} (ha : 0<a) (hab : a≤b) :
    (2/3:ℝ)*v*(∫ x in a..b, (1/x)*(∫ y in x..b,(1/y)*(∫ z in y..b,1/z))) =
      v/9*(Real.log (b/a))^3 := by rw [ordered ha hab]; ring

end WuSimplex

#print axioms WuSimplex.ordered
