import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace WuKernel
open Finset MeasureTheory
noncomputable section

def polyB (t : ℝ) : ℝ :=
  let y := 347/100*t-2
  let q := 2*t-1
  (y-y^2/2+y^3/3-y^4/4+y^5/5-y^6/6+y^7/7-y^8/8)*
    (2*(1+q^2+q^4+q^6))

private def coefficientB : ℕ → ℝ
  | 0 => -65536/105
  | 1 => 75766/7
  | 2 => -4895202941/52500
  | 3 => 456663244301/875000
  | 4 => -2206502262748069/1050000000
  | 5 => 279511894051224949/43750000000
  | 6 => -26281385093580182357/1750000000000
  | 7 => 482360264639881851109/17500000000000
  | 8 => -8296620527156912886000181/210000000000000000
  | 9 => 1535012242916711227748181/35000000000000000
  | 10 => -3887785409930661139945991/105000000000000000
  | 11 => 100682648161685621376181/4375000000000000
  | 12 => -32623467731376520623181/3281250000000000
  | 13 => 11683447301889262268181/4375000000000000
  | 14 => -210201493946988852961/625000000000000
  | _ => 0

private theorem polynomial_B (t : ℝ) :
    polyB t = ∑ j ∈ range 15, coefficientB j * t^j := by
  norm_num only [polyB, sum_range_succ, sum_range_zero,coefficientB]
  ring

theorem polyB_bound : (52951/1000000:ℝ) ≤
    ∫ t in (1-1/(27/10:ℝ))..(1-1/(347/100:ℝ)), polyB t := by
  let a : ℝ := 1-1/(27/10:ℝ)
  let b : ℝ := 1-1/(347/100:ℝ)
  have hi (j : ℕ) : IntervalIntegrable (fun t : ℝ => coefficientB j * t^j) volume a b :=
    (continuous_const.mul (continuous_id.pow j)).intervalIntegrable a b
  change _ ≤ ∫ t in a..b, polyB t
  rw [show polyB = fun t => ∑ j ∈ range 15, coefficientB j*t^j from funext polynomial_B,
    intervalIntegral.integral_finsetSum (fun j _ => hi j)]
  simp_rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num [a,b,Finset.sum_range_succ,coefficientB]

end
end WuKernel
#print axioms WuKernel.polyB_bound
