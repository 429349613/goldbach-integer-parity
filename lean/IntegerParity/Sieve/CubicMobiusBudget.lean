import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Goldbach.CubicMobiusBudget

noncomputable def shiftDiff (t : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun u => f u - f (u - 2*t)

theorem triple_diff (a b c u : ℝ) :
    shiftDiff a (shiftDiff b (shiftDiff c (fun x => x^3))) u = 48*a*b*c := by
  unfold shiftDiff
  ring

theorem fourth_diff (a b c d u : ℝ) :
    shiftDiff a (shiftDiff b (shiftDiff c (shiftDiff d (fun x => x^3)))) u = 0 := by
  unfold shiftDiff
  ring

theorem linear_double_diff (a b u : ℝ) :
    shiftDiff a (shiftDiff b (fun x => x)) u = 0 := by
  unfold shiftDiff
  ring

theorem certified_margins :
    (3:ℝ) - (80/11) * (1 - 3*(1/5:ℝ))^2 = 101/55 ∧
    (3:ℝ) - (80/11) * (1 - 3*(1/8:ℝ))^2 = 7/44 ∧
    (3:ℝ) - 8 * (1 - 3*(2/15:ℝ))^2 = 3/25 := by norm_num

theorem rough_parts_margins :
    (2:ℝ) * (111/500) * (504/1000)
      - (40/11) * (111/500 - 1/5)^2 / (4/25) = 212776/1000000 ∧
    (40:ℝ)/11 * (5/288) * (1 - (3/5)*(3/8)) = 155/3168 ∧
    (212776:ℝ)/1000000 - 155/3168 > 1638/10000 := by norm_num

theorem balanced_triple_slope (P : ℝ → ℝ) (q₀ q₁ : ℝ)
    (h₀ : HasDerivAt P q₀ 0) (h₁ : HasDerivAt P q₁ 1) :
    HasDerivAt (fun s : ℝ => P 1 - P (1-2*s) - 2*P s) (2*(q₁-q₀)) 0 := by
  have scale : HasDerivAt (fun s : ℝ => 1-2*s) (-2) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ))
    change HasDerivAt (fun s : ℝ => 1-2*s) (0-2*1) 0 at h
    simpa using h
  have atOne : HasDerivAt P q₁ (1-2*(0 : ℝ)) := by simpa using h₁
  have inner := HasDerivAt.comp (h := fun s : ℝ => 1-2*s) (h₂ := P) 0 atOne scale
  have h := ((hasDerivAt_const (0 : ℝ) (P 1)).fun_sub inner).fun_sub (h₀.const_mul 2)
  change HasDerivAt (fun s : ℝ => P 1 - P (1-2*s) - 2*P s) (0-q₁*(-2)-2*q₀) 0 at h
  rw [show 2*(q₁-q₀) = 0-q₁*(-2)-2*q₀ by ring]
  exact h

theorem shifted_mark_determinant (N a b h k : ℤ) :
    b*(N-a*h) - a*(N-b*(h+k)) = N*(b-a) + a*b*k := by ring

#print axioms triple_diff
#print axioms fourth_diff
#print axioms linear_double_diff
#print axioms certified_margins
#print axioms rough_parts_margins
#print axioms balanced_triple_slope
#print axioms shifted_mark_determinant

end Goldbach.CubicMobiusBudget
