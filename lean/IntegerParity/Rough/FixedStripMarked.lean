import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FixedStripMarked

theorem third_slot {v t d h : ℝ} (hh : 0 < h) (hg : 4*h < d-v)
    (h1 : v+d+2*t ≤ 1)
    (h2 : (7:ℝ)/32-3*v+5*d+2*t ≤ 2)
    (h3 : 2*v+t-d ≤ (1:ℝ)/2) :
    v-h < v ∧ 0 < d-v-4*h ∧
    2*v+(d-v-4*h)+2*t ≤ 1-4*h ∧
    (7:ℝ)/32+v+(v-h)+5*(d-v-4*h)+2*t ≤ 2-21*h ∧
    ((7:ℝ)/16)*(v+t-(d-v-4*h))+v+(v-h)+5*(d-v-4*h)+2*t ≤ 2-19*h := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  linarith only [h2, h3, hh]

theorem joint_marginals (h b j : ℝ) :
    min (h+b) (b+j) - b = min h j := by
  by_cases e : h ≤ j
  · rw [min_eq_left (by linarith : h+b ≤ b+j), min_eq_left e]
    ring
  · rw [min_eq_right (by linarith : b+j ≤ h+b), min_eq_right (by linarith : j ≤ h)]
    ring

#print axioms third_slot
#print axioms joint_marginals

end FixedStripMarked
