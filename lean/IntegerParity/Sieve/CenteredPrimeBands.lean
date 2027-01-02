import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Goldbach.CenteredPrimeBands

noncomputable def mass (r : ℝ) (unhit : Bool) : ℝ := if unhit then r else 1 - r
noncomputable def test (r : ℝ) (unhit : Bool) : ℝ := if unhit then 1 else -r / (1 - r)

theorem one_band {r : ℝ} (hr : r < 1) :
    ∑ b : Bool, mass r b * test r b = 0 := by
  rw [Fintype.sum_bool]
  simp [mass, test]
  field_simp [ne_of_gt (sub_pos.mpr hr)]
  ring

theorem missing_band {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → Bool → ℝ) (i : ι) (r : ℝ) (hr : r < 1)
    (hi : ∀ b, F i b = mass r b * test r b) :
    (∑ status : ι → Bool, ∏ j, F j (status j)) = 0 := by
  rw [← Fintype.prod_sum F]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simpa only [hi] using one_band hr

theorem occupancy_bound {r : ℝ} (hr : r < 1) (h : -1 ≤ test r false) :
    r ≤ 1 / 2 := by
  simp [test] at h
  have h' := (le_div_iff₀ (sub_pos.mpr hr)).mp h
  linarith

#print axioms one_band
#print axioms missing_band
#print axioms occupancy_bound

end Goldbach.CenteredPrimeBands
