import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Goldbach.SymmetricPrimeRowHats

noncomputable def hat (x : ℝ) : ℝ := max 0 (1 - 2 * |x - 1|)

theorem hat_le_one (x : ℝ) : hat x ≤ 1 := by
  unfold hat
  exact max_le (by norm_num) (by linarith [abs_nonneg (x - 1)])

theorem row_cap {u v z : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (_hv : 0 ≤ v) (hv' : v ≤ 1)
    (hz : u + v ≤ z) : hat (2 - u) * hat z ≤ u * (1 - v) := by
  have hfirst : hat (2 - u) = max 0 (2*u-1) := by
    unfold hat
    rw [abs_of_nonneg (by linarith : 0 ≤ 2-u-1)]
    ring_nf
  rw [hfirst]
  by_cases hsmall : 2*u ≤ 1
  · rw [max_eq_left (by linarith : 2*u-1 ≤ 0), zero_mul]
    exact mul_nonneg hu (by linarith)
  rw [max_eq_right (by linarith : 0 ≤ 2*u-1)]
  by_cases hlow : u+v ≤ 1
  · calc
      _ ≤ (2*u-1)*1 := mul_le_mul_of_nonneg_left (hat_le_one z) (by linarith)
      _ ≤ _ := by nlinarith [sq_nonneg (1-u),
        mul_nonneg hu (show 0 ≤ 1-u-v by linarith)]
  have hpos : 0 ≤ z-1 := by linarith
  rw [hat, abs_of_nonneg hpos]
  by_cases hhigh : 3/2 ≤ z
  · rw [max_eq_left (by linarith : 1-2*(z-1) ≤ 0), mul_zero]
    exact mul_nonneg hu (by linarith)
  rw [max_eq_right (by linarith : 0 ≤ 1-2*(z-1))]
  calc
    _ ≤ (2*u-1)*(3-2*(u+v)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ ≤ _ := by
      by_cases h : 2 ≤ 3*u
      · nlinarith [sq_nonneg (1-u), mul_nonneg (show 0 ≤ 3*u-2 by linarith)
          (show 0 ≤ u+v-1 by linarith)]
      · nlinarith [mul_nonneg hu (show 0 ≤ u-1/2 by linarith),
          mul_nonneg (show 0 ≤ 2-3*u by linarith) (show 0 ≤ 3/2-u-v by linarith)]

theorem symmetric_cut {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (m : ι → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i)
    (hm : ∀ i, 0 ≤ m i ∧ m i ≤ 1) (total : ∑ i, ∑ j, w i j = 1) :
    (∑ i, ∑ j, w i j * (m i * (1-m j))) ≤ 1/2 := by
  have swap : (∑ i, ∑ j, w i j * (m i * (1-m j))) =
      ∑ i, ∑ j, w i j * (m j * (1-m i)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs j i]
  have pair : ∀ i j, m i*(1-m j) + m j*(1-m i) ≤ 1 := by
    intro i j
    nlinarith [mul_nonneg (hm i).1 (hm j).1,
      mul_nonneg (sub_nonneg.mpr (hm i).2) (sub_nonneg.mpr (hm j).2)]
  have hsum : (∑ i, ∑ j, w i j * (m i*(1-m j) + m j*(1-m i))) ≤ 1 := by
    calc
      _ ≤ ∑ i, ∑ j, w i j := by
        refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
        simpa using mul_le_mul_of_nonneg_left (pair i j) (hw i j)
      _ = 1 := total
  simp_rw [mul_add, Finset.sum_add_distrib] at hsum
  linarith

theorem independent_mixture {ι : Type*} [Fintype ι] (w p : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) :
    (∑ i, w i * (p i * (1-p i))) ≤ 1/4 := by
  calc
    _ ≤ ∑ i, w i * (1/4) := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (p i-1/2)]) (hw i))
    _ = 1/4 := by rw [← Finset.sum_mul, total]; ring

theorem sharp_mark_shape (u : ℝ) (hu : u ≤ 1) :
    (3-2*u)^2*(2*u-1) ≤ 3/2*u := by
  nlinarith [mul_nonneg (show 0 ≤ 2-u by linarith) (sq_nonneg (4*u-3))]

theorem sharp_fractional_budget (g c : ℝ) (hc : c^2 ≤ 3/2) :
    c*g-2*g^2 ≤ 3/16 := by
  nlinarith [sq_nonneg (4*g-c)]

theorem sharp_indicator_budget (g : ℝ) : g-2*g^2 ≤ 1/8 := by
  nlinarith [sq_nonneg (4*g-1)]

theorem attained_caps :
    (1/2 : ℝ) * hat (2-3/4) * hat (3/4+(1/2)*(3/4)) = 3/16 ∧
    (1/4 : ℝ) * hat 1 * hat (1+1/4) = 1/8 := by
  norm_num [hat]

#print axioms row_cap
#print axioms symmetric_cut
#print axioms independent_mixture
#print axioms sharp_mark_shape
#print axioms sharp_fractional_budget
#print axioms sharp_indicator_budget
#print axioms attained_caps

end Goldbach.SymmetricPrimeRowHats
