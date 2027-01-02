import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace RoughFifthCentralWu

def firstMoment (w : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, w i
def pairMoment (w : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range n, w j * firstMoment w j
def tripleMoment (w : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, w k * pairMoment w k

theorem ordered_moments (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (n : ℕ) :
    2*pairMoment w n ≤ (firstMoment w n)^2 ∧
    6*tripleMoment w n ≤ (firstMoment w n)^3 := by
  induction n with
  | zero => simp [firstMoment,pairMoment,tripleMoment]
  | succ n ih =>
    have h1 : firstMoment w (n+1) = firstMoment w n + w n := sum_range_succ ..
    have h2 : pairMoment w (n+1) = pairMoment w n + w n*firstMoment w n := sum_range_succ ..
    have h3 : tripleMoment w (n+1) = tripleMoment w n + w n*pairMoment w n := sum_range_succ ..
    rw [h1,h2,h3]
    have hn : 0 ≤ firstMoment w n := sum_nonneg fun i _ => hw i
    constructor
    · nlinarith only [ih.1,sq_nonneg (w n)]
    · nlinarith only [ih.2,mul_nonneg (sub_nonneg.mpr ih.1) (hw n),
        mul_nonneg hn (sq_nonneg (w n)),pow_nonneg (hw n) 3]

theorem middle_weighted_ordered_triples (w b : ℕ → ℝ) (v : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : 0 ≤ v) (hb : ∀ i, b i * w i ≤ v * w i) (n : ℕ) :
    6*(∑ k ∈ range n, w k * ∑ j ∈ range k, b j * w j * firstMoment w j) ≤
      v*(firstMoment w n)^3 := by
  have him (k : ℕ) : (∑ j ∈ range k, b j * w j * firstMoment w j) ≤ v * pairMoment w k := by
    unfold pairMoment
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb j) (sum_nonneg fun i _ => hw i)
  have hall : (∑ k ∈ range n, w k * ∑ j ∈ range k, b j * w j * firstMoment w j) ≤
      v * tripleMoment w n := by
    unfold tripleMoment
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    calc _ ≤ w k * (v*pairMoment w k) := mul_le_mul_of_nonneg_left (him k) (hw k)
         _ = _ := by ring
  calc
    _ ≤ 6 * (v*tripleMoment w n) := by linarith only [hall]
    _ = v * (6*tripleMoment w n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ordered_moments w hw n).2 hv

#print axioms middle_weighted_ordered_triples

end RoughFifthCentralWu
