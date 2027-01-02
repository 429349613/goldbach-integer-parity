import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace Goldbach.SmoothOrbit

variable {ι : Type*}

def positiveCount (s : Finset ι) (u v : ι → ℕ) (keep : ι → Bool) : ℕ :=
  ∑ i ∈ s, if keep i = true then u i else v i

theorem certificate_le_count (s : Finset ι) (u v : ι → ℕ) (keep : ι → Bool) :
    (∑ i ∈ s, min (u i) (v i)) ≤ positiveCount s u v keep := by
  unfold positiveCount
  exact Finset.sum_le_sum fun i _ => by
    split
    · exact min_le_left _ _
    · exact min_le_right _ _

theorem certificate_attained (s : Finset ι) (u v : ι → ℕ) :
    ∃ keep : ι → Bool, positiveCount s u v keep = ∑ i ∈ s, min (u i) (v i) := by
  refine ⟨fun i => decide (u i ≤ v i), ?_⟩
  unfold positiveCount
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : u i ≤ v i
  · simp [h]
  · simp [h, min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]

theorem merge_mono (s : Finset ι) (u v : ι → ℕ) (keep : ι → Bool) :
    (∑ i ∈ s, min (u i) (v i)) ≤
      min (positiveCount s u v keep) (positiveCount s v u keep) := by
  apply le_min (certificate_le_count s u v keep)
  simpa only [min_comm] using (certificate_le_count s v u keep)

#print axioms certificate_le_count
#print axioms certificate_attained
#print axioms merge_mono

theorem bounded_weight_pairs (pos neg : Finset ι) (w : ι → ℝ) (C : ℝ)
    (hp : ∀ i ∈ pos, w i ≤ C) (hn : ∀ i ∈ neg, w i ≤ C) :
    (∑ i ∈ pos, w i) + (∑ i ∈ neg, w i) -
      |(∑ i ∈ pos, w i) - (∑ i ∈ neg, w i)| ≤
      2 * (min pos.card neg.card : ℕ) * C := by
  have bp : (∑ i ∈ pos, w i) ≤ pos.card * C := by
    simpa using (Finset.sum_le_sum hp : (∑ i ∈ pos, w i) ≤ ∑ _i ∈ pos, C)
  have bn : (∑ i ∈ neg, w i) ≤ neg.card * C := by
    simpa using (Finset.sum_le_sum hn : (∑ i ∈ neg, w i) ≤ ∑ _i ∈ neg, C)
  by_cases h : pos.card ≤ neg.card
  · rw [min_eq_left h]
    linarith [neg_le_abs ((∑ i ∈ pos, w i) - (∑ i ∈ neg, w i))]
  · rw [min_eq_right (le_of_lt (Nat.lt_of_not_ge h))]
    linarith [le_abs_self ((∑ i ∈ pos, w i) - (∑ i ∈ neg, w i))]

#print axioms bounded_weight_pairs

end Goldbach.SmoothOrbit
