import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset

namespace TripleFiberFeedback

private theorem abs_split (x y : ℝ) :
    |x-y| = y-x+2*max (x-y) 0 := by
  by_cases h : x≤y
  · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring

theorem actual_fiber_stability {ι : Type*} (S B : Finset ι) (hb : B⊆S) (M T V : ι→ℝ)
    (ht : ∀ i ∈ B, T i≤M i) {total δ c k e : ℝ}
    (htotal : c≤total) (hT : total-δ≤∑ i ∈ S,T i)
    (hV : ∑ i ∈ S,V i ≤ k)
    (hE : ∑ i ∈ S,max (T i-V i) 0 ≤ e)
    (hB : ∑ i ∈ B,(M i-T i) ≤ δ) :
    ∑ i ∈ B, |M i-V i| ≤ k-c+2*δ+2*e := by
  have hS : ∑ i ∈ S, |T i-V i| =
      (∑ i ∈ S,V i) - (∑ i ∈ S,T i) + 2*∑ i ∈ S,max (T i-V i) 0 := by
    rw [←sum_sub_distrib, mul_sum, ←sum_add_distrib]
    exact sum_congr rfl fun i _ => abs_split (T i) (V i)
  have hSB : ∑ i ∈ B, |T i-V i| ≤ ∑ i ∈ S, |T i-V i| :=
    sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => abs_nonneg _)
  calc
    _ ≤ ∑ i ∈ B,(M i-T i + |T i-V i|) := by
      apply sum_le_sum
      intro i hi
      have h := abs_sub_le (M i) (T i) (V i)
      rwa [abs_of_nonneg (sub_nonneg.mpr (ht i hi))] at h
    _ ≤ _ := by rw [sum_add_distrib]; linarith

theorem nested_cutoff_derivative (a : ℝ) (ha : 1/5 ≤ a) (hb : a ≤ 1/4) :
    Real.log ((1-2*a)/a) ≤ (1-a)/(1-2*a) := by
  have hpos : 0<a := by linarith
  have hden : 0<1-2*a := by linarith
  have ha' : (1-2*a)/a ≤ 3 := (div_le_iff₀ hpos).mpr (by linarith)
  have hlog := Real.log_le_log (div_pos hden hpos) ha'
  have hlog3 : Real.log 3 ≤ 4/3 := by linarith only [Real.log_three_lt_d9]
  have hr : (4/3:ℝ) ≤ (1-a)/(1-2*a) := (le_div_iff₀ hden).mpr (by linarith)
  exact hlog.trans (hlog3.trans hr)

private def highPartial (n : ℕ) : ℚ :=
  ((List.range n).map fun j =>
    let d := j+1
    let odds := ((List.range ((d+1)/2)).map fun k => (1:ℚ)/(2*k+1)).sum
    2*odds/(3^(d+1)*(d+1))).sum

theorem high_volume : 1472206/10000000 < highPartial 26 ∧
    highPartial 26+1/(3^27:ℚ)<1472207/10000000 := by decide +kernel

theorem high_mass_dichotomy {M T high U : ℝ} (hu : 0 < U)
    (hm : (8/3)*0.40546*U ≤ M)
    (ht : T ≤ (8/3)*(0.406092-0.1472206)*U+high) :
    T < 0.99*M ∨ 0.3800*U < high := by
  by_cases h : T < 0.99*M
  · exact Or.inl h
  · right; linarith

end TripleFiberFeedback

#print axioms TripleFiberFeedback.actual_fiber_stability
#print axioms TripleFiberFeedback.nested_cutoff_derivative
