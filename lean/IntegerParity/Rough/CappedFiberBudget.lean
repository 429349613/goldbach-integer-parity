import IntegerParity.Rough.FiberEnergy

open Finset
open scoped BigOperators

namespace FifthRoughLayers

theorem split_positive_excess (x v : ℝ) (hv : 0 ≤ v) :
    max 0 (x-v) = max 0 (x-4*v) + min (max 0 (x-v)) (3*v) := by
  rcases le_or_gt x v with h | h
  · rw [max_eq_left (by linarith : x-v≤0), max_eq_left (by linarith : x-4*v≤0),
      min_eq_left (by linarith : (0:ℝ)≤3*v)]
    ring
  · rw [max_eq_right (by linarith : 0≤x-v)]
    rcases le_or_gt x (4*v) with ht | ht
    · rw [max_eq_left (by linarith : x-4*v≤0), min_eq_left (by linarith : x-v≤3*v)]
      ring
    · rw [max_eq_right (by linarith : 0≤x-4*v), min_eq_right (by linarith : 3*v≤x-v)]
      ring

theorem frozen_point_of_clipped_moment {ι : Type*} (S : Finset ι) (N : ℕ)
    (A ν : ι → ℝ) {U R : ℝ} (hU : 0 ≤ U) (hν : ∀ i ∈ S, 0 < ν i)
    (hcover : ((layer (carrier N) N 3).card : ℝ) ≤ R + ∑ i ∈ S, A i)
    (hM : (108121/100000:ℝ)*U ≤ (carrier N).card)
    (hmean : (∑ i ∈ S, ν i) ≤ (27074/100000:ℝ)*U)
    (hR : R ≤ (1/200000:ℝ)*U)
    (hfar : (∑ i ∈ S, max 0 (A i-4*ν i)) ≤ (1/200000:ℝ)*U)
    (hmoment : (∑ i ∈ S, (min (max 0 (A i-ν i)) (3*ν i))^2 / ν i) ≤ (106/10000:ℝ)*U) :
    10*((carrier N).filter (fun p => ArithmeticFunction.cardFactors (N-p)=3)).card ≤
      3*(carrier N).card := by
  let D := fun i => min (max 0 (A i - ν i)) (3*ν i)
  have hc : (∑ i ∈ S, D i)^2 ≤ (∑ i ∈ S, (D i)^2 / ν i) * (∑ i ∈ S, ν i) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
    · intro i hi; exact div_nonneg (sq_nonneg _) (hν i hi).le
    · exact fun i hi => (hν i hi).le
    · intro i hi; rw [div_mul_cancel₀ _ (hν i hi).ne']
  have hh := hc.trans (mul_le_mul hmoment hmean (Finset.sum_nonneg fun i hi => (hν i hi).le)
      (mul_nonneg (by norm_num) hU))
  have hd : (∑ i ∈ S, D i) ≤ (536/10000:ℝ)*U := by
    by_contra! h
    have hm := mul_self_lt_mul_self (mul_nonneg (by norm_num : (0:ℝ) ≤ 536/10000) hU) h
    nlinarith [sq_nonneg U]
  have hs : (∑ i ∈ S, A i) ≤ (∑ i ∈ S, ν i) +
      (∑ i ∈ S, max 0 (A i-4*ν i)) + ∑ i ∈ S, D i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have he := split_positive_excess (A i) (ν i) (hν i hi).le
    dsimp [D]
    linarith [le_max_right (0:ℝ) (A i-ν i)]
  have hz : (10:ℝ) * ((layer (carrier N) N 3).card:ℝ) ≤ 3*(carrier N).card := by
    linarith [hcover, hM, hR, hmean, hfar, hd, hs]
  exact_mod_cast hz

#print axioms frozen_point_of_clipped_moment
end FifthRoughLayers
