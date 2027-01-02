import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith

open Finset

namespace SwitchedUpper

theorem triple_defect_of_prime_bounds (D S : Finset ℕ) (L : ℕ)
    (w : ℕ → ℝ) (hw : ∀ n, 0≤w n) (R : ℝ)
    (hp : ∀ v : ℕ, v.Prime → L<v →
      ∑ d ∈ D, (1/(d.totient:ℝ))*(if v∣d then 1 else 0) ≤ R)
    (hS : ∀ n∈S, w n ≠ 0 → ∃ r s t : ℕ,
      r.Prime ∧ s.Prime ∧ t.Prime ∧ L<r ∧ L<s ∧ L<t ∧ n=r*s*t) :
    (∑ d ∈ D, (1/(d.totient:ℝ))*∑ n ∈ S, (if ¬n.Coprime d then w n else 0)) ≤
      (∑ n ∈ S, w n)*(3*R) := by
  classical
  calc
    _ = ∑ n ∈ S, w n * ∑ d ∈ D, (if ¬n.Coprime d then 1/(d.totient:ℝ) else 0) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun n _ => sum_congr rfl fun d _ => ?_
      by_cases hc : n.Coprime d <;> simp [hc, mul_comm]
    _ ≤ ∑ n ∈ S, w n*(3*R) := by
      refine sum_le_sum fun n hn => ?_
      by_cases hz : w n = 0
      · simp [hz]
      apply mul_le_mul_of_nonneg_left _ (hw n)
      obtain ⟨r,s,t,hr,hs,ht,hrL,hsL,htL,h⟩ := hS n hn hz
      have hrow (d : ℕ) : (if ¬n.Coprime d then 1/(d.totient:ℝ) else 0) ≤
          (1/(d.totient:ℝ))*(if r∣d then 1 else 0) +
          (1/(d.totient:ℝ))*(if s∣d then 1 else 0) +
          (1/(d.totient:ℝ))*(if t∣d then 1 else 0) := by
        simp only [h,Nat.coprime_mul_iff_left,hr.coprime_iff_not_dvd,hs.coprime_iff_not_dvd,
          ht.coprime_iff_not_dvd]
        by_cases h1 : r∣d <;> by_cases h2 : s∣d <;> by_cases h3 : t∣d <;>
          simp [h1,h2,h3]
      have hc := sum_le_sum (s:=D) (fun d _ => hrow d)
      simp only [sum_add_distrib] at hc
      linarith only [hc, hp r hr hrL, hp s hs hsL, hp t ht htL]
    _ = _ := (sum_mul ..).symm

end SwitchedUpper
