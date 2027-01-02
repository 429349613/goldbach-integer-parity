import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace KillerMax

theorem lifted_killer_zero (N₀ : ℕ) (x : ℕ → ℝ)
    (hx : ∀ p, p.Prime → p < N₀ → x p = 0) :
    (∑ p ∈ (range N₀).filter (fun p => p.Prime ∧ (N₀ - p).Prime),
        x p * x (N₀ - p)) = 0 := by
  apply sum_eq_zero
  intro p hp
  simp only [mem_filter, mem_range] at hp
  rw [hx p hp.2.1 hp.1, zero_mul]

theorem linear_split {ι : Type*} (s : Finset ι) (w a l : ι → ℝ) :
    (∑ i ∈ s, w i * (a i * (1 + l i))) = (∑ i ∈ s, w i * a i) + ∑ i ∈ s, w i * (l i * a i) := by
  rw [← sum_add_distrib]; apply sum_congr rfl; intro i _; ring

theorem input_kills_nu_iff {ι : Type*} (s : Finset ι) (w a l : ι → ℝ) (E : ℝ) :
    ¬ (|(∑ i ∈ s, w i * (a i * (1 + l i))) - ∑ i ∈ s, w i * a i| ≤ E)
      ↔ E < |∑ i ∈ s, w i * (l i * a i)| := by
  rw [linear_split]; simp only [add_sub_cancel_left, not_le]

theorem bombieri_doubling (SP S2 TP T2 : ℝ) (hsum : SP + S2 = TP + T2)
    (hSP : SP = 0) (hT : TP = T2) : S2 = 2 * T2 := by
  subst hSP; linarith

theorem bombieri_lower (SP S2 TP T2 δ η : ℝ) (hsum : |(SP + S2) - (TP + T2)| ≤ δ)
    (hSP : SP = 0) (hT : |TP - T2| ≤ η * T2) : (2 - η) * T2 - δ ≤ S2 := by
  subst hSP
  have h1 := (abs_le.mp hsum).1
  have h2 := (abs_le.mp hT).1
  nlinarith

theorem kappa_input_kills (SP S2 TP T2 δ η k : ℝ) (hsum : |(SP + S2) - (TP + T2)| ≤ δ)
    (hSP : SP = 0) (hT : |TP - T2| ≤ η * T2) (hk : S2 ≤ k * T2)
    (_hT2 : 0 < T2) (hgap : k * T2 < (2 - η) * T2 - δ) : False := by
  have := bombieri_lower SP S2 TP T2 δ η hsum hSP hT
  linarith

theorem nu_on_P2 (l1 l2 : ℝ) (h1 : l1 = -1) (h2 : l2 = -1) : 1 + l1 * l2 = 2 := by
  subst h1; subst h2; norm_num

theorem nu_on_prime (l : ℝ) (h : l = -1) : 1 + l = 0 := by subst h; norm_num

theorem proven_bound_insufficient (S2 T2 : ℝ) (hT2 : 0 ≤ T2) (h : S2 = 2 * T2) :
    S2 ≤ (3.4 : ℝ) * T2 := by subst h; nlinarith

end KillerMax
