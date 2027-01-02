import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# IP-54 M5 Symmetric Vaughan Reduction and Centered-Variance Positivity Criterion

Formalizes the fixed-even-`N` M5 reduction from IP-54:
1. `symmetric_vaughan_identity`: for any `N`, any symmetric weight `W` (`W(N - m) = W(m)`),
   and any decomposition `Λ = C + T`,
   `G_W(Λ, Λ) = G_W(C, C) + G_W(T, Λ + C)`.
2. `weighted_cauchy_schwarz_sq`: for `n > 0` on `D`,
   `(∑ n ∈ D, a n * b n)^2 ≤ (∑ n ∈ D, (a n)^2 / n) * (∑ n ∈ D, n * (b n)^2)`.
3. `m5_positive_margin_criterion`: if `M_N - √(H_N * V_N) - E_pp > 0` and
   `G_W(Λ, Λ) - E_pp ≤ G_W(Λ_prime, Λ_prime)`, then `0 < G_W(Λ_prime, Λ_prime)` and
   hence there exists `m ∈ range (N + 1)` with `W m * Λ_prime m * Λ_prime (N - m) > 0`.
-/

open Finset

namespace IntegerParity.Core.M5Reduction

/-- Symmetric reflected correlation `G_W(f, g) = ∑_{m=0}^N W(m) f(m) g(N - m)`. -/
def reflCorr (N : ℕ) (W f g : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.range (N + 1), W m * f m * g (N - m)

/-- Reflection symmetry `G_W(f, g) = G_W(g, f)` when `W(N - m) = W(m)` on `0 ≤ m ≤ N`. -/
theorem reflCorr_symm {N : ℕ} {W f g : ℕ → ℝ}
    (hW : ∀ m ≤ N, W (N - m) = W m) :
    reflCorr N W f g = reflCorr N W g f := by
  unfold reflCorr
  refine Finset.sum_bij (fun m _ => N - m) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_range] at hm ⊢
    omega
  · intro m₁ hm₁ m₂ hm₂ hEq
    rw [Finset.mem_range] at hm₁ hm₂
    omega
  · intro m hm
    rw [Finset.mem_range] at hm
    refine ⟨N - m, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · omega
  · intro m hm
    rw [Finset.mem_range] at hm
    have hmle : m ≤ N := by omega
    have hsub : N - (N - m) = m := by omega
    rw [hW m hmle, hsub]
    ring

/-- Exact symmetric Vaughan identity: for `Λ = C + T`,
`G_W(Λ, Λ) = G_W(C, C) + G_W(T, Λ + C)`. -/
theorem symmetric_vaughan_identity {N : ℕ} {W Λ C T : ℕ → ℝ}
    (hW : ∀ m ≤ N, W (N - m) = W m)
    (hdecomp : ∀ m, Λ m = C m + T m) :
    reflCorr N W Λ Λ =
      reflCorr N W C C + reflCorr N W T (fun x => Λ x + C x) := by
  have hdiff :
      reflCorr N W Λ Λ - reflCorr N W C C =
        reflCorr N W T Λ + reflCorr N W C T := by
    unfold reflCorr
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [hdecomp m, hdecomp (N - m)]
    ring
  have hCT : reflCorr N W C T = reflCorr N W T C := reflCorr_symm hW
  have hadd :
      reflCorr N W T Λ + reflCorr N W T C =
        reflCorr N W T (fun x => Λ x + C x) := by
    unfold reflCorr
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    ring
  linarith

/-- Weighted Cauchy–Schwarz inequality on positive integers `n ∈ D`:
`(∑ a_n b_n)^2 ≤ (∑ a_n^2 / n) * (∑ n b_n^2)`. -/
theorem weighted_cauchy_schwarz_sq (D : Finset ℕ) (a b : ℕ → ℝ)
    (hpos : ∀ n ∈ D, (0 : ℝ) < (n : ℝ)) :
    (∑ n ∈ D, a n * b n) ^ 2 ≤
      (∑ n ∈ D, (a n) ^ 2 / (n : ℝ)) * (∑ n ∈ D, (n : ℝ) * (b n) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq D
    (fun n => a n / Real.sqrt (n : ℝ))
    (fun n => Real.sqrt (n : ℝ) * b n)
  have hL :
      ∑ n ∈ D, (a n / Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) * b n) =
        ∑ n ∈ D, a n * b n := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hsq : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hpos n hn))
    field_simp [hsq]
  have hR1 :
      ∑ n ∈ D, (a n / Real.sqrt (n : ℝ)) ^ 2 = ∑ n ∈ D, (a n) ^ 2 / (n : ℝ) := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [div_pow, Real.sq_sqrt (le_of_lt (hpos n hn))]
  have hR2 :
      ∑ n ∈ D, (Real.sqrt (n : ℝ) * b n) ^ 2 = ∑ n ∈ D, (n : ℝ) * (b n) ^ 2 := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [mul_pow, Real.sq_sqrt (le_of_lt (hpos n hn))]
  rw [hL, hR1, hR2] at hcs
  exact hcs

/-- Absolute-value square-root form of weighted Cauchy–Schwarz. -/
theorem weighted_cauchy_schwarz_abs (D : Finset ℕ) (a b : ℕ → ℝ)
    (hpos : ∀ n ∈ D, (0 : ℝ) < (n : ℝ)) :
    |∑ n ∈ D, a n * b n| ≤
      Real.sqrt ((∑ n ∈ D, (a n) ^ 2 / (n : ℝ)) * (∑ n ∈ D, (n : ℝ) * (b n) ^ 2)) := by
  have hsq := weighted_cauchy_schwarz_sq D a b hpos
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Centered M5 identity: rewriting `G_W(T, Λ + C) = -∑_{n ∈ D} Λ(n) I_g(n)` around center `B(n)`. -/
theorem m5_centered_identity {N : ℕ} {W Λ C T I_g B : ℕ → ℝ} {D : Finset ℕ}
    (hW : ∀ m ≤ N, W (N - m) = W m)
    (hdecomp : ∀ m, Λ m = C m + T m)
    (hTg : reflCorr N W T (fun x => Λ x + C x) = -∑ n ∈ D, Λ n * I_g n) :
    reflCorr N W Λ Λ =
      (reflCorr N W C C - ∑ n ∈ D, Λ n * B n) - ∑ n ∈ D, Λ n * (I_g n - B n) := by
  rw [symmetric_vaughan_identity hW hdecomp, hTg]
  have hsplit :
      ∑ n ∈ D, Λ n * I_g n =
        (∑ n ∈ D, Λ n * B n) + ∑ n ∈ D, Λ n * (I_g n - B n) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_); ring
  linarith

/-- Full M5 positive-margin criterion (IP-54 #M5 + audit §2.5):
if `M_N - √(H_N * V_N) - E_pp > 0`, where `M_N = G_W(C, C) - ∑ Λ(n) B(n)`,
`H_N = ∑ Λ(n)^2 / n`, `V_N = ∑ n (I_g(n) - B(n))^2`, and `E_pp` bounds the prime-power
contribution, then `G_W(Λ_prime, Λ_prime) > 0` and at least one reflected pair contributes
strictly positively. -/
theorem m5_positive_margin_criterion {N : ℕ} {W Λ C T I_g B Λ_prime : ℕ → ℝ}
    {D : Finset ℕ} {E_pp : ℝ}
    (hW : ∀ m ≤ N, W (N - m) = W m)
    (hdecomp : ∀ m, Λ m = C m + T m)
    (hTg : reflCorr N W T (fun x => Λ x + C x) = -∑ n ∈ D, Λ n * I_g n)
    (hDpos : ∀ n ∈ D, (0 : ℝ) < (n : ℝ))
    (hEpp : reflCorr N W Λ Λ - E_pp ≤ reflCorr N W Λ_prime Λ_prime)
    (hmargin :
      0 < (reflCorr N W C C - ∑ n ∈ D, Λ n * B n) -
          Real.sqrt ((∑ n ∈ D, (Λ n) ^ 2 / (n : ℝ)) *
                     (∑ n ∈ D, (n : ℝ) * (I_g n - B n) ^ 2)) - E_pp) :
    0 < reflCorr N W Λ_prime Λ_prime ∧
    ∃ m ∈ Finset.range (N + 1), 0 < W m * Λ_prime m * Λ_prime (N - m) := by
  have hid := m5_centered_identity (B := B) hW hdecomp hTg
  have hcs := weighted_cauchy_schwarz_abs D Λ (fun n => I_g n - B n) hDpos
  have hle : ∑ n ∈ D, Λ n * (I_g n - B n) ≤
      Real.sqrt ((∑ n ∈ D, (Λ n) ^ 2 / (n : ℝ)) *
                 (∑ n ∈ D, (n : ℝ) * (I_g n - B n) ^ 2)) :=
    (le_abs_self _).trans hcs
  have hpos : 0 < reflCorr N W Λ_prime Λ_prime := by linarith
  refine ⟨hpos, ?_⟩
  by_contra hall
  push Not at hall
  have hnonpos : reflCorr N W Λ_prime Λ_prime ≤ 0 :=
    Finset.sum_nonpos (fun m hm => hall m hm)
  linarith

end IntegerParity.Core.M5Reduction
