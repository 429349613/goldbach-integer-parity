import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Finite row-based second-moment alternatives at u = 153/20.
FRONTIER gives the target constants, not a definition of K. This file
specifies the admissible rows and their normalization explicitly. There is
no four-point local factor in the second-moment denominator.
-/

noncomputable section
open Finset
open scoped Classical

namespace SV90.Bands

/-- The usual von Mangoldt weight, with every prime power counted. -/
def weight (a : ℕ) : ℝ :=
  if IsPrimePow a then Real.log (a.minFac : ℝ) else 0

def row (N p : ℕ) : Finset ℕ :=
  (range N).filter fun m =>
    1 < m ∧ p ≤ m.minFac ∧ p * m < N ∧ Nat.Coprime (N - p * m) 30

/-- N^(20/153) ≤ p < √N. Empty rows do not contribute. -/
def rows (N : ℕ) : Finset ℕ :=
  (range N).filter fun p =>
    p.Prime ∧ N ^ 20 ≤ p ^ 153 ∧ p ^ 2 < N ∧ 0 < (row N p).card

def high (N : ℕ) : Finset ℕ := (rows N).filter fun p => N ≤ p ^ 3

def mixed (N : ℕ) : Finset ℕ := (rows N).filter fun p => ¬ N ≤ p ^ 3

def size (N : ℕ) (s : Finset ℕ) : ℝ := ∑ p ∈ s, ((row N p).card : ℝ)

def rowMass (N p : ℕ) : ℝ := ∑ m ∈ row N p, weight (N - p * m)

def charge (N : ℕ) (s : Finset ℕ) : ℝ := ∑ p ∈ s, rowMass N p

def energy (N : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ p ∈ s, rowMass N p ^ 2 / (row N p).card

def K (N : ℕ) (s : Finset ℕ) (μ : ℝ) : ℝ := energy N s / (μ ^ 2 * size N s)

private theorem row_length {N p : ℕ} (hp : p ∈ rows N) :
    0 < ((row N p).card : ℝ) :=
  Nat.cast_pos.mpr (mem_filter.mp hp).2.2.2.2

/-- Weighted Cauchy on every set of retained rows, including the empty set. -/
theorem row_clamp {N : ℕ} {s : Finset ℕ} (hs : s ⊆ rows N) :
    charge N s ^ 2 ≤ size N s * energy N s := by
  unfold charge size energy
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ => Nat.cast_nonneg _)
    (fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) ?_
  intro p hp
  rw [mul_div_cancel₀ _ (row_length (hs hp)).ne']

private theorem charge_cap {N : ℕ} {s : Finset ℕ} (hs : s ⊆ rows N)
    {μ c d : ℝ} (hμ : 0 < μ) (hd : 0 ≤ d) (hcd : c ≤ d ^ 2)
    (hK : K N s μ ≤ c) : charge N s ≤ d * (μ * size N s) := by
  by_cases hne : s.Nonempty
  · have ht : 0 < size N s := sum_pos (fun _ hp => row_length (hs hp)) hne
    have he : energy N s ≤ c * (μ ^ 2 * size N s) :=
      (div_le_iff₀ (mul_pos (pow_pos hμ 2) ht)).mp hK
    refine le_of_sq_le_sq ?_ (mul_nonneg hd (mul_nonneg hμ.le ht.le))
    calc
      charge N s ^ 2 ≤ size N s * energy N s := row_clamp hs
      _ ≤ size N s * (c * (μ ^ 2 * size N s)) := mul_le_mul_of_nonneg_left he ht.le
      _ = c * (μ * size N s) ^ 2 := by ring
      _ ≤ d ^ 2 * (μ * size N s) ^ 2 := mul_le_mul_of_nonneg_right hcd (sq_nonneg _)
      _ = (d * (μ * size N s)) ^ 2 := (mul_pow _ _ _).symm
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp [charge, size]

/-- A finite, slackened direct second-moment criterion.
S is the rough sieve mass, E covers discarded cells and prime powers.
The lower bound for S and upper bounds for volume, E and K are inputs. -/
theorem direct_second (N : ℕ) {S E μ H : ℝ} (hμ : 0 < μ) (hH : 0 < H)
    (hS : 415403 / 100000 * H ≤ S)
    (hE : E ≤ 1 / 100000 * H)
    (hT : μ * size N (rows N) ≤ 329517 / 100000 * H)
    (hK : K N (rows N) μ ≤ 15892 / 10000) :
    1 / 100000 * H < S - charge N (rows N) - E := by
  have hcost := charge_cap (N := N) (s := rows N) (fun _ h => h) hμ
    (c := 15892 / 10000) (d := 1260635 / 1000000) (by norm_num) (by norm_num) hK
  linarith only [hS, hE, hT, hH, hcost]

/-- Split first, then take square roots separately. The high band has
normalized volume bounded by 0.69315, not by 21% of the total exactly. -/
theorem split_second (N : ℕ) {S E μ H : ℝ} (hμ : 0 < μ) (hH : 0 < H)
    (hS : 415403 / 100000 * H ≤ S)
    (hE : E ≤ 1 / 100000 * H)
    (hT : μ * size N (rows N) ≤ 329517 / 100000 * H)
    (hV : μ * size N (high N) ≤ 69315 / 100000 * H)
    (hM : K N (mixed N) μ ≤ 5 / 4)
    (hP : K N (high N) μ ≤ 16 / 5) :
    49 / 10000 * H < S - charge N (rows N) - E := by
  have hm : mixed N ⊆ rows N := filter_subset _ _
  have hp : high N ⊆ rows N := filter_subset _ _
  have hcm := charge_cap hm hμ (c := 5 / 4) (d := 111804 / 100000) (by norm_num) (by norm_num) hM
  have hcp := charge_cap hp hμ (c := 16 / 5) (d := 178886 / 100000) (by norm_num) (by norm_num) hP
  have hsize : size N (high N) + size N (mixed N) = size N (rows N) :=
    sum_filter_add_sum_filter_not (rows N) (fun p => N ≤ p ^ 3)
      (fun p => ((row N p).card : ℝ))
  have hsplit : charge N (high N) + charge N (mixed N) = charge N (rows N) :=
    sum_filter_add_sum_filter_not (rows N) (fun p => N ≤ p ^ 3) (rowMass N)
  rw [← hsize, mul_add] at hT
  linarith only [hS, hE, hT, hV, hH, hcm, hcp, hsplit]

/-- The two caps cannot by themselves force the direct cap by a linear
average. This is a statement about numerical budgets, not actual primes. -/
theorem linear_pooling_fails :
    (15892 / 10000 : ℚ) <
      ((329517 - 69315) * (5 / 4) + 69315 * (16 / 5)) / 329517 := by
  norm_num

end SV90.Bands
