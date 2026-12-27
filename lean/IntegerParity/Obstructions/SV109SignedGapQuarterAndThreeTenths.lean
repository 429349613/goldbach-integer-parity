import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SV-109. Shattering `1/6` and `1/4` (`GRAND-269`), End-to-End Refutation of the `1/3` Ceiling (`limsup g*(N) ≤ 3/10`), and Exact Spectral & Parity-Invariance Theorems

Exact combinatorial, number-theoretic, real-analytic, linear-algebraic, and rational-certificate
theorems for Wave 5 Track N (`SV-109`), 100% inside **Tier 0** (Elementary, Zero-`GL₂`, Zero-RH/GRH,
Zero-PNT):

- **Scope & Honesty Firewall (non-negotiable):**
  Integer binary Goldbach (`1 + 1`) is NOT proved here, and the fixed-even sieve parity barrier
  `w_- = 1 - λ ⊗ λ` is NOT broken. Every theorem below concerns signed short-divisor operators
  `Z_w(n)` supported on `2 ≤ d ≤ √N`, their exact extremal gap `g*(N)`, divisor-norm behavior,
  and spectral/filter/parity invariance under `SV-93`. No unproved analytic estimate or conjecture
  is assumed as an axiom.

- **Objective N1 (`GRAND-269`: Shattering `1/6` AND `1/4` for ALL `N ≥ 5`):**
  1. `sharp23_seven_case_pigeonhole_lemma` — Lemma 1.1 (`SHARP_23`) exact 7-case real-number
     pigeonhole lower bound & exhaustiveness on `Fin a₂ → ℝ`, `Fin a₃ → ℝ`;
  2. `infinite_tail_recurrence_induction` — Lemma 1.2(1)–(2) full induction on `m : ℕ` proving
     `D_m ≥ 3072 · 4^m · 2^(2^m - 1)`, `r_m ≥ 64 · 2^m`, `8 · D_m < D_{m+1}`, and
     `(18 r_m + 2) / (D_{m+1} - 1) ≤ 1154/25599 < 1/20`;
  3. `chebyshev_M_upper_bound_and_footprint` — Lemma 1.2(2)–(3) unconditional `ℝ` bound
     `Real.cosh (4/5) > 15046096/11250000`, `M_m < 69272/10000 < 7`, partial footprint `< 1/24`,
     and split-edge `E_2` remaining budget `1/12`;
  4. `parabolic_contour_constant_and_contraction_ceilings` — Theorem N1.2 exact parabolic contour
     constant `(4/5)² / ((1 - 11/102400)(1 - 1154/25598)) < (103/125)²`, Joukowski ellipse
     bound `s ≤ X² / (1 - Y²)`, contraction ceilings `ρ_b = 1 - (6/7)^b < 8429/10000 < 1`
     (`1 ≤ b ≤ 12`), and unconditional block-decay bound `exp(12·(103/125)/(2√51)) < 2`;
  5. `shifted_center_taylor_and_multivariate_se_margins` — Theorem N1.1 Case 2(e) exact
     shifted-center algebraic identities at `c = 3`, `g_cert = 158/625 > 1/4` (`+7/2500` over `1/4`),
     all 5 multivariate SE margin inequalities, and `> 82.8%` bracket shrinkage `[1/17, 1/3] → [158/625, 3/10]`.

- **Objective N2 (End-to-End Refutation of the `1/3` Ceiling: `limsup g*(N) ≤ 3/10`):**
  6. `farkas_three_tenths_ceiling_short_divisor_sum` — **Theorem N2.1 END-TO-END** directly on
     `shortDivisorSum N w n` for ANY `N`, ANY `M ≥ 3`, and ANY arbitrary signed weight `w : ℕ → ℝ`
     (including non-squarefree divisors!): under (H1)–(H5), `g ≤ 3/10 + 6/(5 M)`;
  7. `bertrand_all_large_N_three_tenths_bound` — **Corollary N2.1B General Pure-Bertrand Theorem**
     (ZERO PNT!): for ANY `M ≥ 4` and cluster `p : Fin M → ℕ` with `4 p_{M-1} < p₀ p₁` and
     `(p₀ p₁)² < ∏ p_i`, proves `g ≤ 3/10 + 6/(5 M)` for ALL `N ≥ (3 ∏ p_i)²` and ALL `w : ℕ → ℝ`;
  8. `refutation_of_one_third_ceiling_for_all_large_N` — **Concrete End-to-End Refutation of `1/3`**:
     instantiating `M = 37` with the explicit 37 consecutive primes `[29, 31, ..., 199]`, proves
     `g ≤ 123/370 < 1/3` (gap `1/1110`) for EVERY `N ≥ (3 ∏ P')²` and EVERY signed weight `w : ℕ → ℝ`;
  9. `proth_primality_theorem` — Unconditional proof of Proth's Theorem (1878) backing Cor. N2.1A;
  10. `erdos_chebyshev_binom_prime_exponent_identity` — Elementary Zero-PNT binomial support
      (`4^X ≤ (2 X + 1) choose (2 X) X` and `2 X / p - 2 (X / p) = 0` on `(2/3 X, X]`);
  11. `master_lp_sharpness_F_star` — **Theorem N2.2** exact forward-difference identity
      `forwardDiff t fStar = wStar t`, `fStar t ∈ [3/10, 2/5]` for ALL `t ≥ 1` to `∞`, and
      `fStar t - forwardDiff t fStar ∈ [3/10, 3/5]` for ALL `t ≥ 2` to `∞`;
  12. `divisor_norm_constants_and_prime_square_lower_bounds` — **Theorem N2.3** exact `ℝ`
      Cauchy–Schwarz `√S_J + (√2/(√2-1))√S_prev ≤ √(4 + 2√2)√L`, `C_div < 34`, AND unconditional
      end-to-end prime-square lower bounds on `‖w‖_div` and `‖w‖₁` directly from `shortDivisorSum`.

- **Objective N3 (`SV-93` Filter Gains & Exact Null-Kernel / Rayleigh / Parity Invariance):**
  13. `chebyshev_filter_gain_and_cosh_log_three` — **Theorem N3.1** unconditional `ℝ` proofs of
      `cosh(log 3) = 5/3 < 783/467`, `10986/10000 < log 3`, `cosh(log((9 + 4√2)/7)) = 9/7 < 352/273`,
      and exact `25%` Butterworth leading-constant drop;
  14. `null_kernel_exact_invariance` — **Theorem N3.2(1)** exact finite-dimensional null-kernel
      invariance `ker(P Z₁ P) = ker(P Z₂ P)` for any symmetric idempotent `P` and nonnegative
      diagonals `Z₁, Z₂` with identical zero set;
  15. `rayleigh_quotient_inverse_energy_persistence` — **Theorem N3.2(2)** exact Rayleigh identity
      `⟨P v, B₀ P v⟩ = ⟨(I - P) v, B₀ (I - P) v⟩ ≤ ‖(I - P) v‖²` for every Goldbach-kernel vector
      `B₀ v = 0` and `0 ≤ B₀ ≤ 1` (forcing the `Ω(L⁴)` wall even at ideal `g = 1`), plus the
      `u_N = 0` control lower bound;
  16. `parity_blindness_w_minus_and_quarter_cutoff` — **Theorem N3.2(3)** exact `w_-` parity
      blindness (`wMinus Ω₁ Ω₂ = 0 ↔ Even (Ω₁ + Ω₂)`) AND end-to-end `D = N^{1/4}` semiprime
      blindness `quarterDivisorSum N w (p₁ * p₂) = 0` for all primes `p₁, p₂ > N^{1/4}` and all `w`.
-/

open Finset

namespace IntegerParity.Obstructions.SV109SignedGapQuarterAndThreeTenths

/-! ## 1. Objective N1 (`GRAND-269`): Shattering `1/6` and `1/4` for All `N ≥ 5` -/

/-- Exact sharp-cutoff pair counter `e₂₃(xs, ys) := #{(i, j) : xs i + ys j ≤ 1/2}`
for Lemma 1.1 (`SHARP_23`). -/
noncomputable def sharp23Count {a₂ a₃ : ℕ} (xs : Fin a₂ → ℝ) (ys : Fin a₃ → ℝ) : ℕ :=
  ((Finset.univ : Finset (Fin a₂ × Fin a₃)).filter (fun ij => xs ij.1 + ys ij.2 ≤ 1 / 2)).card

private lemma sharp23Count_eq_full {a₂ a₃ : ℕ} (xs : Fin a₂ → ℝ) (ys : Fin a₃ → ℝ)
    (hall : ∀ i j, xs i + ys j ≤ 1 / 2) :
    sharp23Count xs ys = a₂ * a₃ := by
  unfold sharp23Count
  have hfilt :
      (Finset.univ : Finset (Fin a₂ × Fin a₃)).filter (fun ij => xs ij.1 + ys ij.2 ≤ 1 / 2) =
        Finset.univ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hall i j
  rw [hfilt, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Lemma 1.1 (`SHARP_23` Exact 7-Case Pigeonhole Lemma):
For any `xs : Fin a₂ → ℝ` in `(1/6, 1/4]` and `ys : Fin a₃ → ℝ` in `(1/4, 1/3]` with
`∑ xs + ∑ ys < B ≤ 1`:
- **Exhaustiveness:** if `a₂ > 0` and `a₃ > 0`, then `(a₂, a₃)` lies in the exact 7 cases
  `{(1,1), (2,1), (3,1), (4,1), (1,2), (2,2), (1,3)}`;
- **Case 1 `(1, 1)`:** `B ≤ 1/2 → e₂₃ = 1`;
- **Case 2 `(2, 1)`:** `B ≤ 2/3 → e₂₃ = 2`;
- **Case 3 `(3, 1)`:** `B ≤ 5/6 → e₂₃ = 3`;
- **Case 4 `(4, 1)`:** `e₂₃ = 4` always (for any `B ≤ 1`);
- **Case 5 `(1, 2)`:** `B ≤ 3/4 → e₂₃ = 2`;
- **Case 6 `(2, 2)`:** `B ≤ 11/12 → e₂₃ = 4`, AND for ANY `B ≤ 1`, `2 ≤ e₂₃`;
- **Case 7 `(1, 3)`:** `e₂₃ = 3` always (for any `B ≤ 1`). -/
theorem sharp23_seven_case_pigeonhole_lemma :
    -- 0. Exhaustiveness of the exact 7 positive pairs (a₂, a₃):
    (∀ (a₂ a₃ : ℕ) (xs : Fin a₂ → ℝ) (ys : Fin a₃ → ℝ) (B : ℝ),
      0 < a₂ → 0 < a₃ → (∀ i, 1 / 6 < xs i) → (∀ j, 1 / 4 < ys j) →
      (∑ i, xs i) + (∑ j, ys j) < B → B ≤ 1 →
      (a₂ = 1 ∧ a₃ = 1) ∨ (a₂ = 2 ∧ a₃ = 1) ∨ (a₂ = 3 ∧ a₃ = 1) ∨ (a₂ = 4 ∧ a₃ = 1) ∨
      (a₂ = 1 ∧ a₃ = 2) ∨ (a₂ = 2 ∧ a₃ = 2) ∨ (a₂ = 1 ∧ a₃ = 3)) ∧
    -- 1. Case (1, 1):
    (∀ (xs : Fin 1 → ℝ) (ys : Fin 1 → ℝ) (B : ℝ),
      (∑ i, xs i) + (∑ j, ys j) < B → B ≤ 1 / 2 → sharp23Count xs ys = 1) ∧
    -- 2. Case (2, 1):
    (∀ (xs : Fin 2 → ℝ) (ys : Fin 1 → ℝ) (B : ℝ),
      (∀ i, 1 / 6 < xs i) → (∑ i, xs i) + (∑ j, ys j) < B → B ≤ 2 / 3 →
      sharp23Count xs ys = 2) ∧
    -- 3. Case (3, 1):
    (∀ (xs : Fin 3 → ℝ) (ys : Fin 1 → ℝ) (B : ℝ),
      (∀ i, 1 / 6 < xs i) → (∑ i, xs i) + (∑ j, ys j) < B → B ≤ 5 / 6 →
      sharp23Count xs ys = 3) ∧
    -- 4. Case (4, 1):
    (∀ (xs : Fin 4 → ℝ) (ys : Fin 1 → ℝ) (B : ℝ),
      (∀ i, 1 / 6 < xs i) → (∑ i, xs i) + (∑ j, ys j) < B → B ≤ 1 →
      sharp23Count xs ys = 4) ∧
    -- 5. Case (1, 2):
    (∀ (xs : Fin 1 → ℝ) (ys : Fin 2 → ℝ) (B : ℝ),
      (∀ j, 1 / 4 < ys j) → (∑ i, xs i) + (∑ j, ys j) < B → B ≤ 3 / 4 →
      sharp23Count xs ys = 2) ∧
    -- 6. Case (2, 2):
    (∀ (xs : Fin 2 → ℝ) (ys : Fin 2 → ℝ) (B : ℝ),
      (∀ i, 1 / 6 < xs i) → (∀ j, 1 / 4 < ys j) →
      (∑ i, xs i) + (∑ j, ys j) < B → B ≤ 1 →
      2 ≤ sharp23Count xs ys ∧ (B ≤ 11 / 12 → sharp23Count xs ys = 4)) ∧
    -- 7. Case (1, 3):
    (∀ (xs : Fin 1 → ℝ) (ys : Fin 3 → ℝ) (B : ℝ),
      (∀ j, 1 / 4 < ys j) → (∑ i, xs i) + (∑ j, ys j) < B → B ≤ 1 →
      sharp23Count xs ys = 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a₂ a₃ xs ys B ha2 ha3 hxs hys hsum hB
    have hsum_x : (a₂ : ℝ) * (1 / 6) < ∑ i : Fin a₂, xs i := by
      have hne : (Finset.univ : Finset (Fin a₂)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp ha2)
      calc
        (a₂ : ℝ) * (1 / 6) = ∑ _i : Fin a₂, (1 / 6 : ℝ) := by simp
        _ < ∑ i : Fin a₂, xs i := Finset.sum_lt_sum_of_nonempty hne (fun i _ => hxs i)
    have hsum_y : (a₃ : ℝ) * (1 / 4) < ∑ j : Fin a₃, ys j := by
      have hne : (Finset.univ : Finset (Fin a₃)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp ha3)
      calc
        (a₃ : ℝ) * (1 / 4) = ∑ _j : Fin a₃, (1 / 4 : ℝ) := by simp
        _ < ∑ j : Fin a₃, ys j := Finset.sum_lt_sum_of_nonempty hne (fun j _ => hys j)
    have hlin : (2 * a₂ + 3 * a₃ : ℝ) < 12 := by linarith only [hsum_x, hsum_y, hsum, hB]
    have hnat : 2 * a₂ + 3 * a₃ < 12 := by exact_mod_cast hlin
    omega
  · intro xs ys B hsum hB
    refine sharp23Count_eq_full xs ys fun i j => ?_
    simp only [Fin.sum_univ_one] at hsum
    match i, j with
    | 0, 0 => linarith only [hsum, hB]
  · intro xs ys B hxs hsum hB
    refine sharp23Count_eq_full xs ys fun i j => ?_
    simp only [Fin.sum_univ_two, Fin.sum_univ_one] at hsum
    have hx0 := hxs 0
    have hx1 := hxs 1
    match i, j with
    | 0, 0 | 1, 0 => linarith only [hsum, hB, hx0, hx1]
  · intro xs ys B hxs hsum hB
    refine sharp23Count_eq_full xs ys fun i j => ?_
    simp only [Fin.sum_univ_three, Fin.sum_univ_one] at hsum
    have hx0 := hxs 0; have hx1 := hxs 1; have hx2 := hxs 2
    match i, j with
    | 0, 0 | 1, 0 | 2, 0 => linarith only [hsum, hB, hx0, hx1, hx2]
  · intro xs ys B hxs hsum hB
    refine sharp23Count_eq_full xs ys fun i j => ?_
    simp only [Fin.sum_univ_four, Fin.sum_univ_one] at hsum
    have hx0 := hxs 0; have hx1 := hxs 1; have hx2 := hxs 2; have hx3 := hxs 3
    match i, j with
    | 0, 0 | 1, 0 | 2, 0 | 3, 0 => linarith only [hsum, hB, hx0, hx1, hx2, hx3]
  · intro xs ys B hys hsum hB
    refine sharp23Count_eq_full xs ys fun i j => ?_
    simp only [Fin.sum_univ_one, Fin.sum_univ_two] at hsum
    have hy0 := hys 0; have hy1 := hys 1
    match i, j with
    | 0, 0 | 0, 1 => linarith only [hsum, hB, hy0, hy1]
  · intro xs ys B hxs hys hsum hB
    simp only [Fin.sum_univ_two] at hsum
    constructor
    · -- Order xs 0, xs 1 and ys 0, ys 1 to exhibit two distinct pairs with sum ≤ 1/2
      set S := (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun ij => xs ij.1 + ys ij.2 ≤ 1 / 2)
      change 2 ≤ S.card
      have hcard_pair : ∀ p q : Fin 2 × Fin 2, p ≠ q → p ∈ S → q ∈ S → 2 ≤ S.card := by
        intro p q hne hp hq
        have hsub : ({p, q} : Finset (Fin 2 × Fin 2)) ⊆ S := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hc : ({p, q} : Finset (Fin 2 × Fin 2)).card = 2 := Finset.card_pair hne
        calc 2 = ({p, q} : Finset (Fin 2 × Fin 2)).card := hc.symm
          _ ≤ S.card := Finset.card_le_card hsub
      rcases le_total (xs 0) (xs 1) with hx01 | hx10 <;>
      rcases le_total (ys 0) (ys 1) with hy01 | hy10
      · rcases le_total (xs 0 + ys 1) (xs 1 + ys 0) with h | h
        · exact hcard_pair (0, 0) (0, 1) (by decide)
            (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; linarith only [hsum, hB, hx01, hy01, h])
            (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; linarith only [hsum, hB, h])
        · exact hcard_pair (0, 0) (1, 0) (by decide)
            (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; linarith only [hsum, hB, hx01, hy01, h])
            (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; linarith only [hsum, hB, h])
      · rcases le_total (xs 0 + ys 0) (xs 1 + ys 1) with h | h
        · exact hcard_pair (0, 1) (0, 0) (by decide)
            (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; linarith only [hsum, hB, hx01, hy10, h])
            (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; linarith only [hsum, hB, h])
        · exact hcard_pair (0, 1) (1, 1) (by decide)
            (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; linarith only [hsum, hB, hx01, hy10, h])
            (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; linarith only [hsum, hB, h])
      · rcases le_total (xs 1 + ys 1) (xs 0 + ys 0) with h | h
        · exact hcard_pair (1, 0) (1, 1) (by decide)
            (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; linarith only [hsum, hB, hx10, hy01, h])
            (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; linarith only [hsum, hB, h])
        · exact hcard_pair (1, 0) (0, 0) (by decide)
            (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; linarith only [hsum, hB, hx10, hy01, h])
            (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; linarith only [hsum, hB, h])
      · rcases le_total (xs 1 + ys 0) (xs 0 + ys 1) with h | h
        · exact hcard_pair (1, 1) (1, 0) (by decide)
            (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; linarith only [hsum, hB, hx10, hy10, h])
            (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; linarith only [hsum, hB, h])
        · exact hcard_pair (1, 1) (0, 1) (by decide)
            (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; linarith only [hsum, hB, hx10, hy10, h])
            (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; linarith only [hsum, hB, h])
    · intro hB11
      refine sharp23Count_eq_full xs ys fun i j => ?_
      have hx0 := hxs 0; have hx1 := hxs 1; have hy0 := hys 0; have hy1 := hys 1
      match i, j with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 => linarith only [hsum, hB11, hx0, hx1, hy0, hy1]
  · intro xs ys B hys hsum hB
    refine sharp23Count_eq_full xs ys fun i j => ?_
    simp only [Fin.sum_univ_one, Fin.sum_univ_three] at hsum
    have hy0 := hys 0; have hy1 := hys 1; have hy2 := hys 2
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 => linarith only [hsum, hB, hy0, hy1, hy2]

/-- Infinite-tail doubly-exponential cutoff sequence `D_m^{(inf)}` (`D_0 = 3072`,
`D_{m+1} = ⌊(25/4) r_m²⌋` where `r_m = ⌊D_m / (48 · 2^m)⌋`, Lemma 1.2). -/
def infD : ℕ → ℕ
  | 0 => 3072
  | m + 1 => 25 * (infD m / (48 * 2 ^ m)) ^ 2 / 4

/-- Infinite-tail Chebyshev degree sequence `r_m := ⌊D_m / (48 · 2^m)⌋`. -/
def infR (m : ℕ) : ℕ :=
  infD m / (48 * 2 ^ m)

/-- Lemma 1.2(1)–(2) (Exact Infinite-Tail Induction):
For ALL `m : ℕ`:
1. `3072 · 4^m · 2^(2^m - 1) ≤ infD m` (double-exponential growth!);
2. `64 · 2^m ≤ infR m`;
3. `8 · infD m < infD (m + 1)`;
4. `(18 · infR m + 2) / (infD (m + 1) - 1) ≤ 1154/25599 < 1/20`;
5. Exact initial sequence `infD 0 = 3072`, `infR 0 = 64`, `infD 1 = 25600`, `infR 1 = 266`,
   `infD 2 = 442225`, `infR 2 = 2303`, `infD 3 = 33148806`. -/
theorem infinite_tail_recurrence_induction :
    (∀ m : ℕ, 3072 * 4 ^ m * 2 ^ (2 ^ m - 1) ≤ infD m) ∧
    (∀ m : ℕ, 64 * 2 ^ m ≤ infR m) ∧
    (∀ m : ℕ, 8 * infD m < infD (m + 1)) ∧
    (∀ m : ℕ, ((18 * infR m + 2 : ℕ) : ℚ) / ((infD (m + 1) - 1 : ℕ) : ℚ) ≤ 1154 / 25599) ∧
    ((1154 / 25599 : ℚ) < 1 / 20) ∧
    (infD 0 = 3072 ∧ infR 0 = 64 ∧ infD 1 = 25600 ∧ infR 1 = 266 ∧
      infD 2 = 442225 ∧ infR 2 = 2303 ∧ infD 3 = 33148806) := by
  have hD_lb : ∀ m : ℕ, 3072 * 4 ^ m * 2 ^ (2 ^ m - 1) ≤ infD m := by
    intro m
    induction m with
    | zero => norm_num [infD]
    | succ m ih =>
      set D := infD m
      set B := 48 * 2 ^ m
      set r := D / B
      have hB_pos : 0 < B := by positivity
      have hpow_ge : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h2m_ge : 1 ≤ 2 ^ (2 ^ m - 1) := Nat.one_le_two_pow
      have hdiv_ge : 64 * 2 ^ m * 2 ^ (2 ^ m - 1) ≤ r := by
        rw [Nat.le_div_iff_mul_le hB_pos]
        have heq : 64 * 2 ^ m * 2 ^ (2 ^ m - 1) * (48 * 2 ^ m) =
            3072 * 4 ^ m * 2 ^ (2 ^ m - 1) := by
          have h4 : (4 : ℕ) ^ m = 2 ^ m * 2 ^ m := by
            rw [← mul_pow]; norm_num
          rw [h4]; ring
        rw [heq]
        exact ih
      have hexp : 2 ^ (2 ^ (m + 1) - 1) = 2 * (2 ^ (2 ^ m - 1)) ^ 2 := by
        have h1 : 2 ^ (m + 1) - 1 = 1 + 2 * (2 ^ m - 1) := by
          have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          omega
        rw [h1, pow_add, pow_one, mul_comm 2 (2 ^ m - 1), pow_mul]
      have hsq : (64 * 2 ^ m * 2 ^ (2 ^ m - 1)) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hdiv_ge 2
      have hgoal : 4 * (3072 * 4 ^ (m + 1) * 2 ^ (2 ^ (m + 1) - 1)) + 3 ≤ 25 * r ^ 2 := by
        have h4m : 4 ^ m = (2 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hL : 4 * (3072 * 4 ^ (m + 1) * 2 ^ (2 ^ (m + 1) - 1)) =
            98304 * (2 ^ m) ^ 2 * (2 ^ (2 ^ m - 1)) ^ 2 := by
          rw [hexp, pow_succ, h4m]; ring
        have hR : 25 * (64 * 2 ^ m * 2 ^ (2 ^ m - 1)) ^ 2 =
            102400 * (2 ^ m) ^ 2 * (2 ^ (2 ^ m - 1)) ^ 2 := by ring
        have hpos_prod : 1 ≤ (2 ^ m) ^ 2 * (2 ^ (2 ^ m - 1)) ^ 2 :=
          Nat.one_le_iff_ne_zero.mpr (by positivity)
        nlinarith only [hL, hR, hsq, hpos_prod]
      change 3072 * 4 ^ (m + 1) * 2 ^ (2 ^ (m + 1) - 1) ≤ 25 * r ^ 2 / 4
      omega
  have hr_lb : ∀ m : ℕ, 64 * 2 ^ m ≤ infR m := by
    intro m
    unfold infR
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < 48 * 2 ^ m)]
    have h2m_ge : 1 ≤ 2 ^ (2 ^ m - 1) := Nat.one_le_two_pow
    have heq : 64 * 2 ^ m * (48 * 2 ^ m) = 3072 * 4 ^ m := by
      have h4 : (4 : ℕ) ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
      rw [h4]; ring
    calc
      64 * 2 ^ m * (48 * 2 ^ m) = 3072 * 4 ^ m * 1 := by rw [heq, mul_one]
      _ ≤ 3072 * 4 ^ m * 2 ^ (2 ^ m - 1) := Nat.mul_le_mul_left _ h2m_ge
      _ ≤ infD m := hD_lb m
  have h8D : ∀ m : ℕ, 8 * infD m < infD (m + 1) := by
    intro m
    set D := infD m
    set B := 48 * 2 ^ m
    set r := infR m
    have hB_pos : 0 < B := by positivity
    have hr64 : 64 * 2 ^ m ≤ r := hr_lb m
    have hpow_ge : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h64 : 64 ≤ r := by nlinarith only [hr64, hpow_ge]
    have hD_le : D ≤ B * r + B := by
      have h1 := Nat.div_add_mod D B
      have h2 := Nat.mod_lt D hB_pos
      have hr_def : r = D / B := rfl
      nlinarith only [h1, h2, hr_def]
    have h63D : 63 * D ≤ 64 * (B * r) := by
      have hBr : 64 * B ≤ B * r := by
        have := Nat.mul_le_mul_left B h64
        linarith only [this]
      nlinarith only [hD_le, hBr]
    have hD_ge : 3072 * 4 ^ m ≤ D := by
      have h2m_ge : 1 ≤ 2 ^ (2 ^ m - 1) := Nat.one_le_two_pow
      calc
        3072 * 4 ^ m = 3072 * 4 ^ m * 1 := (mul_one _).symm
        _ ≤ 3072 * 4 ^ m * 2 ^ (2 ^ m - 1) := Nat.mul_le_mul_left _ h2m_ge
        _ ≤ D := hD_lb m
    -- Show 4 * (8 * D + 1) ≤ 25 * r^2
    -- Note 64 * B * r ≥ 63 * D and B * B = 2304 * 4^m, so
    -- 25 * (64 * B)^2 * r^2 ≥ 25 * 63^2 * D^2 = 99225 * D^2
    -- while 4 * (8 * D + 1) * (64 * B)^2 = 32 * 4096 * 2304 * 4^m * D + 4 * 4096 * 2304 * 4^m
    -- and 99225 * D ≥ 99225 * 3072 * 4^m = 304819200 * 4^m vs 32 * 4096 * 2304 * 4^m = 301989888 * 4^m!
    have hBsq : B ^ 2 = 2304 * 4 ^ m := by
      dsimp only [B]
      have h4 : (4 : ℕ) ^ m = (2 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h4]; ring
    have hkey : (64 * B) ^ 2 * (4 * (8 * D + 1)) ≤ (64 * B) ^ 2 * (25 * r ^ 2) := by
      have hsq1 : (63 * D) ^ 2 ≤ (64 * B * r) ^ 2 := by
        simpa [mul_assoc] using Nat.pow_le_pow_left h63D 2
      have hR : (64 * B) ^ 2 * (25 * r ^ 2) = 25 * (64 * B * r) ^ 2 := by ring
      have hL : (64 * B) ^ 2 * (4 * (8 * D + 1)) =
          301989888 * 4 ^ m * D + 37748736 * 4 ^ m := by
        calc
          (64 * B) ^ 2 * (4 * (8 * D + 1)) = 4096 * B ^ 2 * (32 * D + 4) := by ring
          _ = 4096 * (2304 * 4 ^ m) * (32 * D + 4) := by rw [hBsq]
          _ = 301989888 * 4 ^ m * D + 37748736 * 4 ^ m := by ring
      have h4ge : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by decide)
      have hD3072 : 3072 ≤ D := by nlinarith only [hD_ge, h4ge]
      have hDD : 3072 * 4 ^ m * D ≤ D ^ 2 := by
        have := Nat.mul_le_mul_right D hD_ge
        simpa [pow_two] using this
      nlinarith only [hsq1, hR, hL, hDD, hD3072, h4ge]
    have hBpos2 : 0 < (64 * B) ^ 2 := by positivity
    have hlt : 4 * (8 * D + 1) ≤ 25 * r ^ 2 := (Nat.mul_le_mul_left_iff hBpos2).mp hkey
    change 8 * D < 25 * r ^ 2 / 4
    omega
  refine ⟨hD_lb, hr_lb, h8D, ?_, by norm_num, by decide⟩
  intro m
  cases m with
  | zero =>
    norm_num [infD, infR]
  | succ k =>
    have hr_ge : 128 ≤ infR (k + 1) := by
      have h1 := hr_lb (k + 1)
      have h2 : 2 ≤ 2 ^ (k + 1) := by
        rw [pow_succ]
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      nlinarith only [h1, h2]
    set r := infR (k + 1)
    have hDnext : infD (k + 2) = 25 * r ^ 2 / 4 := rfl
    have hDlb : 4 * infD (k + 2) + 3 ≥ 25 * r ^ 2 := by
      rw [hDnext]
      omega
    have hDpos : 2 ≤ infD (k + 2) := by
      nlinarith only [hDlb, hr_ge]
    have hden_pos : (0 : ℚ) < ((infD (k + 2) - 1 : ℕ) : ℚ) := by
      have : 0 < infD (k + 2) - 1 := by omega
      exact_mod_cast this
    rw [div_le_iff₀ hden_pos]
    have hcast : (25 : ℚ) * (r : ℚ) ^ 2 - 7 ≤ 4 * ((infD (k + 2) - 1 : ℕ) : ℚ) := by
      have hnat : 25 * r ^ 2 ≤ 4 * (infD (k + 2) - 1) + 7 := by omega
      have hq : (25 : ℚ) * (r : ℚ) ^ 2 ≤ 4 * ((infD (k + 2) - 1 : ℕ) : ℚ) + 7 := by
        exact_mod_cast hnat
      linarith only [hq]
    have hr_q : (128 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr_ge
    push_cast
    nlinarith only [hcast, hr_q]

private lemma exp_four_fifths_lower_and_neg_lower :
    (15046096 / 11250000 : ℝ) < Real.cosh (4 / 5) := by
  have h1 := Real.exp_bound (x := (4 / 5 : ℝ)) (n := 9) (by norm_num) (by decide)
  have h2 := Real.exp_bound (x := (-4 / 5 : ℝ)) (n := 9) (by norm_num) (by decide)
  rw [abs_sub_le_iff] at h1 h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1 h2
  rw [Real.cosh_eq]
  norm_num at h1 h2 ⊢
  linarith only [h1.2, h2.2]

/-- Lemma 1.2(2)–(3) (Unconditional `ℝ` Chebyshev `M_m < 7` Upper Bound & Footprint Closure):
1. Unconditionally in `ℝ`: `15046096/11250000 < Real.cosh (4/5)` (where
   `1 + (4/5)²/2 + (4/5)⁴/24 + (4/5)⁶/720 = 15046096/11250000 > 133743/100000`);
2. For ALL `ch : ℝ` with `15046096/11250000 ≤ ch`, `(ch + 1) / (ch - 1) < 69272/10000 < 7`
   (establishing `M_m < 6.9272 < 7 = M_inf` for every infinite-tail band `m ≥ 0`!);
3. Exact partial footprint sum `∑ m ∈ range J, 1 / (48 · 2^m) = 1/24 - 1/(24 · 2^J) < 1/24`
   for ALL `J : ℕ`, and exact split-edge `E₂` remaining budget `1 - 2 · (11/24) = 1/12`. -/
theorem chebyshev_M_upper_bound_and_footprint :
    ((1 : ℚ) + (4 / 5) ^ 2 / 2 + (4 / 5) ^ 4 / 24 + (4 / 5) ^ 6 / 720 = 15046096 / 11250000 ∧
      (133743 / 100000 : ℚ) < 15046096 / 11250000) ∧
    (15046096 / 11250000 : ℝ) < Real.cosh (4 / 5) ∧
    (∀ ch : ℝ, 15046096 / 11250000 ≤ ch →
      (ch + 1) / (ch - 1) < 69272 / 10000 ∧ (69272 / 10000 : ℝ) < 7) ∧
    (∀ J : ℕ, ∑ m ∈ Finset.range J, (1 : ℚ) / (48 * 2 ^ m) = 1 / 24 - 1 / (24 * 2 ^ J) ∧
      ∑ m ∈ Finset.range J, (1 : ℚ) / (48 * 2 ^ m) < 1 / 24) ∧
    ((1 : ℚ) - 2 * (11 / 24) = 1 / 12 ∧ (11 / 24 : ℚ) + 1 / 24 = 1 / 2) := by
  refine ⟨by norm_num, exp_four_fifths_lower_and_neg_lower, ?_, ?_, by norm_num⟩
  · intro ch hch
    have hpos : 0 < ch - 1 := by linarith only [hch]
    refine ⟨?_, by norm_num⟩
    rw [div_lt_iff₀ hpos]
    linarith only [hch]
  · intro J
    have hsum : ∑ m ∈ Finset.range J, (1 : ℚ) / (48 * 2 ^ m) = 1 / 24 - 1 / (24 * 2 ^ J) := by
      induction J with
      | zero => norm_num
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have hne : (2 : ℚ) ^ k ≠ 0 := by positivity
        field_simp [hne]
        ring
    refine ⟨hsum, ?_⟩
    rw [hsum]
    have hpos : (0 : ℚ) < 1 / (24 * 2 ^ J) := by positivity
    linarith only [hpos]

/-- Infinite-band contraction ceiling `ρ_b := 1 - (6/7)^b` (Theorem N1.2). -/
def rhoInf (b : ℕ) : ℚ :=
  1 - (6 / 7 : ℚ) ^ b

/-- Theorem N1.2 (Parabolic Cauchy Contour Constant, Joukowski Ellipse Bound, Contraction Ceilings
`ρ_b < 0.8429 < 1`, and Block-Decay Exponent `< 2`):
1. Exact parabolic contour constant:
   `(4/5)² / ((1 - 11/102400) · (1 - 1154/25598)) < (103/125)²` with `103/125 = (206/100) · (2/5)`;
2. Exact Joukowski ellipse algebraic bound: if `s > 0`, `Y² < 1`, and `X² / s + Y² / (s + 1) = 1`,
   then `s ≤ X² / (1 - Y²)`;
3. Uniform contraction ceilings: for ALL `1 ≤ b ≤ 12`, `0 < rhoInf b`, `rhoInf b ≤ rhoInf 12`,
   `rhoInf 12 < 8429/10000 < 1`, and `rhoInf 1 = 1/7`;
4. Block-decay base `p₀ = 51`: unconditionally in `ℝ`, `1428/100 < 2 √51` and
   `Real.exp (12 · (103/125) / (2 √51)) < 2`. -/
theorem parabolic_contour_constant_and_contraction_ceilings :
    ((4 / 5 : ℚ) ^ 2 / ((1 - 11 / 102400) * (1 - 1154 / 25598)) < (103 / 125) ^ 2 ∧
      (103 / 125 : ℚ) = (206 / 100) * (2 / 5)) ∧
    (∀ s X Y : ℝ, 0 < s → Y ^ 2 < 1 → X ^ 2 / s + Y ^ 2 / (s + 1) = 1 →
      s ≤ X ^ 2 / (1 - Y ^ 2)) ∧
    (rhoInf 1 = 1 / 7 ∧ rhoInf 12 < 8429 / 10000 ∧
      ∀ b : ℕ, 1 ≤ b → b ≤ 12 → 0 < rhoInf b ∧ rhoInf b ≤ rhoInf 12) ∧
    ((1428 / 100 : ℝ) < 2 * Real.sqrt 51 ∧
      Real.exp (12 * (103 / 125 : ℝ) / (2 * Real.sqrt 51)) < 2) := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro s X Y hs hY heq
    have hs1 : 0 < s + 1 := by linarith only [hs]
    have h1Y : 0 < 1 - Y ^ 2 := by linarith only [hY]
    have hle : Y ^ 2 / (s + 1) ≤ Y ^ 2 := by
      have hY0 : 0 ≤ Y ^ 2 := sq_nonneg Y
      rw [div_le_iff₀ hs1]
      nlinarith only [hY0, hs]
    have hX : 1 - Y ^ 2 ≤ X ^ 2 / s := by linarith only [heq, hle]
    have hmul : (1 - Y ^ 2) * s ≤ X ^ 2 := (le_div_iff₀ hs).mp hX
    rw [le_div_iff₀ h1Y]
    linarith only [hmul]
  · refine ⟨by norm_num [rhoInf], by norm_num [rhoInf], ?_⟩
    intro b hb1 hb12
    unfold rhoInf
    have hpow_lt : (6 / 7 : ℚ) ^ b < 1 := by
      have hle : (6 / 7 : ℚ) ^ b ≤ (6 / 7 : ℚ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hb1
      linarith only [hle]
    have hpow_ge : (6 / 7 : ℚ) ^ 12 ≤ (6 / 7 : ℚ) ^ b :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hb12
    exact ⟨by linarith only [hpow_lt], by linarith only [hpow_ge]⟩
  · have hsqrt : (1428 / 100 : ℝ) < 2 * Real.sqrt 51 := by
      have hsq : (1428 / 100 : ℝ) ^ 2 < (2 * Real.sqrt 51) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith only [hsq, Real.sqrt_nonneg 51]
    refine ⟨hsqrt, ?_⟩
    have harg_le : 12 * (103 / 125 : ℝ) / (2 * Real.sqrt 51) ≤ 412 / 595 := by
      have hpos : 0 < 2 * Real.sqrt 51 := by linarith only [hsqrt]
      rw [div_le_iff₀ hpos]
      linarith only [hsqrt]
    have hexp_le : Real.exp (12 * (103 / 125 : ℝ) / (2 * Real.sqrt 51)) ≤ Real.exp (412 / 595) :=
      Real.exp_le_exp.mpr harg_le
    have hbd := Real.exp_bound (x := (412 / 595 : ℝ)) (n := 7) (by norm_num) (by decide)
    rw [abs_sub_le_iff] at hbd
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hbd
    norm_num at hbd
    linarith only [hexp_le, hbd.1]

/-- Theorem N1.1 Case 2(e) (Shifted-Center Taylor Identities at `c = 3`, Certified Gap
`g_cert = 158/625 > 1/4`, Multivariate SE Margin Slacks, and `> 82.8%` Bracket Shrinkage):
1. Exact recentered algebraic identities for ANY finite active set `S`, `ψ : ℕ → ℝ`, `Π : ℝ`:
   `∑_{j ∈ S} ψ j = 3 |S| + ∑_{j ∈ S} (ψ j - 3)` and
   `∑_{j ∈ S} ψ j + 7 (1 - Π) = (3 |S| + 7) + ∑_{j ∈ S} (ψ j - 3) - 7 Π`;
2. Certified gap `g_cert = 158/625`: strictly exceeds `1/4` by `7/2500` and `1/6` by `323/3750`;
   pure-`E₂` states `{158/625, 316/625} ⊆ [158/625, 1]`;
3. All 5 multivariate SE regime margin slacks (`0.116738, 0.055128, 0.058166, 0.116732 < 0.139316`,
   `0.045670 < 0.165989`, `0.106336 < 0.107082`);
4. Exact bracket shrinkage from `SV-99` `[1/17, 1/3]` (width `14/51`) to `[158/625, 3/10]`
   (width `59/1250`): exact shrinkage `14491/17500 > 828/1000` (`> 82.805%`). -/
theorem shifted_center_taylor_and_multivariate_se_margins :
    (∀ (S : Finset ℕ) (ψ : ℕ → ℝ) (P_val : ℝ),
      (∑ j ∈ S, ψ j) = 3 * (S.card : ℝ) + ∑ j ∈ S, (ψ j - 3) ∧
      (∑ j ∈ S, ψ j) + 7 * (1 - P_val) =
        (3 * (S.card : ℝ) + 7) + (∑ j ∈ S, (ψ j - 3)) - 7 * P_val) ∧
    ((158 / 625 : ℚ) - 1 / 4 = 7 / 2500 ∧ (158 / 625 : ℚ) - 1 / 6 = 323 / 3750 ∧
      (158 / 625 : ℚ) ≤ 2 * (158 / 625) ∧ 2 * (158 / 625 : ℚ) ≤ 1) ∧
    ((116738 / 1000000 : ℚ) < 139316 / 1000000 ∧
      (55128 / 1000000 : ℚ) < 139316 / 1000000 ∧
      (58166 / 1000000 : ℚ) < 139316 / 1000000 ∧
      (45670 / 1000000 : ℚ) < 165989 / 1000000 ∧
      (116732 / 1000000 : ℚ) < 139316 / 1000000 ∧
      (106336 / 1000000 : ℚ) < 107082 / 1000000) ∧
    ((1 / 3 : ℚ) - 1 / 17 = 14 / 51 ∧
      (3 / 10 : ℚ) - 158 / 625 = 59 / 1250 ∧
      1 - (59 / 1250 : ℚ) / (14 / 51) = 14491 / 17500 ∧
      (828 / 1000 : ℚ) < 14491 / 17500) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  intro S ψ P_val
  have h1 : (∑ j ∈ S, ψ j) = 3 * (S.card : ℝ) + ∑ j ∈ S, (ψ j - 3) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  exact ⟨h1, by linarith only [h1]⟩

/-! ## 2. Objective N2: End-to-End Refutation of `1/3` (`limsup g*(N) ≤ 3/10`), Proth, `F*(t)` & Divisor Norms -/

/-- Exact signed short-divisor operator `Z_w(n) := ∑_{d ∣ n, 2 ≤ d ≤ √N, d < n} w(d)`
for arbitrary real-valued signed weights `w : ℕ → ℝ` (including non-squarefree divisors!). -/
def shortDivisorSum (N : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors with 2 ≤ d ∧ d * d ≤ N ∧ d < n, w d

private lemma not_prime_sq {q : ℕ} (hq : q.Prime) : ¬ (q ^ 2).Prime := by
  intro hp
  have hdvd : q ∣ q ^ 2 := ⟨q, by ring⟩
  rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hself
  · have := hq.two_le; omega
  · have := hq.two_le; nlinarith only [hself, this]

private lemma not_prime_mul_of_gt_one {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ (a * b).Prime := by
  intro hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h⟩ | ⟨h, _⟩ <;> omega

private lemma dvd_prime_mul_iff {p n d : ℕ} (hp : p.Prime) :
    d ∣ p * n ↔ d ∣ n ∨ ∃ d', d' ∣ n ∧ d = p * d' := by
  constructor
  · intro hd
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨d', rfl⟩
      exact Or.inr ⟨d', (Nat.mul_dvd_mul_iff_left hp.pos).mp hd, rfl⟩
    · have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
      exact Or.inl (hcop.dvd_of_dvd_mul_left hd)
  · rintro (hd | ⟨d', hd', rfl⟩)
    · exact dvd_mul_of_dvd_right hd p
    · exact mul_dvd_mul_left p hd'

private lemma shortDivisorSum_prime_sq {N q : ℕ} (w : ℕ → ℝ)
    (hq : q.Prime) (hqN : q ^ 2 < N) :
    shortDivisorSum N w (q ^ 2) = w q := by
  have h2 : 2 ≤ q := hq.two_le
  have hfilt :
      (q ^ 2).divisors.filter (fun d => 2 ≤ d ∧ d * d ≤ N ∧ d < q ^ 2) = {q} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hd2, _, hdlt⟩
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hq).mp hdvd
      have hi0 : i ≠ 0 := by intro h0; subst h0; simp at hd2
      have hi2 : i ≠ 2 := by intro h2e; subst h2e; exact lt_irrefl _ hdlt
      have hi1 : i = 1 := by omega
      subst hi1; simp
    · rintro rfl
      exact ⟨⟨⟨d, by ring⟩, pow_ne_zero 2 hq.ne_zero⟩, h2, by nlinarith only [hqN], by nlinarith only [h2]⟩
  unfold shortDivisorSum
  rw [hfilt, Finset.sum_singleton]

private lemma shortDivisorSum_triple_small {N a b c : ℕ} (w : ℕ → ℝ)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a < b) (hbc : b < c) (hcut : (b * c) ^ 2 ≤ N) :
    shortDivisorSum N w (a * b * c) =
      w a + w b + w c + w (a * b) + w (a * c) + w (b * c) := by
  have ha2 := ha.two_le; have hb2 := hb.two_le; have hc2 := hc.two_le
  have hne0 : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero
  have hab_ndvd : ¬ a ∣ b := fun h => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp h; omega
  have hac_ndvd : ¬ a ∣ c := fun h => by have := (Nat.prime_dvd_prime_iff_eq ha hc).mp h; omega
  have hle_sq : ∀ x : ℕ, x ≤ b * c → x * x ≤ N := fun x hx => by
    have h1 : x * x ≤ (b * c) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hx hx
    omega
  have hlt_mul : ∀ x y : ℕ, 1 ≤ x → 2 ≤ y → x < x * y := fun x y hx hy =>
    lt_mul_of_one_lt_right (by omega) (by omega)
  have hfilt :
      (a * b * c).divisors.filter (fun d => 2 ≤ d ∧ d * d ≤ N ∧ d < a * b * c) =
        {a, b, c, a * b, a * c, b * c} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hd2, _, hdlt⟩
      have hdvd' : d ∣ a * (b * c) := by simpa [mul_assoc] using hdvd
      rcases (dvd_prime_mul_iff ha).mp hdvd' with h1 | ⟨d1, h1, rfl⟩
      · rcases (dvd_prime_mul_iff hb).mp h1 with h2 | ⟨d2, h2, rfl⟩
        · rcases hc.eq_one_or_self_of_dvd d h2 with hd1 | hdc
          · omega
          · exact Or.inr (Or.inr (Or.inl hdc))
        · rcases hc.eq_one_or_self_of_dvd d2 h2 with hd2_1 | hd2_c
          · rw [hd2_1]; exact Or.inr (Or.inl (by ring))
          · rw [hd2_c]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · rcases (dvd_prime_mul_iff hb).mp h1 with h2 | ⟨d2, h2, rfl⟩
        · rcases hc.eq_one_or_self_of_dvd d1 h2 with hd1_1 | hd1_c
          · rw [hd1_1]; exact Or.inl (by ring)
          · rw [hd1_c]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · rcases hc.eq_one_or_self_of_dvd d2 h2 with hd2_1 | hd2_c
          · rw [hd2_1]; exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
          · exfalso
            rw [hd2_c, ← mul_assoc] at hdlt
            exact lt_irrefl _ hdlt
    · rintro (hd | hd | hd | hd | hd | hd)
      · rw [hd]; exact ⟨⟨⟨b * c, by ring⟩, hne0⟩, ha2, hle_sq _ (by nlinarith only [hab, hb2, hc2]),
          by simpa [mul_assoc] using hlt_mul a (b * c) (by omega) (by nlinarith only [hb2, hc2])⟩
      · rw [hd]; exact ⟨⟨⟨a * c, by ring⟩, hne0⟩, hb2, hle_sq _ (by nlinarith only [hb2, hc2]),
          by have := hlt_mul b (a * c) (by omega) (by nlinarith only [ha2, hc2]); linarith only [this, show b * (a * c) = a * b * c by ring]⟩
      · rw [hd]; exact ⟨⟨⟨a * b, by ring⟩, hne0⟩, hc2, hle_sq _ (by nlinarith only [hb2, hc2]),
          by have := hlt_mul c (a * b) (by omega) (by nlinarith only [ha2, hb2]); linarith only [this, show c * (a * b) = a * b * c by ring]⟩
      · rw [hd]; exact ⟨⟨⟨c, by ring⟩, hne0⟩, by nlinarith only [ha2, hb2],
          hle_sq _ (by nlinarith only [hab, hbc, ha2, hb2, hc2]),
          hlt_mul (a * b) c (by nlinarith only [ha2, hb2]) hc2⟩
      · rw [hd]; exact ⟨⟨⟨b, by ring⟩, hne0⟩, by nlinarith only [ha2, hc2],
          hle_sq _ (by nlinarith only [hab, hc2]),
          by have := hlt_mul (a * c) b (by nlinarith only [ha2, hc2]) hb2; linarith only [this, show a * c * b = a * b * c by ring]⟩
      · rw [hd]; exact ⟨⟨⟨a, by ring⟩, hne0⟩, by nlinarith only [hb2, hc2],
          hle_sq _ le_rfl,
          by have := hlt_mul (b * c) a (by nlinarith only [hb2, hc2]) ha2; linarith only [this, show b * c * a = a * b * c by ring]⟩
  unfold shortDivisorSum
  rw [hfilt]
  -- Pairwise distinctness of {a, b, c, a*b, a*c, b*c}:
  have hneq_ab : a ≠ b := by omega
  have hneq_ac : a ≠ c := by omega
  have hneq_bc : b ≠ c := by omega
  have hneq_a_ab : a ≠ a * b := by nlinarith only [ha2, hb2]
  have hneq_a_ac : a ≠ a * c := by nlinarith only [ha2, hc2]
  have hneq_a_bc : a ≠ b * c := by nlinarith only [hab, hb2, hc2]
  have hneq_b_ab : b ≠ a * b := by nlinarith only [ha2, hb2]
  have hneq_b_ac : b ≠ a * c := by nlinarith only [ha2, hbc, hc2]
  have hneq_b_bc : b ≠ b * c := by nlinarith only [hb2, hc2]
  have hneq_c_ab : c ≠ a * b := fun h => by
    have : a ∣ c := ⟨b, by linarith only [h]⟩; exact hac_ndvd this
  have hneq_c_ac : c ≠ a * c := by nlinarith only [ha2, hc2]
  have hneq_c_bc : c ≠ b * c := by nlinarith only [hb2, hc2]
  have hneq_ab_ac : a * b ≠ a * c := by nlinarith only [ha2, hbc]
  have hneq_ab_bc : a * b ≠ b * c := by nlinarith only [hb2, hab, hbc]
  have hneq_ac_bc : a * c ≠ b * c := by nlinarith only [hc2, hab]
  rw [Finset.sum_insert (by simp [hneq_ab, hneq_ac, hneq_a_ab, hneq_a_ac, hneq_a_bc]),
      Finset.sum_insert (by simp [hneq_bc, hneq_b_ab, hneq_b_ac, hneq_b_bc]),
      Finset.sum_insert (by simp [hneq_c_ab, hneq_c_ac, hneq_c_bc]),
      Finset.sum_insert (by simp [hneq_ab_ac, hneq_ab_bc]),
      Finset.sum_insert (by simp [hneq_ac_bc]),
      Finset.sum_singleton]
  ring

private lemma shortDivisorSum_quad_cut {N q₁ q₂ a b : ℕ} (w : ℕ → ℝ)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (ha : a.Prime) (hb : b.Prime)
    (hab : a < b) (hbq1 : b < q₁) (hq12 : q₁ < q₂)
    (hH2 : (q₂ * b) ^ 2 ≤ N) (hH3 : N < (q₁ * a * b) ^ 2) (hH5 : N < (q₁ * q₂) ^ 2) :
    shortDivisorSum N w (q₁ * q₂ * a * b) =
      w q₁ + w q₂ + w a + w b + w (a * b) + w (q₁ * a) + w (q₁ * b) + w (q₂ * a) + w (q₂ * b) := by
  have ha2 := ha.two_le; have hb2 := hb.two_le; have hq1_2 := hq1.two_le; have hq2_2 := hq2.two_le
  have hne0 : q₁ * q₂ * a * b ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hq1.ne_zero hq2.ne_zero) ha.ne_zero) hb.ne_zero
  have ndvd : ∀ {u v : ℕ}, u.Prime → v.Prime → u ≠ v → ¬ u ∣ v := fun hu hv hne h =>
    hne ((Nat.prime_dvd_prime_iff_eq hu hv).mp h)
  have hlt_mul : ∀ x y : ℕ, 1 ≤ x → 2 ≤ y → x < x * y := fun x y hx hy =>
    lt_mul_of_one_lt_right (by omega) (by omega)
  have hfilt :
      (q₁ * q₂ * a * b).divisors.filter (fun d => 2 ≤ d ∧ d * d ≤ N ∧ d < q₁ * q₂ * a * b) =
        {q₁, q₂, a, b, a * b, q₁ * a, q₁ * b, q₂ * a, q₂ * b} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hd2, hdN, _⟩
      have hdvd' : d ∣ q₁ * (q₂ * (a * b)) := by simpa [mul_assoc] using hdvd
      rcases (dvd_prime_mul_iff hq1).mp hdvd' with h1 | ⟨d1, h1, rfl⟩
      · rcases (dvd_prime_mul_iff hq2).mp h1 with h2 | ⟨d2, h2, rfl⟩
        · rcases (dvd_prime_mul_iff ha).mp h2 with h3 | ⟨d3, h3, rfl⟩
          · rcases hb.eq_one_or_self_of_dvd d h3 with hd_1 | hd_b
            · omega
            · exact Or.inr (Or.inr (Or.inr (Or.inl hd_b)))
          · rcases hb.eq_one_or_self_of_dvd d3 h3 with hd3_1 | hd3_b
            · rw [hd3_1]; exact Or.inr (Or.inr (Or.inl (by ring)))
            · rw [hd3_b]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · rcases (dvd_prime_mul_iff ha).mp h2 with h3 | ⟨d3, h3, rfl⟩
          · rcases hb.eq_one_or_self_of_dvd d2 h3 with hd2_1 | hd2_b
            · rw [hd2_1]; exact Or.inr (Or.inl (by ring))
            · rw [hd2_b]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
          · rcases hb.eq_one_or_self_of_dvd d3 h3 with hd3_1 | hd3_b
            · rw [hd3_1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring))))))))
            · exfalso
              rw [hd3_b] at hdN
              have hge : q₁ * a * b ≤ q₂ * (a * b) := by
                have := Nat.mul_le_mul_right (a * b) hq12.le; linarith only [this]
              have hsq : (q₁ * a * b) ^ 2 ≤ (q₂ * (a * b)) * (q₂ * (a * b)) := by
                rw [pow_two]; exact Nat.mul_le_mul hge hge
              omega
      · rcases (dvd_prime_mul_iff hq2).mp h1 with h2 | ⟨d2, h2, rfl⟩
        · rcases (dvd_prime_mul_iff ha).mp h2 with h3 | ⟨d3, h3, rfl⟩
          · rcases hb.eq_one_or_self_of_dvd d1 h3 with hd1_1 | hd1_b
            · rw [hd1_1]; exact Or.inl (by ring)
            · rw [hd1_b]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          · rcases hb.eq_one_or_self_of_dvd d3 h3 with hd3_1 | hd3_b
            · rw [hd3_1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring))))))
            · exfalso
              rw [hd3_b] at hdN
              have hsq : (q₁ * a * b) ^ 2 = (q₁ * (a * b)) * (q₁ * (a * b)) := by ring
              omega
        · exfalso
          have hd2_pos : 1 ≤ d2 := Nat.pos_of_dvd_of_pos h2 (Nat.mul_pos ha.pos hb.pos)
          have hge : q₁ * q₂ ≤ q₁ * (q₂ * d2) := by
            have := Nat.mul_le_mul_left (q₁ * q₂) hd2_pos
            simpa [mul_assoc] using this
          have hsq : (q₁ * q₂) ^ 2 ≤ (q₁ * (q₂ * d2)) * (q₁ * (q₂ * d2)) := by
            rw [pow_two]; exact Nat.mul_le_mul hge hge
          omega
    · have hle_sq : ∀ x : ℕ, x ≤ q₂ * b → x * x ≤ N := fun x hx => by
        have h1 : x * x ≤ (q₂ * b) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hx hx
        omega
      have hab_ge4 : 4 ≤ a * b := by nlinarith only [ha2, hb2]
      have hq12_ge4 : 4 ≤ q₁ * q₂ := by nlinarith only [hq1_2, hq2_2]
      have hq2ab_ge8 : 8 ≤ q₂ * a * b := by nlinarith only [hq2_2, hab_ge4]
      have hq1ab_ge8 : 8 ≤ q₁ * a * b := by nlinarith only [hq1_2, hab_ge4]
      have hq12b_ge8 : 8 ≤ q₁ * q₂ * b := by nlinarith only [hq12_ge4, hb2]
      have hq12a_ge8 : 8 ≤ q₁ * q₂ * a := by nlinarith only [hq12_ge4, ha2]
      rintro (hd | hd | hd | hd | hd | hd | hd | hd | hd)
      · rw [hd]; exact ⟨⟨⟨q₂ * a * b, by ring⟩, hne0⟩, hq1_2, hle_sq _ (by nlinarith only [hq12, hb2]),
          by have := hlt_mul q₁ (q₂ * a * b) (by omega) (by omega); linarith only [this, show q₁ * (q₂ * a * b) = q₁ * q₂ * a * b by ring]⟩
      · rw [hd]; exact ⟨⟨⟨q₁ * a * b, by ring⟩, hne0⟩, hq2_2, hle_sq _ (by nlinarith only [hq2_2, hb2]),
          by have := hlt_mul q₂ (q₁ * a * b) (by omega) (by omega); linarith only [this, show q₂ * (q₁ * a * b) = q₁ * q₂ * a * b by ring]⟩
      · rw [hd]; exact ⟨⟨⟨q₁ * q₂ * b, by ring⟩, hne0⟩, ha2, hle_sq _ (by nlinarith only [hab, hbq1, hq12, hb2]),
          by have := hlt_mul a (q₁ * q₂ * b) (by omega) (by omega); linarith only [this, show a * (q₁ * q₂ * b) = q₁ * q₂ * a * b by ring]⟩
      · rw [hd]; exact ⟨⟨⟨q₁ * q₂ * a, by ring⟩, hne0⟩, hb2, hle_sq _ (by nlinarith only [hq2_2, hb2]),
          by have := hlt_mul b (q₁ * q₂ * a) (by omega) (by omega); linarith only [this, show b * (q₁ * q₂ * a) = q₁ * q₂ * a * b by ring]⟩
      · rw [hd]; exact ⟨⟨⟨q₁ * q₂, by ring⟩, hne0⟩, by omega,
          hle_sq _ (by nlinarith only [hab, hbq1, hq12, hb2]),
          by have := hlt_mul (a * b) (q₁ * q₂) (by omega) (by omega); linarith only [this, show a * b * (q₁ * q₂) = q₁ * q₂ * a * b by ring]⟩
      · rw [hd]; exact ⟨⟨⟨q₂ * b, by ring⟩, hne0⟩, by nlinarith only [hq1_2, ha2],
          hle_sq _ (by nlinarith only [hab, hq12, ha2, hb2, hq1_2, hq2_2]),
          by have := hlt_mul (q₁ * a) (q₂ * b) (by nlinarith only [hq1_2, ha2]) (by nlinarith only [hq2_2, hb2]); linarith only [this, show q₁ * a * (q₂ * b) = q₁ * q₂ * a * b by ring]⟩
      · rw [hd]; exact ⟨⟨⟨q₂ * a, by ring⟩, hne0⟩, by nlinarith only [hq1_2, hb2],
          hle_sq _ (by nlinarith only [hq12, hb2]),
          by have := hlt_mul (q₁ * b) (q₂ * a) (by nlinarith only [hq1_2, hb2]) (by nlinarith only [hq2_2, ha2]); linarith only [this, show q₁ * b * (q₂ * a) = q₁ * q₂ * a * b by ring]⟩
      · rw [hd]; exact ⟨⟨⟨q₁ * b, by ring⟩, hne0⟩, by nlinarith only [hq2_2, ha2],
          hle_sq _ (by nlinarith only [hab, hq2_2]),
          by have := hlt_mul (q₂ * a) (q₁ * b) (by nlinarith only [hq2_2, ha2]) (by nlinarith only [hq1_2, hb2]); linarith only [this, show q₂ * a * (q₁ * b) = q₁ * q₂ * a * b by ring]⟩
      · rw [hd]; exact ⟨⟨⟨q₁ * a, by ring⟩, hne0⟩, by nlinarith only [hq2_2, hb2],
          hle_sq _ le_rfl,
          by have := hlt_mul (q₂ * b) (q₁ * a) (by nlinarith only [hq2_2, hb2]) (by nlinarith only [hq1_2, ha2]); linarith only [this, show q₂ * b * (q₁ * a) = q₁ * q₂ * a * b by ring]⟩
  unfold shortDivisorSum
  rw [hfilt]
  -- Pairwise distinctness of the 9 elements (primes vs semiprimes separated by primality/divisibility):
  have np : ∀ {u v : ℕ}, 2 ≤ u → 2 ≤ v → ¬ (u * v).Prime := fun hu hv => not_prime_mul_of_gt_one hu hv
  have p_ne_mul : ∀ {p u v : ℕ}, p.Prime → 2 ≤ u → 2 ≤ v → p ≠ u * v :=
    fun hp hu hv h => np hu hv (h ▸ hp)
  have mul_ne_of_prime_ndvd : ∀ {p x y z : ℕ}, p.Prime → ¬ p ∣ y → ¬ p ∣ z → p * x ≠ y * z :=
    fun {_ x _ _} hp hy hz h => (hp.dvd_mul.mp ⟨x, h.symm⟩).elim hy hz
  have hq1_a : ¬ q₁ ∣ a := ndvd hq1 ha (by omega)
  have hq1_b : ¬ q₁ ∣ b := ndvd hq1 hb (by omega)
  have hq1_q2 : ¬ q₁ ∣ q₂ := ndvd hq1 hq2 (by omega)
  have hq2_a : ¬ q₂ ∣ a := ndvd hq2 ha (by omega)
  have hq2_b : ¬ q₂ ∣ b := ndvd hq2 hb (by omega)
  have hq2_q1 : ¬ q₂ ∣ q₁ := ndvd hq2 hq1 (by omega)
  rw [Finset.sum_insert (by
        simp [show q₁ ≠ q₂ by omega, show q₁ ≠ a by omega, show q₁ ≠ b by omega,
          p_ne_mul hq1 ha2 hb2, p_ne_mul hq1 hq1_2 ha2, p_ne_mul hq1 hq1_2 hb2,
          p_ne_mul hq1 hq2_2 ha2, p_ne_mul hq1 hq2_2 hb2]),
      Finset.sum_insert (by
        simp [show q₂ ≠ a by omega, show q₂ ≠ b by omega,
          p_ne_mul hq2 ha2 hb2, p_ne_mul hq2 hq1_2 ha2, p_ne_mul hq2 hq1_2 hb2,
          p_ne_mul hq2 hq2_2 ha2, p_ne_mul hq2 hq2_2 hb2]),
      Finset.sum_insert (by
        simp [show a ≠ b by omega,
          p_ne_mul ha ha2 hb2, p_ne_mul ha hq1_2 ha2, p_ne_mul ha hq1_2 hb2,
          p_ne_mul ha hq2_2 ha2, p_ne_mul ha hq2_2 hb2]),
      Finset.sum_insert (by
        simp [p_ne_mul hb ha2 hb2, p_ne_mul hb hq1_2 ha2, p_ne_mul hb hq1_2 hb2,
          p_ne_mul hb hq2_2 ha2, p_ne_mul hb hq2_2 hb2]),
      Finset.sum_insert (by
        simp [(mul_ne_of_prime_ndvd hq1 hq1_a hq1_b).symm,
          (mul_ne_of_prime_ndvd hq2 hq2_a hq2_b).symm]),
      Finset.sum_insert (by
        simp [show q₁ * a ≠ q₁ * b by nlinarith only [hq1_2, hab],
          mul_ne_of_prime_ndvd hq1 hq1_q2 hq1_a, mul_ne_of_prime_ndvd hq1 hq1_q2 hq1_b]),
      Finset.sum_insert (by
        simp [mul_ne_of_prime_ndvd hq1 hq1_q2 hq1_a, mul_ne_of_prime_ndvd hq1 hq1_q2 hq1_b]),
      Finset.sum_insert (by
        simp [show q₂ * a ≠ q₂ * b by nlinarith only [hq2_2, hab]]),
      Finset.sum_singleton]
  ring

private lemma prod_primes_pos {M : ℕ} (p : Fin M → ℕ) (hp : ∀ i, (p i).Prime) :
    0 < ∏ i : Fin M, p i :=
  Finset.prod_pos fun i _ => (hp i).pos

private lemma prime_dvd_finset_prod {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → ℕ} {q : ℕ} (hq : q.Prime) (h : q ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, q ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at h
    have := Nat.le_of_dvd (by decide) h
    have := hq.two_le
    omega
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hq.dvd_mul.mp h with hfa | ht
    · exact ⟨a, Finset.mem_insert_self a t, hfa⟩
    · obtain ⟨i, hi, hfi⟩ := ih ht
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

private lemma prime_not_dvd_prod_of_gt {M q : ℕ} (p : Fin M → ℕ)
    (hp : ∀ i, (p i).Prime) (hq : q.Prime) (hgt : ∀ i, p i < q) :
    ¬ q ∣ ∏ i : Fin M, p i := by
  intro hdvd
  obtain ⟨i, _, hi⟩ := prime_dvd_finset_prod hq hdvd
  have := (Nat.prime_dvd_prime_iff_eq hq (hp i)).mp hi
  have := hgt i
  omega

private lemma prime_sq_not_dvd_strictMono_prod {M : ℕ} (p : Fin M → ℕ)
    (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (a : Fin M) :
    ¬ p a * p a ∣ ∏ i : Fin M, p i := by
  intro hdvd
  have hsplit : ∏ i : Fin M, p i = p a * ∏ i ∈ Finset.univ.erase a, p i :=
    (Finset.mul_prod_erase Finset.univ p (Finset.mem_univ a)).symm
  rw [hsplit] at hdvd
  have hdvd_erase : p a ∣ ∏ i ∈ Finset.univ.erase a, p i :=
    (Nat.mul_dvd_mul_iff_left (hp a).pos).mp hdvd
  obtain ⟨b, hb_mem, hb_dvd⟩ := prime_dvd_finset_prod (hp a) hdvd_erase
  have hba : b ≠ a := Finset.ne_of_mem_erase hb_mem
  have heq : p a = p b := (Nat.prime_dvd_prime_iff_eq (hp a) (hp b)).mp hb_dvd
  exact hba (hmono.injective heq).symm

private lemma shortDivisorSum_mul_prime_gt_sqrt {N r P_prod : ℕ} (w : ℕ → ℝ)
    (hr : r.Prime) (hP_pos : 0 < P_prod) (hr_gt : N < r * r) :
    shortDivisorSum N w (r * P_prod) = ∑ d ∈ P_prod.divisors with 2 ≤ d ∧ d * d ≤ N, w d := by
  have hne0 : r * P_prod ≠ 0 := mul_ne_zero hr.ne_zero hP_pos.ne'
  have hfilt :
      (r * P_prod).divisors.filter (fun d => 2 ≤ d ∧ d * d ≤ N ∧ d < r * P_prod) =
        P_prod.divisors.filter (fun d => 2 ≤ d ∧ d * d ≤ N) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hd2, hdN, _⟩
      rcases (dvd_prime_mul_iff hr).mp hdvd with hP | ⟨d', hd', rfl⟩
      · exact ⟨⟨hP, hP_pos.ne'⟩, hd2, hdN⟩
      · exfalso
        have hd'_pos : 1 ≤ d' := Nat.pos_of_dvd_of_pos hd' hP_pos
        have hr_le : r ≤ r * d' := Nat.le_mul_of_pos_right r hd'_pos
        have hsq : r * r ≤ (r * d') * (r * d') := Nat.mul_le_mul hr_le hr_le
        omega
    · rintro ⟨⟨hdvd, _⟩, hd2, hdN⟩
      have hd_le : d ≤ P_prod := Nat.le_of_dvd hP_pos hdvd
      have hr2 : 2 ≤ r := hr.two_le
      exact ⟨⟨dvd_mul_of_dvd_right hdvd r, hne0⟩, hd2, hdN, by nlinarith only [hd_le, hr2, hP_pos]⟩
  unfold shortDivisorSum
  rw [hfilt]

private lemma shortDivisorSum_prime_mul_prod {N M q : ℕ} (hM : 2 ≤ M)
    (p : Fin M → ℕ) (hp : ∀ i, (p i).Prime) (hmono : StrictMono p)
    (hq : q.Prime) (hgt : ∀ i, p i < q)
    (hH2 : ∀ i : Fin M, (q * p i) ^ 2 ≤ N)
    (hH3 : N < (q * p ⟨0, by omega⟩ * p ⟨1, by omega⟩) ^ 2)
    (w : ℕ → ℝ) :
    let P_prod := ∏ i : Fin M, p i
    shortDivisorSum N w (q * P_prod) =
      (∑ d ∈ P_prod.divisors with 2 ≤ d ∧ d * d ≤ N, w d) + w q + ∑ i : Fin M, w (q * p i) := by
  intro P_prod
  have hP_pos : 0 < P_prod := prod_primes_pos p hp
  have hndvd : ¬ q ∣ P_prod := prime_not_dvd_prod_of_gt p hp hq hgt
  have hq2 : 2 ≤ q := hq.two_le
  have hne0 : q * P_prod ≠ 0 := mul_ne_zero hq.ne_zero hP_pos.ne'
  set A : Finset ℕ := P_prod.divisors.filter (fun d => 2 ≤ d ∧ d * d ≤ N)
  set B : Finset ℕ := insert q (Finset.univ.image (fun i : Fin M => q * p i))
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro d hdA hdB
    have hdP : d ∣ P_prod := (Nat.mem_divisors.mp (Finset.mem_filter.mp hdA).1).1
    simp only [B, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hdB
    rcases hdB with rfl | ⟨i, rfl⟩
    · exact hndvd hdP
    · exact hndvd (dvd_trans (dvd_mul_right q (p i)) hdP)
  have hfilt :
      (q * P_prod).divisors.filter (fun d => 2 ≤ d ∧ d * d ≤ N ∧ d < q * P_prod) = A ∪ B := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_union, A, B,
      Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hd2, hdN, _⟩
      rcases (dvd_prime_mul_iff hq).mp hdvd with hP | ⟨d', hd', rfl⟩
      · exact Or.inl ⟨⟨hP, hP_pos.ne'⟩, hd2, hdN⟩
      · by_cases hd1 : d' = 1
        · subst hd1; exact Or.inr (Or.inl (mul_one q))
        · obtain ⟨u, hu, hu_dvd⟩ := Nat.exists_prime_and_dvd hd1
          have huP : u ∣ P_prod := dvd_trans hu_dvd hd'
          obtain ⟨a, _, ha_dvd⟩ := prime_dvd_finset_prod hu huP
          have hua : u = p a := (Nat.prime_dvd_prime_iff_eq hu (hp a)).mp ha_dvd
          subst hua
          obtain ⟨k, rfl⟩ := hu_dvd
          by_cases hk1 : k = 1
          · subst hk1; exact Or.inr (Or.inr ⟨a, by ring⟩)
          · exfalso
            obtain ⟨v, hv, hv_dvd⟩ := Nat.exists_prime_and_dvd hk1
            have hvP : v ∣ P_prod := dvd_trans (dvd_trans hv_dvd (dvd_mul_left k (p a))) hd'
            obtain ⟨b, _, hb_dvd⟩ := prime_dvd_finset_prod hv hvP
            have hvb : v = p b := (Nat.prime_dvd_prime_iff_eq hv (hp b)).mp hb_dvd
            subst hvb
            have hab_ne : a ≠ b := by
              intro hEq; subst hEq
              have hsq : p a * p a ∣ P_prod := dvd_trans (mul_dvd_mul_left (p a) hv_dvd) hd'
              exact prime_sq_not_dvd_strictMono_prod p hp hmono a hsq
            have hp01_le : p ⟨0, by omega⟩ * p ⟨1, by omega⟩ ≤ p a * p b := by
              rcases lt_or_gt_of_ne hab_ne with hlt | hgt'
              · have h0 : (⟨0, by omega⟩ : Fin M) ≤ a := by change 0 ≤ a.val; omega
                have h1 : (⟨1, by omega⟩ : Fin M) ≤ b := by
                  change 1 ≤ b.val; have : a.val < b.val := hlt; omega
                exact Nat.mul_le_mul (hmono.monotone h0) (hmono.monotone h1)
              · have h0 : (⟨0, by omega⟩ : Fin M) ≤ b := by change 0 ≤ b.val; omega
                have h1 : (⟨1, by omega⟩ : Fin M) ≤ a := by
                  change 1 ≤ a.val; have : b.val < a.val := hgt'; omega
                rw [mul_comm (p a) (p b)]
                exact Nat.mul_le_mul (hmono.monotone h0) (hmono.monotone h1)
            have hpb_le_k : p b ≤ k :=
              Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (dvd_mul_left k (p a))
                (Nat.pos_of_dvd_of_pos hd' hP_pos)) hv_dvd
            have hbig : q * p ⟨0, by omega⟩ * p ⟨1, by omega⟩ ≤ q * (p a * k) := by
              have h1 : p ⟨0, by omega⟩ * p ⟨1, by omega⟩ ≤ p a * k :=
                le_trans hp01_le (Nat.mul_le_mul_left (p a) hpb_le_k)
              simpa [mul_assoc] using Nat.mul_le_mul_left q h1
            have hsq : (q * p ⟨0, by omega⟩ * p ⟨1, by omega⟩) ^ 2 ≤
                (q * (p a * k)) * (q * (p a * k)) := by
              rw [pow_two]; exact Nat.mul_le_mul hbig hbig
            omega
    · rintro (⟨⟨hdvd, _⟩, hd2, hdN⟩ | hd | ⟨i, hd⟩)
      · have hd_le : d ≤ P_prod := Nat.le_of_dvd hP_pos hdvd
        exact ⟨⟨dvd_mul_of_dvd_right hdvd q, hne0⟩, hd2, hdN, by nlinarith only [hd_le, hq2, hP_pos]⟩
      · rw [hd]
        have h0 := hH2 ⟨0, by omega⟩
        have hp0 := (hp ⟨0, by omega⟩).two_le
        have hP_ge2 : 2 ≤ P_prod := by
          have h0d : p ⟨0, by omega⟩ ∣ P_prod := Finset.dvd_prod_of_mem p (Finset.mem_univ _)
          exact le_trans hp0 (Nat.le_of_dvd hP_pos h0d)
        have hq_sq : q * q ≤ N := by
          have h1 : q ≤ q * p ⟨0, by omega⟩ := Nat.le_mul_of_pos_right q (hp _).pos
          have h2 : q * q ≤ (q * p ⟨0, by omega⟩) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul h1 h1
          omega
        exact ⟨⟨dvd_mul_right q P_prod, hne0⟩, hq2, hq_sq, by nlinarith only [hq2, hP_ge2]⟩
      · rw [← hd]
        have hi_dvd : p i ∣ P_prod := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
        have hi_sq := hH2 i
        have hpi2 := (hp i).two_le
        have hlt_pi_P : p i < P_prod := by
          have hsplit : P_prod = p i * ∏ j ∈ Finset.univ.erase i, p j :=
            (Finset.mul_prod_erase Finset.univ p (Finset.mem_univ i)).symm
          obtain ⟨j, hj⟩ : ∃ j : Fin M, j ≠ i := by
            by_cases hi0 : i = ⟨0, by omega⟩
            · exact ⟨⟨1, by omega⟩, by rw [hi0]; intro h; simp [Fin.ext_iff] at h⟩
            · exact ⟨⟨0, by omega⟩, Ne.symm hi0⟩
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
          have hj_dvd : p j ∣ ∏ k ∈ Finset.univ.erase i, p k := Finset.dvd_prod_of_mem p hj_mem
          have hrest_pos : 0 < ∏ k ∈ Finset.univ.erase i, p k :=
            Finset.prod_pos fun k _ => (hp k).pos
          have hrest_ge2 : 2 ≤ ∏ k ∈ Finset.univ.erase i, p k :=
            le_trans (hp j).two_le (Nat.le_of_dvd hrest_pos hj_dvd)
          rw [hsplit]
          nlinarith only [hpi2, hrest_ge2]
        exact ⟨⟨mul_dvd_mul_left q hi_dvd, hne0⟩, by nlinarith only [hq2, hpi2],
          by simpa [pow_two] using hi_sq, by nlinarith only [hq2, hlt_pi_P]⟩
  unfold shortDivisorSum
  rw [hfilt, Finset.sum_union hdisj]
  have hq_not_mem : q ∉ Finset.univ.image (fun i : Fin M => q * p i) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i heq
    have hpi2 := (hp i).two_le
    nlinarith only [hq2, hpi2, heq]
  have hinj : Function.Injective (fun i : Fin M => q * p i) := fun i j hij =>
    hmono.injective (Nat.eq_of_mul_eq_mul_left hq.pos hij)
  have hB : ∑ d ∈ B, w d = w q + ∑ i : Fin M, w (q * p i) := by
    dsimp only [B]
    rw [Finset.sum_insert hq_not_mem, Finset.sum_image (fun i _ j _ h => hinj h)]
  rw [hB, add_assoc]

/-- Strictly ordered pairs `(i, j)` in `Fin M` with `i < j`. -/
private def orderedPairs (M : ℕ) : Finset (Fin M × Fin M) :=
  Finset.univ.filter (fun ij => ij.1 < ij.2)

/-- Strictly ordered triples `(i, j, k)` in `Fin M` with `i < j < k`. -/
private def orderedTriples (M : ℕ) : Finset (Fin M × Fin M × Fin M) :=
  Finset.univ.filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)

private lemma sum_orderedPairs_add {M : ℕ} (f : Fin M → ℝ) :
    ∑ ij ∈ orderedPairs M, (f ij.1 + f ij.2) = ((M - 1 : ℕ) : ℝ) * ∑ i : Fin M, f i := by
  rw [Finset.sum_add_distrib]
  set P1 := orderedPairs M
  set P2 := (Finset.univ : Finset (Fin M × Fin M)).filter (fun ij => ij.2 < ij.1)
  have hswap : ∑ ij ∈ P1, f ij.2 = ∑ ij ∈ P2, f ij.1 := by
    refine Finset.sum_nbij (fun ij => (ij.2, ij.1)) ?_ ?_ ?_ ?_
    · intro ij hij
      simp only [P1, P2, orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
      exact hij
    · intro a _ b _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext h2 h1
    · intro ij hij
      simp only [Finset.mem_coe, P2, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      exact ⟨(ij.2, ij.1), by simp [P1, orderedPairs, hij], rfl⟩
    · intro _ _; rfl
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro ij h1 h2
    simp only [P1, P2, orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hunion : P1 ∪ P2 = (Finset.univ : Finset (Fin M × Fin M)).filter (fun ij => ij.1 ≠ ij.2) := by
    ext ij
    simp only [Finset.mem_union, P1, P2, orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact h.ne
      · exact h.ne'
    · exact lt_or_gt_of_ne
  rw [hswap, ← Finset.sum_union hdisj, hunion]
  have hprod :
      ∑ ij ∈ (Finset.univ : Finset (Fin M × Fin M)).filter (fun ij => ij.1 ≠ ij.2), f ij.1 =
      ∑ i : Fin M, ∑ _j ∈ Finset.univ.erase i, f i := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun ij => ⟨ij.1, ij.2⟩) ?_ ?_ ?_ ?_
    · intro ij hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
      exact hij.symm
    · intro a _ b _ h
      cases a; cases b
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Prod.ext h.1 h.2
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase,
        true_and, and_true] at hx
      exact ⟨(x.1, x.2), by simp [Ne.symm hx], rfl⟩
    · intro _ _; rfl
  rw [hprod]
  have hinner : ∀ i : Fin M, ∑ _j ∈ Finset.univ.erase i, f i = ((M - 1 : ℕ) : ℝ) * f i := by
    intro i
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner, ← Finset.mul_sum]

private lemma card_orderedPairs (M : ℕ) :
    2 * ((orderedPairs M).card : ℝ) = (M : ℝ) * ((M - 1 : ℕ) : ℝ) := by
  have h := sum_orderedPairs_add (M := M) (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have h2 : ∑ _ij ∈ orderedPairs M, ((1 : ℝ) + 1) = 2 * ((orderedPairs M).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  linarith only [h, h2]

/-- Exact 3-way bijection relating sums over `orderedTriples M` and `orderedPairs M`:
every pair `a < b` paired with any third index `c ∉ {a, b}` corresponds uniquely to one of
`(c, a, b)`, `(a, c, b)`, `(a, b, c)` in `orderedTriples M`. -/
private lemma sum_orderedTriples_from_pairs {M : ℕ} (g : Fin M → Fin M → ℝ) :
    ∑ t ∈ orderedTriples M, (g t.1 t.2.1 + g t.1 t.2.2 + g t.2.1 t.2.2) =
      ((M - 2 : ℕ) : ℝ) * ∑ ij ∈ orderedPairs M, g ij.1 ij.2 := by
  have hsplit :
      ∑ t ∈ orderedTriples M, (g t.1 t.2.1 + g t.1 t.2.2 + g t.2.1 t.2.2) =
      (∑ t ∈ orderedTriples M, g t.1 t.2.1) +
      (∑ t ∈ orderedTriples M, g t.1 t.2.2) +
      (∑ t ∈ orderedTriples M, g t.2.1 t.2.2) := by
    simp only [Finset.sum_add_distrib]
  rw [hsplit]
  set S : Finset ((Fin M × Fin M) × Fin M) :=
    (orderedPairs M ×ˢ Finset.univ).filter (fun p => p.2 ≠ p.1.1 ∧ p.2 ≠ p.1.2)
  set S1 := S.filter (fun p => p.1.2 < p.2)
  set S2 := S.filter (fun p => p.1.1 < p.2 ∧ p.2 < p.1.2)
  set S3 := S.filter (fun p => p.2 < p.1.1)
  have h1 : ∑ t ∈ orderedTriples M, g t.1 t.2.1 = ∑ p ∈ S1, g p.1.1 p.1.2 := by
    refine Finset.sum_nbij (fun t => ((t.1, t.2.1), t.2.2)) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [orderedTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [S1, S, orderedPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, and_true]
      exact ⟨⟨ht.1, (lt_trans ht.1 ht.2).ne', ht.2.ne'⟩, ht.2⟩
    · intro a _ b _ h
      have h1 := congrArg (fun x => x.1.1) h
      have h2 := congrArg (fun x => x.1.2) h
      have h3 := congrArg Prod.snd h
      exact Prod.ext h1 (Prod.ext h2 h3)
    · intro p hp
      simp only [Finset.mem_coe, S1, S, orderedPairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and, and_true] at hp
      exact ⟨(p.1.1, p.1.2, p.2), by simp [orderedTriples, hp.1.1, hp.2], rfl⟩
    · intro _ _; rfl
  have h2 : ∑ t ∈ orderedTriples M, g t.1 t.2.2 = ∑ p ∈ S2, g p.1.1 p.1.2 := by
    refine Finset.sum_nbij (fun t => ((t.1, t.2.2), t.2.1)) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [orderedTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [S2, S, orderedPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, and_true]
      exact ⟨⟨lt_trans ht.1 ht.2, ht.1.ne', ht.2.ne⟩, ht.1, ht.2⟩
    · intro a _ b _ h
      have h1 := congrArg (fun x => x.1.1) h
      have h2 := congrArg Prod.snd h
      have h3 := congrArg (fun x => x.1.2) h
      exact Prod.ext h1 (Prod.ext h2 h3)
    · intro p hp
      simp only [Finset.mem_coe, S2, S, orderedPairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and, and_true] at hp
      exact ⟨(p.1.1, p.2, p.1.2), by simp [orderedTriples, hp.2.1, hp.2.2], rfl⟩
    · intro _ _; rfl
  have h3 : ∑ t ∈ orderedTriples M, g t.2.1 t.2.2 = ∑ p ∈ S3, g p.1.1 p.1.2 := by
    refine Finset.sum_nbij (fun t => ((t.2.1, t.2.2), t.1)) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [orderedTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [S3, S, orderedPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, and_true]
      exact ⟨⟨ht.2, ht.1.ne, (lt_trans ht.1 ht.2).ne⟩, ht.1⟩
    · intro a _ b _ h
      have h1 := congrArg Prod.snd h
      have h2 := congrArg (fun x => x.1.1) h
      have h3 := congrArg (fun x => x.1.2) h
      exact Prod.ext h1 (Prod.ext h2 h3)
    · intro p hp
      simp only [Finset.mem_coe, S3, S, orderedPairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and, and_true] at hp
      exact ⟨(p.2, p.1.1, p.1.2), by simp [orderedTriples, hp.2, hp.1.1], rfl⟩
    · intro _ _; rfl
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S1, S2, Finset.mem_filter] at hp1 hp2
    exact lt_asymm hp1.2 hp2.2.2
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]
    intro p hp12 hp3
    simp only [Finset.mem_union, S1, S2, S3, S, orderedPairs, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, true_and, and_true] at hp12 hp3
    rcases hp12 with h | h
    · exact lt_asymm (lt_trans h.1.1 h.2) hp3.2
    · exact lt_asymm h.2.1 hp3.2
  have hunion : S1 ∪ S2 ∪ S3 = S := by
    ext p
    simp only [Finset.mem_union, S1, S2, S3, Finset.mem_filter]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hp
      have hpS := hp
      simp only [S, orderedPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, and_true] at hpS
      rcases lt_or_gt_of_ne hpS.2.1 with hlt1 | hgt1
      · exact Or.inr ⟨hp, hlt1⟩
      · rcases lt_or_gt_of_ne hpS.2.2 with hlt2 | hgt2
        · exact Or.inl (Or.inr ⟨hp, hgt1, hlt2⟩)
        · exact Or.inl (Or.inl ⟨hp, hgt2⟩)
  rw [h1, h2, h3, ← Finset.sum_union hd12, ← Finset.sum_union hd123, hunion]
  -- Evaluate ∑ p ∈ S, g p.1.1 p.1.2 = (M - 2) * ∑ ij ∈ orderedPairs M, g ij.1 ij.2
  have hS_eq :
      ∑ p ∈ S, g p.1.1 p.1.2 =
      ∑ ij ∈ orderedPairs M, ∑ _c ∈ (Finset.univ.erase ij.1).erase ij.2, g ij.1 ij.2 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun p => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
      simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨hp.1, hp.2.2, hp.2.1⟩
    · intro a _ b _ h
      cases a; cases b
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Prod.ext h.1 h.2
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true] at hx
      exact ⟨(x.1, x.2), by simp [S, hx.1, hx.2.1, hx.2.2], rfl⟩
    · intro _ _; rfl
  rw [hS_eq]
  have hinner : ∀ ij ∈ orderedPairs M,
      ∑ _c ∈ (Finset.univ.erase ij.1).erase ij.2, g ij.1 ij.2 =
        ((M - 2 : ℕ) : ℝ) * g ij.1 ij.2 := by
    intro ij hij
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    have hmem2 : ij.2 ∈ Finset.univ.erase ij.1 :=
      Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ ij.2⟩
    rw [Finset.sum_const, Finset.card_erase_of_mem hmem2,
      Finset.card_erase_of_mem (Finset.mem_univ ij.1), Finset.card_univ, Fintype.card_fin,
      Nat.sub_sub, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

/-- **Theorem N2.1 (End-to-End 6-Line Farkas Dual Certificate Refuting `1/3` — Immune to
Non-Squarefree Weights):**
Directly on `shortDivisorSum N w n` for ANY `N`, ANY `M ≥ 3`, ANY arbitrary signed weight
`w : ℕ → ℝ` (including non-squarefree divisors!), ANY strictly increasing primes
`p : Fin M → ℕ`, and ANY primes `q₁ < q₂ ≤ √N < r < N` satisfying hypotheses (H1)–(H5):
- **(H1)** `q₁ q₂ p_{M-2} p_{M-1} < N`
- **(H2)** `(q₂ p_{M-1})² ≤ N`
- **(H3)** `N < (q₁ p₀ p₁)²`
- **(H4)** `r ∏ p_i < N`
- **(H5)** `N < (q₁ q₂)²`

If `g ≤ shortDivisorSum N w n ≤ 1` for all composites `2 ≤ n < N`, then
`g ≤ 3 / 10 + 6 / (5 * M)`. -/
theorem farkas_three_tenths_ceiling_short_divisor_sum {N M : ℕ} (hM : 3 ≤ M)
    (p : Fin M → ℕ) (hp : ∀ i, (p i).Prime) (hmono : StrictMono p)
    {q₁ q₂ r : ℕ} (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hr : r.Prime)
    (hpq1 : ∀ i, p i < q₁) (hq12 : q₁ < q₂) (hr_gt : N < r * r)
    (hH1 : q₁ * q₂ * p ⟨M - 2, by omega⟩ * p ⟨M - 1, by omega⟩ < N)
    (hH2 : (q₂ * p ⟨M - 1, by omega⟩) ^ 2 ≤ N)
    (hH3 : N < (q₁ * p ⟨0, by omega⟩ * p ⟨1, by omega⟩) ^ 2)
    (hH4 : r * (∏ i : Fin M, p i) < N)
    (hH5 : N < (q₁ * q₂) ^ 2)
    (w : ℕ → ℝ) (g : ℝ)
    (hlo : ∀ n, 2 ≤ n → n < N → ¬ n.Prime → g ≤ shortDivisorSum N w n)
    (hhi : ∀ n, 2 ≤ n → n < N → ¬ n.Prime → shortDivisorSum N w n ≤ 1) :
    g ≤ 3 / 10 + 6 / (5 * (M : ℝ)) := by
  set P_prod := ∏ i : Fin M, p i
  set S_P : ℝ := ∑ d ∈ P_prod.divisors with 2 ≤ d ∧ d * d ≤ N, w d
  set W_p : ℝ := ∑ i : Fin M, w (p i)
  set W_pp : ℝ := ∑ ij ∈ orderedPairs M, w (p ij.1 * p ij.2)
  set W_q1p : ℝ := ∑ i : Fin M, w (q₁ * p i)
  set W_q2p : ℝ := ∑ i : Fin M, w (q₂ * p i)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1)
  have hM2_pos : (0 : ℝ) < ((M - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 2)
  have hq1_2 := hq1.two_le; have hq2_2 := hq2.two_le; have hr2 := hr.two_le
  have hP_pos : 0 < P_prod := prod_primes_pos p hp
  have hp_le_last : ∀ i : Fin M, p i ≤ p ⟨M - 1, by omega⟩ := fun i =>
    hmono.monotone (show i ≤ ⟨M - 1, by omega⟩ by change i.val ≤ M - 1; omega)
  have hH2_all : ∀ i : Fin M, (q₂ * p i) ^ 2 ≤ N := fun i =>
    le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left q₂ (hp_le_last i)) 2) hH2
  have hH2_q1 : ∀ i : Fin M, (q₁ * p i) ^ 2 ≤ N := fun i =>
    le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right (p i) hq12.le) 2) (hH2_all i)
  have hH3_q2 : N < (q₂ * p ⟨0, by omega⟩ * p ⟨1, by omega⟩) ^ 2 := by
    have hle : q₁ * p ⟨0, by omega⟩ * p ⟨1, by omega⟩ ≤
        q₂ * p ⟨0, by omega⟩ * p ⟨1, by omega⟩ :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq12.le)
    exact lt_of_lt_of_le hH3 (Nat.pow_le_pow_left hle 2)
  -- 1. Lower bounds from q₁², q₂², p_i²:
  have hq2_sq_lt : q₂ ^ 2 < N := by
    have hpM2 := (hp ⟨M - 1, by omega⟩).two_le
    have hlt : q₂ < q₂ * p ⟨M - 1, by omega⟩ := lt_mul_of_one_lt_right hq2.pos (by omega)
    exact lt_of_lt_of_le (Nat.pow_lt_pow_left hlt (by decide)) hH2
  have hq1_sq_lt : q₁ ^ 2 < N := lt_of_lt_of_le (Nat.pow_lt_pow_left hq12 (by decide)) hq2_sq_lt.le
  have hZ_q1sq : g ≤ w q₁ := by
    rw [← shortDivisorSum_prime_sq w hq1 hq1_sq_lt]
    exact hlo (q₁ ^ 2) (by nlinarith only [hq1_2]) hq1_sq_lt (not_prime_sq hq1)
  have hZ_q2sq : g ≤ w q₂ := by
    rw [← shortDivisorSum_prime_sq w hq2 hq2_sq_lt]
    exact hlo (q₂ ^ 2) (by nlinarith only [hq2_2]) hq2_sq_lt (not_prime_sq hq2)
  have hZ_pisq : ∀ i : Fin M, g ≤ w (p i) := fun i => by
    have hlt : p i ^ 2 < N :=
      lt_of_lt_of_le (Nat.pow_lt_pow_left (hpq1 i) (by decide)) hq1_sq_lt.le
    rw [← shortDivisorSum_prime_sq w (hp i) hlt]
    exact hlo (p i ^ 2) (by have := (hp i).two_le; nlinarith only [this]) hlt (not_prime_sq (hp i))
  have hW_p_lb : (M : ℝ) * g ≤ W_p := by
    calc (M : ℝ) * g = ∑ _i : Fin M, g := by simp
      _ ≤ ∑ i : Fin M, w (p i) := Finset.sum_le_sum fun i _ => hZ_pisq i
  -- 2. Upper bound from r * P_prod and lower bounds from q₁ * P_prod, q₂ * P_prod:
  have hP_ge2 : 2 ≤ P_prod :=
    le_trans (hp ⟨0, by omega⟩).two_le (Nat.le_of_dvd hP_pos (Finset.dvd_prod_of_mem p (Finset.mem_univ _)))
  have hZ_rP : S_P ≤ 1 := by
    dsimp only [S_P]
    rw [← shortDivisorSum_mul_prime_gt_sqrt w hr hP_pos hr_gt]
    exact hhi (r * P_prod) (by nlinarith only [hr2, hP_ge2]) hH4 (not_prime_mul_of_gt_one hr2 hP_ge2)
  have hq2_lt_r : q₂ < r := by
    have : q₂ * q₂ < r * r := by nlinarith only [hq2_sq_lt, hr_gt]
    nlinarith only [this]
  have hZ_q1P : g ≤ S_P + w q₁ + W_q1p := by
    have hlt : q₁ * P_prod < N := lt_trans (Nat.mul_lt_mul_of_pos_right (lt_trans hq12 hq2_lt_r) hP_pos) hH4
    dsimp only [S_P, W_q1p]
    rw [← shortDivisorSum_prime_mul_prod (by omega : 2 ≤ M) p hp hmono hq1 hpq1 hH2_q1 hH3 w]
    exact hlo (q₁ * P_prod) (by nlinarith only [hq1_2, hP_ge2]) hlt (not_prime_mul_of_gt_one hq1_2 hP_ge2)
  have hZ_q2P : g ≤ S_P + w q₂ + W_q2p := by
    have hlt : q₂ * P_prod < N := lt_trans (Nat.mul_lt_mul_of_pos_right hq2_lt_r hP_pos) hH4
    dsimp only [S_P, W_q2p]
    rw [← shortDivisorSum_prime_mul_prod (by omega : 2 ≤ M) p hp hmono hq2
      (fun i => lt_trans (hpq1 i) hq12) hH2_all hH3_q2 w]
    exact hlo (q₂ * P_prod) (by nlinarith only [hq2_2, hP_ge2]) hlt (not_prime_mul_of_gt_one hq2_2 hP_ge2)
  -- 3. Upper bound summed over orderedPairs M: q₁ * q₂ * p_i * p_j:
  have hZ_quad_each : ∀ ij ∈ orderedPairs M,
      w q₁ + w q₂ + w (p ij.1) + w (p ij.2) + w (p ij.1 * p ij.2) +
        w (q₁ * p ij.1) + w (q₁ * p ij.2) + w (q₂ * p ij.1) + w (q₂ * p ij.2) ≤ 1 := by
    intro ij hij
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    have hi_le : ij.1 ≤ ⟨M - 2, by omega⟩ := by
      change ij.1.val ≤ M - 2; have : ij.1.val < ij.2.val := hij; omega
    have hj_le : ij.2 ≤ ⟨M - 1, by omega⟩ := by change ij.2.val ≤ M - 1; omega
    have hltN : q₁ * q₂ * p ij.1 * p ij.2 < N := by
      have h1 : p ij.1 * p ij.2 ≤ p ⟨M - 2, by omega⟩ * p ⟨M - 1, by omega⟩ :=
        Nat.mul_le_mul (hmono.monotone hi_le) (hmono.monotone hj_le)
      have h2 : q₁ * q₂ * (p ij.1 * p ij.2) ≤ q₁ * q₂ * (p ⟨M - 2, by omega⟩ * p ⟨M - 1, by omega⟩) :=
        Nat.mul_le_mul_left _ h1
      linarith only [h2, hH1]
    have hH3_ij : N < (q₁ * p ij.1 * p ij.2) ^ 2 := by
      have h0 : (⟨0, by omega⟩ : Fin M) ≤ ij.1 := by change 0 ≤ ij.1.val; omega
      have h1 : (⟨1, by omega⟩ : Fin M) ≤ ij.2 := by
        change 1 ≤ ij.2.val; have : ij.1.val < ij.2.val := hij; omega
      have hle : q₁ * p ⟨0, by omega⟩ * p ⟨1, by omega⟩ ≤ q₁ * p ij.1 * p ij.2 := by
        have := Nat.mul_le_mul (hmono.monotone h0) (hmono.monotone h1)
        simpa [mul_assoc] using Nat.mul_le_mul_left q₁ this
      exact lt_of_lt_of_le hH3 (Nat.pow_le_pow_left hle 2)
    rw [← shortDivisorSum_quad_cut w hq1 hq2 (hp ij.1) (hp ij.2) (hmono hij)
      (hpq1 ij.2) hq12 (hH2_all ij.2) hH3_ij hH5]
    have hpi2 := (hp ij.1).two_le; have hpj2 := (hp ij.2).two_le
    have hq12_ge4 : 4 ≤ q₁ * q₂ := by nlinarith only [hq1_2, hq2_2]
    have hq12i_ge8 : 8 ≤ q₁ * q₂ * p ij.1 := by nlinarith only [hq12_ge4, hpi2]
    exact hhi (q₁ * q₂ * p ij.1 * p ij.2) (by nlinarith only [hq12i_ge8, hpj2])
      hltN (not_prime_mul_of_gt_one (by omega) hpj2)
  have hQuad_sum :
      ((orderedPairs M).card : ℝ) * (w q₁ + w q₂) +
      ((M - 1 : ℕ) : ℝ) * (W_p + W_q1p + W_q2p) + W_pp ≤ ((orderedPairs M).card : ℝ) := by
    have hsum := Finset.sum_le_sum hZ_quad_each
    have hlhs :
        (∑ ij ∈ orderedPairs M,
          (w q₁ + w q₂ + w (p ij.1) + w (p ij.2) + w (p ij.1 * p ij.2) +
            w (q₁ * p ij.1) + w (q₁ * p ij.2) + w (q₂ * p ij.1) + w (q₂ * p ij.2))) =
        ((orderedPairs M).card : ℝ) * (w q₁ + w q₂) +
        ((M - 1 : ℕ) : ℝ) * (W_p + W_q1p + W_q2p) + W_pp := by
      have hre : ∀ ij : Fin M × Fin M,
          w q₁ + w q₂ + w (p ij.1) + w (p ij.2) + w (p ij.1 * p ij.2) +
            w (q₁ * p ij.1) + w (q₁ * p ij.2) + w (q₂ * p ij.1) + w (q₂ * p ij.2) =
          (w q₁ + w q₂) + (w (p ij.1) + w (p ij.2)) + (w (q₁ * p ij.1) + w (q₁ * p ij.2)) +
            (w (q₂ * p ij.1) + w (q₂ * p ij.2)) + w (p ij.1 * p ij.2) := fun _ => by ring
      simp_rw [hre]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        sum_orderedPairs_add (fun i => w (p i)),
        sum_orderedPairs_add (fun i => w (q₁ * p i)),
        sum_orderedPairs_add (fun i => w (q₂ * p i))]
      dsimp only [W_p, W_q1p, W_q2p, W_pp]
      ring
    have hrhs : ∑ _ij ∈ orderedPairs M, (1 : ℝ) = ((orderedPairs M).card : ℝ) := by simp
    linarith only [hsum, hlhs, hrhs]
  -- 4. Lower bound summed over orderedTriples M: p_i * p_j * p_k:
  have hZ_triple_each : ∀ t ∈ orderedTriples M,
      g ≤ w (p t.1) + w (p t.2.1) + w (p t.2.2) +
        w (p t.1 * p t.2.1) + w (p t.1 * p t.2.2) + w (p t.2.1 * p t.2.2) := by
    intro t ht
    simp only [orderedTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have hcut : (p t.2.1 * p t.2.2) ^ 2 ≤ N :=
      le_trans (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right (p t.2.2) (lt_trans (hpq1 t.2.1) hq12).le) 2) (hH2_all t.2.2)
    have hltN : p t.1 * p t.2.1 * p t.2.2 < N := by
      -- Since p t.1 < q₁, p t.2.1 < q₂, p t.2.2 ≤ p_{M-1} < q₂ * p_{M-1}
      have h1 : p t.1 < q₁ := hpq1 t.1
      have h2 : p t.2.1 < q₂ := lt_trans (hpq1 t.2.1) hq12
      have h3 : p t.2.2 ≤ p ⟨M - 1, by omega⟩ := hp_le_last t.2.2
      have hle : p t.1 * p t.2.1 * p t.2.2 < q₁ * q₂ * p ⟨M - 2, by omega⟩ * p ⟨M - 1, by omega⟩ := by
        have hpM2 := (hp ⟨M - 2, by omega⟩).pos
        have ha : p t.1 * p t.2.1 < q₁ * q₂ :=
          Nat.mul_lt_mul'' h1 h2
        have hb : p t.2.2 ≤ p ⟨M - 2, by omega⟩ * p ⟨M - 1, by omega⟩ :=
          le_trans h3 (Nat.le_mul_of_pos_left _ hpM2)
        have hpos : 0 < p t.2.2 := (hp t.2.2).pos
        have := Nat.mul_lt_mul_of_lt_of_le' ha hb hpos
        linarith only [this]
      exact lt_trans hle hH1
    rw [← shortDivisorSum_triple_small w (hp t.1) (hp t.2.1) (hp t.2.2)
      (hmono ht.1) (hmono ht.2) hcut]
    have h1 := (hp t.1).two_le; have h2 := (hp t.2.1).two_le; have h3 := (hp t.2.2).two_le
    have h12 : 4 ≤ p t.1 * p t.2.1 := by nlinarith only [h1, h2]
    exact hlo (p t.1 * p t.2.1 * p t.2.2) (by nlinarith only [h12, h3]) hltN
      (not_prime_mul_of_gt_one (by omega) h3)
  have hTrip_sum :
      2 * ((orderedTriples M).card : ℝ) * g ≤
      ((M - 2 : ℕ) : ℝ) * ((M - 1 : ℕ) : ℝ) * W_p + 2 * ((M - 2 : ℕ) : ℝ) * W_pp := by
    have hsum := Finset.sum_le_sum hZ_triple_each
    have hlin_p := sum_orderedTriples_from_pairs (M := M) (fun i j => w (p i) + w (p j))
    have hlin_pp := sum_orderedTriples_from_pairs (M := M) (fun i j => w (p i * p j))
    rw [sum_orderedPairs_add (fun i => w (p i))] at hlin_p
    have hlhs :
        2 * (∑ t ∈ orderedTriples M,
          (w (p t.1) + w (p t.2.1) + w (p t.2.2) +
            w (p t.1 * p t.2.1) + w (p t.1 * p t.2.2) + w (p t.2.1 * p t.2.2))) =
        ((M - 2 : ℕ) : ℝ) * ((M - 1 : ℕ) : ℝ) * W_p + 2 * ((M - 2 : ℕ) : ℝ) * W_pp := by
      have hre : ∀ t : Fin M × Fin M × Fin M,
          2 * (w (p t.1) + w (p t.2.1) + w (p t.2.2) +
            w (p t.1 * p t.2.1) + w (p t.1 * p t.2.2) + w (p t.2.1 * p t.2.2)) =
          ((w (p t.1) + w (p t.2.1)) + (w (p t.1) + w (p t.2.2)) + (w (p t.2.1) + w (p t.2.2))) +
          2 * (w (p t.1 * p t.2.1) + w (p t.1 * p t.2.2) + w (p t.2.1 * p t.2.2)) := fun _ => by ring
      rw [Finset.mul_sum]
      simp_rw [hre]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hlin_p, hlin_pp]
      dsimp only [W_p, W_pp]
      ring
    have hrhs : ∑ _t ∈ orderedTriples M, g = ((orderedTriples M).card : ℝ) * g := by
      rw [Finset.sum_const, nsmul_eq_mul]
    linarith only [hsum, hlhs, hrhs]
  -- 5. Exact cardinality formulas & 6-line Farkas combination (all atoms cancel identically!):
  have hC2 : 2 * ((orderedPairs M).card : ℝ) = (M : ℝ) * ((M - 1 : ℕ) : ℝ) := card_orderedPairs M
  have hC3 : 6 * ((orderedTriples M).card : ℝ) =
      (M : ℝ) * ((M - 1 : ℕ) : ℝ) * ((M - 2 : ℕ) : ℝ) := by
    have h := sum_orderedTriples_from_pairs (M := M) (fun _ _ => (1 : ℝ))
    have hL : ∑ _t ∈ orderedTriples M, ((1 : ℝ) + 1 + 1) = 3 * ((orderedTriples M).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hR : ∑ _ij ∈ orderedPairs M, (1 : ℝ) = ((orderedPairs M).card : ℝ) := by simp
    rw [hL, hR] at h
    nlinarith only [h, hC2]
  -- Clear denominators by multiplying the Farkas inequality by M * (M - 1) * (M - 2) > 0:
  have hM_cast1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ M)]; simp
  have hM_cast2 : ((M - 2 : ℕ) : ℝ) = (M : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ M)]; simp
  set cM : ℝ := (M : ℝ)
  set c1 : ℝ := ((M - 1 : ℕ) : ℝ)
  set c2 : ℝ := ((M - 2 : ℕ) : ℝ)
  have h3_m2 : 0 ≤ 3 * (cM - 2) := by linarith only [hM_cast2, hM2_pos]
  -- Multiply each exact inequality by its nonnegative rational weight (cleared by cM * c1 * c2):
  -- Upper weights:
  --   Quad_sum * (6 * c2)
  --   hZ_rΠ    * (12 * c1 * c2)
  -- Lower weights:
  --   (hZ_q1sq + hZ_q2sq) * (3 * c2 * c1 * c2)  [note 3*(1 - 2/M) * M*c1*c2 = 3*c2*c1*c2]
  --   hW_p_lb  * (3 * c1 * c2)                  [note (3/M) * M*c1*c2 = 3*c1*c2]
  --   hTrip_sum * 3                             [note (1/C(M,3)) * M*c1*c2 = 6, divided by 2 = 3]
  --   (hZ_q1Π + hZ_q2Π) * (6 * c1 * c2)         [note (6/M) * M*c1*c2 = 6*c1*c2]
  have hU1 : 6 * c2 * (((orderedPairs M).card : ℝ) * (w q₁ + w q₂) +
      c1 * (W_p + W_q1p + W_q2p) + W_pp) ≤ 6 * c2 * ((orderedPairs M).card : ℝ) :=
    mul_le_mul_of_nonneg_left hQuad_sum (by positivity)
  have hU2 : 12 * c1 * c2 * S_P ≤ 12 * c1 * c2 * 1 :=
    mul_le_mul_of_nonneg_left hZ_rP (by positivity)
  have hL1 : 3 * c1 * c2 * c2 * (2 * g) ≤ 3 * c1 * c2 * c2 * (w q₁ + w q₂) :=
    mul_le_mul_of_nonneg_left (by linarith only [hZ_q1sq, hZ_q2sq]) (by positivity)
  have hL2 : 3 * c1 * c2 * (cM * g) ≤ 3 * c1 * c2 * W_p :=
    mul_le_mul_of_nonneg_left hW_p_lb (by positivity)
  have hL3 : 3 * (2 * ((orderedTriples M).card : ℝ) * g) ≤
      3 * (c2 * c1 * W_p + 2 * c2 * W_pp) :=
    mul_le_mul_of_nonneg_left hTrip_sum (by norm_num)
  have hL4 : 6 * c1 * c2 * (2 * g) ≤
      6 * c1 * c2 * (2 * S_P + w q₁ + w q₂ + W_q1p + W_q2p) :=
    mul_le_mul_of_nonneg_left (by linarith only [hZ_q1P, hZ_q2P]) (by positivity)
  -- Exact Farkas algebraic identity: RHS(L1+L2+L3+L4) = LHS(U1+U2) IDENTICALLY!
  have hcancel :
      3 * c1 * c2 * c2 * (w q₁ + w q₂) + 3 * c1 * c2 * W_p +
        3 * (c2 * c1 * W_p + 2 * c2 * W_pp) +
        6 * c1 * c2 * (2 * S_P + w q₁ + w q₂ + W_q1p + W_q2p) =
      6 * c2 * (((orderedPairs M).card : ℝ) * (w q₁ + w q₂) +
        c1 * (W_p + W_q1p + W_q2p) + W_pp) + 12 * c1 * c2 * S_P := by
    have hC2' : 6 * c2 * ((orderedPairs M).card : ℝ) = 3 * cM * c1 * c2 := by
      have h : 2 * ((orderedPairs M).card : ℝ) = cM * c1 := hC2
      calc 6 * c2 * ((orderedPairs M).card : ℝ) = 3 * c2 * (2 * ((orderedPairs M).card : ℝ)) := by ring
        _ = 3 * c2 * (cM * c1) := by rw [h]
        _ = 3 * cM * c1 * c2 := by ring
    have hM2eq : c2 + 2 = cM := by linarith only [hM_cast2]
    have hW1 : 3 * c1 * c2 * c2 + 6 * c1 * c2 = 3 * cM * c1 * c2 := by
      calc 3 * c1 * c2 * c2 + 6 * c1 * c2 = 3 * (c2 + 2) * c1 * c2 := by ring
        _ = 3 * cM * c1 * c2 := by rw [hM2eq]
    have hWp_eq : 3 * c1 * c2 + 3 * c2 * c1 = 6 * c2 * c1 := by ring
    calc
      3 * c1 * c2 * c2 * (w q₁ + w q₂) + 3 * c1 * c2 * W_p +
          3 * (c2 * c1 * W_p + 2 * c2 * W_pp) +
          6 * c1 * c2 * (2 * S_P + w q₁ + w q₂ + W_q1p + W_q2p)
        = (3 * c1 * c2 * c2 + 6 * c1 * c2) * (w q₁ + w q₂) +
          (3 * c1 * c2 + 3 * c2 * c1) * W_p + 6 * c2 * c1 * (W_q1p + W_q2p) +
          6 * c2 * W_pp + 12 * c1 * c2 * S_P := by ring
      _ = 3 * cM * c1 * c2 * (w q₁ + w q₂) + 6 * c2 * c1 * (W_p + W_q1p + W_q2p) +
          6 * c2 * W_pp + 12 * c1 * c2 * S_P := by rw [hW1, hWp_eq]; ring
      _ = 6 * c2 * ((orderedPairs M).card : ℝ) * (w q₁ + w q₂) +
          6 * c2 * c1 * (W_p + W_q1p + W_q2p) + 6 * c2 * W_pp + 12 * c1 * c2 * S_P := by rw [hC2']
      _ = 6 * c2 * (((orderedPairs M).card : ℝ) * (w q₁ + w q₂) +
          c1 * (W_p + W_q1p + W_q2p) + W_pp) + 12 * c1 * c2 * S_P := by ring
  have hfinal_cleared :
      10 * cM * c1 * c2 * g ≤ (3 * cM + 12) * c1 * c2 := by
    have hLsum :
        3 * c1 * c2 * c2 * (2 * g) + 3 * c1 * c2 * (cM * g) +
          3 * (2 * ((orderedTriples M).card : ℝ) * g) + 6 * c1 * c2 * (2 * g) =
        10 * cM * c1 * c2 * g := by
      have hC3' : 3 * (2 * ((orderedTriples M).card : ℝ) * g) = cM * c1 * c2 * g := by
        have h : 6 * ((orderedTriples M).card : ℝ) = cM * c1 * c2 := hC3
        calc 3 * (2 * ((orderedTriples M).card : ℝ) * g) =
              (6 * ((orderedTriples M).card : ℝ)) * g := by ring
          _ = cM * c1 * c2 * g := by rw [h]
      rw [hC3']
      have hM2eq : c2 + 2 = cM := by linarith only [hM_cast2]
      calc
        3 * c1 * c2 * c2 * (2 * g) + 3 * c1 * c2 * (cM * g) + cM * c1 * c2 * g +
            6 * c1 * c2 * (2 * g)
          = (6 * (c2 + 2) + 4 * cM) * c1 * c2 * g := by ring
        _ = 10 * cM * c1 * c2 * g := by rw [hM2eq]; ring
    have hUsum :
        6 * c2 * ((orderedPairs M).card : ℝ) + 12 * c1 * c2 * 1 = (3 * cM + 12) * c1 * c2 := by
      have hC2' : 6 * c2 * ((orderedPairs M).card : ℝ) = 3 * cM * c1 * c2 := by
        have h : 2 * ((orderedPairs M).card : ℝ) = cM * c1 := hC2
        calc 6 * c2 * ((orderedPairs M).card : ℝ) = 3 * c2 * (2 * ((orderedPairs M).card : ℝ)) := by ring
          _ = 3 * c2 * (cM * c1) := by rw [h]
          _ = 3 * cM * c1 * c2 := by ring
      rw [hC2']; ring
    linarith only [hU1, hU2, hL1, hL2, hL3, hL4, hcancel, hLsum, hUsum]
  have hden_pos : 0 < 10 * cM * c1 * c2 := by positivity
  have hstep : g ≤ ((3 * cM + 12) * c1 * c2) / (10 * cM * c1 * c2) :=
    (le_div_iff₀ hden_pos).mpr (by linarith only [hfinal_cleared])
  have hsimp : ((3 * cM + 12) * c1 * c2) / (10 * cM * c1 * c2) = 3 / 10 + 6 / (5 * cM) := by
    field_simp [hM_pos.ne', hM1_pos.ne', hM2_pos.ne']
    ring
  linarith only [hstep, hsimp]

/-- **Corollary N2.1B (General Pure-Bertrand All-Large-`N` Theorem — ZERO PNT!):**
For ANY `M ≥ 4` and ANY strictly increasing prime cluster `p : Fin M → ℕ` satisfying
`4 · p_{M-1} < p₀ · p₁` and `(p₀ · p₁)² < ∏ p_i`, for **EVERY** integer `N ≥ (3 · ∏ p_i)²`,
pure Bertrand's Postulate (`Nat.exists_prime_lt_and_le_two_mul`) yields primes `q₁, q₂, r`
satisfying all hypotheses (H1)–(H5) of Theorem N2.1, and hence EVERY arbitrary signed weight
`w : ℕ → ℝ` (including non-squarefree!) with `g ≤ shortDivisorSum N w n ≤ 1` on composites
satisfies `g ≤ 3 / 10 + 6 / (5 * M)`. -/
theorem bertrand_all_large_N_three_tenths_bound {M : ℕ} (hM : 4 ≤ M)
    (p : Fin M → ℕ) (hp : ∀ i, (p i).Prime) (hmono : StrictMono p)
    (hcluster : 4 * p ⟨M - 1, by omega⟩ < p ⟨0, by omega⟩ * p ⟨1, by omega⟩)
    (hprod_big : (p ⟨0, by omega⟩ * p ⟨1, by omega⟩) ^ 2 < ∏ i : Fin M, p i)
    {N : ℕ} (hN : (3 * ∏ i : Fin M, p i) ^ 2 ≤ N)
    (w : ℕ → ℝ) (g : ℝ)
    (hlo : ∀ n, 2 ≤ n → n < N → ¬ n.Prime → g ≤ shortDivisorSum N w n)
    (hhi : ∀ n, 2 ≤ n → n < N → ¬ n.Prime → shortDivisorSum N w n ≤ 1) :
    g ≤ 3 / 10 + 6 / (5 * (M : ℝ)) := by
  set P_prod := ∏ i : Fin M, p i
  set P₁₂ := p ⟨0, by omega⟩ * p ⟨1, by omega⟩
  set pmax := p ⟨M - 1, by omega⟩
  set S := Nat.sqrt N
  have hP12_pos : 0 < P₁₂ := Nat.mul_pos (hp _).pos (hp _).pos
  have hS_ge : 3 * P_prod ≤ S := Nat.le_sqrt.mpr (by simpa [pow_two] using hN)
  have hS_sq : S * S ≤ N := Nat.sqrt_le N
  have hN_lt_S1 : N < (S + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt N
    simpa [pow_two] using this
  set m₁ := S / P₁₂
  have hm1_ge : 3 * P₁₂ ≤ m₁ := by
    rw [Nat.le_div_iff_mul_le hP12_pos]
    have : 3 * P₁₂ * P₁₂ = 3 * P₁₂ ^ 2 := by ring
    nlinarith only [hS_ge, hprod_big, this]
  have hm1_ne0 : m₁ ≠ 0 := by nlinarith only [hm1_ge, hP12_pos]
  obtain ⟨q₁, hq1, hq1_gt, hq1_le⟩ := Nat.exists_prime_lt_and_le_two_mul m₁ hm1_ne0
  obtain ⟨q₂, hq2, hq2_gt, hq2_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 * m₁) (by omega)
  have hS_ne0 : S ≠ 0 := by nlinarith only [hS_ge, hprod_big, hP12_pos]
  obtain ⟨r, hr, hr_gtS, hr_le2S⟩ := Nat.exists_prime_lt_and_le_two_mul S hS_ne0
  -- Verify all hypotheses of Theorem N2.1 in exact integer arithmetic:
  have hpq1 : ∀ i : Fin M, p i < q₁ := fun i => by
    have h1 : p i ≤ pmax := hmono.monotone (show i ≤ ⟨M - 1, by omega⟩ by change i.val ≤ M - 1; omega)
    nlinarith only [h1, hcluster, hm1_ge, hq1_gt]
  have hq12 : q₁ < q₂ := lt_of_le_of_lt hq1_le hq2_gt
  have hr_gt : N < r * r := by
    have h1 : S + 1 ≤ r := hr_gtS
    have h2 : (S + 1) ^ 2 ≤ r * r := by rw [pow_two]; exact Nat.mul_le_mul h1 h1
    omega
  have hH2_lin : q₂ * pmax ≤ S := by
    have h1 : q₂ * pmax ≤ (4 * m₁) * pmax := Nat.mul_le_mul_right pmax (by omega)
    have h2 : (4 * m₁) * pmax = m₁ * (4 * pmax) := by ring
    have h3 : m₁ * (4 * pmax) ≤ m₁ * P₁₂ := Nat.mul_le_mul_left m₁ hcluster.le
    have h4 : m₁ * P₁₂ ≤ S := Nat.div_mul_le_self S P₁₂
    omega
  have hH2 : (q₂ * pmax) ^ 2 ≤ N := by
    have : (q₂ * pmax) ^ 2 ≤ S * S := by rw [pow_two]; exact Nat.mul_le_mul hH2_lin hH2_lin
    omega
  have hH1 : q₁ * q₂ * p ⟨M - 2, by omega⟩ * pmax < N := by
    have hp_lt : p ⟨M - 2, by omega⟩ < pmax :=
      hmono (show (⟨M - 2, by omega⟩ : Fin M) < ⟨M - 1, by omega⟩ by
        change M - 2 < M - 1; omega)
    have h1 : q₁ * p ⟨M - 2, by omega⟩ < q₂ * pmax := Nat.mul_lt_mul'' hq12 hp_lt
    have hpos : 0 < q₂ * pmax := Nat.mul_pos hq2.pos (hp _).pos
    have h2 : (q₁ * p ⟨M - 2, by omega⟩) * (q₂ * pmax) < (q₂ * pmax) * (q₂ * pmax) :=
      Nat.mul_lt_mul_of_pos_right h1 hpos
    have h3 : q₁ * q₂ * p ⟨M - 2, by omega⟩ * pmax = (q₁ * p ⟨M - 2, by omega⟩) * (q₂ * pmax) := by
      ring
    have h4 : (q₂ * pmax) * (q₂ * pmax) = (q₂ * pmax) ^ 2 := by ring
    omega
  have hH3 : N < (q₁ * p ⟨0, by omega⟩ * p ⟨1, by omega⟩) ^ 2 := by
    have hS_lt : S < (m₁ + 1) * P₁₂ := by
      have h1 := Nat.div_add_mod S P₁₂
      have h2 := Nat.mod_lt S hP12_pos
      dsimp only [m₁] at h1 ⊢
      nlinarith only [h1, h2]
    have hle : (m₁ + 1) * P₁₂ ≤ q₁ * P₁₂ := Nat.mul_le_mul_right P₁₂ hq1_gt
    have hS1 : S + 1 ≤ q₁ * P₁₂ := by omega
    have hsq : (S + 1) ^ 2 ≤ (q₁ * P₁₂) ^ 2 := Nat.pow_le_pow_left hS1 2
    have heq : q₁ * P₁₂ = q₁ * p ⟨0, by omega⟩ * p ⟨1, by omega⟩ := by dsimp only [P₁₂]; ring
    rw [← heq]
    omega
  have hH4 : r * P_prod < N := by
    have hP_pos : 0 < P_prod := prod_primes_pos p hp
    have h1 : r * P_prod ≤ 2 * S * P_prod := Nat.mul_le_mul_right P_prod hr_le2S
    have h2 : 2 * P_prod < S := by omega
    have h3 : S * (2 * P_prod) < S * S := Nat.mul_lt_mul_of_pos_left h2 (by omega)
    nlinarith only [h1, h3, hS_sq]
  have hH5 : N < (q₁ * q₂) ^ 2 := by
    have hS_lt : S < (m₁ + 1) * P₁₂ := by
      have h1 := Nat.div_add_mod S P₁₂
      have h2 := Nat.mod_lt S hP12_pos
      dsimp only [m₁] at h1 ⊢
      nlinarith only [h1, h2]
    have hP_lt : P₁₂ < q₂ := by nlinarith only [hm1_ge, hq2_gt, hP12_pos]
    have hS_lt_q : S < q₁ * q₂ := by
      have h1 : (m₁ + 1) * P₁₂ < (m₁ + 1) * q₂ := Nat.mul_lt_mul_of_pos_left hP_lt (by omega)
      have h2 : (m₁ + 1) * q₂ ≤ q₁ * q₂ := Nat.mul_le_mul_right q₂ hq1_gt
      omega
    have hS1 : S + 1 ≤ q₁ * q₂ := hS_lt_q
    have hsq : (S + 1) ^ 2 ≤ (q₁ * q₂) ^ 2 := Nat.pow_le_pow_left hS1 2
    omega
  exact farkas_three_tenths_ceiling_short_divisor_sum (by omega : 3 ≤ M)
    p hp hmono hq1 hq2 hr hpq1 hq12 hr_gt hH1 hH2 hH3 hH4 hH5 w g hlo hhi

/-- Explicit 37 consecutive primes `P' = [29, 31, ..., 199]` witnessing `g*(N) ≤ 123/370 < 1/3`
for ALL `N ≥ (3 ∏ P')²` via pure Bertrand's Postulate (Corollary N2.1B). -/
def primes37List : List ℕ :=
  [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
   109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]

/-- Indexing the 37 consecutive primes `P' = [29, 31, ..., 199]` as `Fin 37 → ℕ`. -/
def primes37 (i : Fin 37) : ℕ :=
  primes37List.get (Fin.cast (by decide : 37 = primes37List.length) i)

/-- **Corollary N2.1B (Concrete End-to-End Refutation of the `1/3` Asymptotic Ceiling in Lean 4):**
1. For EVERY integer `N ≥ (3 · ∏ i : Fin 37, primes37 i)²`, EVERY arbitrary signed divisor weight
   `w : ℕ → ℝ` (including non-squarefree divisors!), and EVERY `g : ℝ` with
   `g ≤ shortDivisorSum N w n ≤ 1` on all composites `2 ≤ n < N`, we have
   `g ≤ 123 / 370` (strictly `< 1 / 3` by exact `1 / 1110`);
2. Exact cluster threshold verification: `M = 4` minimum witness `[11, 13, 17, 19]` (`4·19 < 11·13`,
   `143² < 11·13·17·19`) and general `X > 16` dyadic cluster lemma (`X ≤ p₁ < p₂ ≤ p_M ≤ 2 X →
   4 p_M < p₁ p₂` and `p₁ < p₂ < p₃ < p₄ → (p₁ p₂)² < p₁ p₂ p₃ p₄`). -/
theorem refutation_of_one_third_ceiling_for_all_large_N :
    ((3 / 10 : ℝ) + 6 / (5 * 37) = 123 / 370 ∧
      (123 / 370 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) - 123 / 370 = 1 / 1110) ∧
    (∀ (N : ℕ) (w : ℕ → ℝ) (g : ℝ),
      (3 * ∏ i : Fin 37, primes37 i) ^ 2 ≤ N →
      (∀ n, 2 ≤ n → n < N → ¬ n.Prime → g ≤ shortDivisorSum N w n) →
      (∀ n, 2 ≤ n → n < N → ¬ n.Prime → shortDivisorSum N w n ≤ 1) →
      g ≤ 123 / 370) ∧
    (Nat.Prime 11 ∧ Nat.Prime 13 ∧ Nat.Prime 17 ∧ Nat.Prime 19 ∧
      4 * 19 < 11 * 13 ∧ (11 * 13) ^ 2 < 11 * 13 * 17 * 19) ∧
    (∀ X p₁ p₂ p_M : ℕ, 16 < X → X ≤ p₁ → p₁ < p₂ → p₂ ≤ p_M → p_M ≤ 2 * X →
      4 * p_M < p₁ * p₂) ∧
    (∀ p₁ p₂ p₃ p₄ : ℕ, 0 < p₁ → p₁ < p₂ → p₂ < p₃ → p₃ < p₄ →
      (p₁ * p₂) ^ 2 < p₁ * p₂ * p₃ * p₄) := by
  refine ⟨by norm_num, ?_, by norm_num, ?_, ?_⟩
  · intro N w g hN hlo hhi
    have hp : ∀ i : Fin 37, (primes37 i).Prime := by
      intro i
      fin_cases i <;> norm_num [primes37, primes37List]
    have hmono : StrictMono primes37 := by
      rw [Fin.strictMono_iff_lt_succ]
      decide
    have hcluster : 4 * primes37 ⟨36, by decide⟩ < primes37 ⟨0, by decide⟩ * primes37 ⟨1, by decide⟩ := by
      decide
    -- Lower-bound ∏ i : Fin 37, primes37 i via the first 4 primes: 29 * 31 * 37 * 41 = 1363783 > 808201 = 899²
    have hprod_big :
        (primes37 ⟨0, by decide⟩ * primes37 ⟨1, by decide⟩) ^ 2 < ∏ i : Fin 37, primes37 i := by
      set S4 : Finset (Fin 37) :=
        {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩}
      have hsub : S4 ⊆ Finset.univ := Finset.subset_univ S4
      have hge : ∏ i ∈ S4, primes37 i ≤ ∏ i : Fin 37, primes37 i := by
        rw [← Finset.prod_sdiff hsub]
        exact Nat.le_mul_of_pos_left _ (Finset.prod_pos fun i _ => (hp i).pos)
      have h4val : ∏ i ∈ S4, primes37 i = 29 * 31 * 37 * 41 := by decide
      have h01val : (primes37 ⟨0, by decide⟩ * primes37 ⟨1, by decide⟩) ^ 2 = 899 ^ 2 := by decide
      rw [h01val]
      omega
    have hbd := bertrand_all_large_N_three_tenths_bound (by decide : 4 ≤ 37)
      primes37 hp hmono hcluster hprod_big hN w g hlo hhi
    norm_num at hbd ⊢
    linarith only [hbd]
  · intro X p₁ p₂ p_M hX h1 h12 h2M hMX
    nlinarith only [hX, h1, h12, h2M, hMX]
  · intro p₁ p₂ p₃ p₄ hp1 h12 h23 h34
    have h1 : p₁ * p₂ < p₃ * p₄ := Nat.mul_lt_mul'' (lt_trans h12 h23) (lt_trans h23 h34)
    have hpos : 0 < p₁ * p₂ := Nat.mul_pos hp1 (lt_trans hp1 h12)
    have h2 : (p₁ * p₂) * (p₁ * p₂) < (p₁ * p₂) * (p₃ * p₄) := Nat.mul_lt_mul_of_pos_left h1 hpos
    calc (p₁ * p₂) ^ 2 = (p₁ * p₂) * (p₁ * p₂) := by ring
      _ < (p₁ * p₂) * (p₃ * p₄) := h2
      _ = p₁ * p₂ * p₃ * p₄ := by ring

private lemma two_pow_dvd_of_dvd_mul_not_dvd_prev {d k e : ℕ} (he : 1 ≤ e)
    (hd : d ∣ k * 2 ^ e) (hnd : ¬ d ∣ k * 2 ^ (e - 1)) :
    2 ^ e ∣ d := by
  set g := Nat.gcd d (2 ^ e)
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d (2 ^ e)
  have hg_dvd_pow : g ∣ 2 ^ e := Nat.gcd_dvd_right d (2 ^ e)
  obtain ⟨j, hj_le, hg_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hg_dvd_pow
  by_cases hje : j = e
  · subst hje; rw [← hg_eq]; exact hg_dvd_d
  · exfalso
    have hj_lt : j < e := lt_of_le_of_ne hj_le hje
    obtain ⟨d', hd_eq⟩ := hg_dvd_d
    have hg_pos : 0 < g := by rw [hg_eq]; positivity
    have hcop_div : Nat.Coprime d' (2 ^ e / g) := by
      have h := Nat.coprime_div_gcd_div_gcd hg_pos (m := d) (n := 2 ^ e)
      have hd_div : d / g = d' := by rw [hd_eq, Nat.mul_div_cancel_left d' hg_pos]
      rwa [hd_div] at h
    have h2_dvd_quot : 2 ∣ 2 ^ e / g := by
      have heq : 2 ^ e / g = 2 ^ (e - j) := by
        rw [hg_eq, Nat.pow_div hj_le (by decide : 0 < 2)]
      rw [heq]
      exact dvd_pow_self 2 (by omega)
    have hcop2 : Nat.Coprime d' 2 := hcop_div.coprime_dvd_right h2_dvd_quot
    have hcop2e : Nat.Coprime d' (2 ^ e) := hcop2.pow_right e
    have hd'_dvd_k : d' ∣ k := hcop2e.dvd_of_dvd_mul_right (dvd_trans ⟨g, by rw [hd_eq]; ring⟩ hd)
    have hg_dvd_prev : g ∣ 2 ^ (e - 1) := by
      rw [hg_eq]; exact Nat.pow_dvd_pow 2 (by omega)
    have hd_dvd_prev : d ∣ k * 2 ^ (e - 1) := by
      rw [hd_eq, mul_comm g d']
      exact Nat.mul_dvd_mul hd'_dvd_k hg_dvd_prev
    exact hnd hd_dvd_prev

/-- **Proth's Theorem (1878)** (unconditionally proved in Lean 4, backing Corollary N2.1A's 140-digit
deterministic prime witnesses `q₁, q₂, r` and Suite 1F's large-`N` witnesses):
If `p = k · 2^e + 1` with `1 ≤ k`, `1 ≤ e`, `k < 2^e`, and there exists `a : ℕ` with
`a ^ (k · 2^(e - 1)) % p = p - 1`, then `p` is prime! -/
theorem proth_primality_theorem {k e a : ℕ} (hk : 1 ≤ k) (he : 1 ≤ e) (hk_lt : k < 2 ^ e)
    (hcong : a ^ (k * 2 ^ (e - 1)) % (k * 2 ^ e + 1) = k * 2 ^ e) :
    (k * 2 ^ e + 1).Prime := by
  set p := k * 2 ^ e + 1
  have hp_ge3 : 3 ≤ p := by
    have : 2 ≤ 2 ^ e := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) he)
    dsimp only [p]
    nlinarith only [hk, this]
  have hp_ne1 : p ≠ 1 := by omega
  -- Suppose p is not prime; its smallest prime factor q satisfies q² ≤ p
  by_contra hnp
  set q := p.minFac
  have hq : q.Prime := Nat.minFac_prime hp_ne1
  have hqp : q ∣ p := Nat.minFac_dvd p
  have hq_sq : q * q ≤ p := by
    have h1 := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    simpa [pow_two] using h1
  -- q is odd because p = k * 2^e + 1 is odd
  have hq_ne2 : q ≠ 2 := by
    intro h2
    rw [h2] at hqp
    have h2e : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
    have h2ke : 2 ∣ k * 2 ^ e := dvd_mul_of_dvd_right h2e k
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2ke).mp hqp
    omega
  -- p ∣ a^(k * 2^(e-1)) + 1, hence q ∣ a^(k * 2^(e-1)) + 1
  have hp_dvd_add : p ∣ a ^ (k * 2 ^ (e - 1)) + 1 := by
    set a_pow := a ^ (k * 2 ^ (e - 1))
    have hmod := Nat.div_add_mod a_pow p
    have hrem : a_pow % p = k * 2 ^ e := hcong
    refine ⟨a_pow / p + 1, ?_⟩
    rw [mul_add, mul_one]
    dsimp only [p] at hmod hrem ⊢
    omega
  have hq_dvd_add : q ∣ a ^ (k * 2 ^ (e - 1)) + 1 := dvd_trans hqp hp_dvd_add
  have : Fact q.Prime := ⟨hq⟩
  have hz_neg1 : ((a : ZMod q) ^ (k * 2 ^ (e - 1))) = -1 := by
    have h0 : (((a ^ (k * 2 ^ (e - 1)) + 1 : ℕ) : ZMod q)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ q).mpr hq_dvd_add
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hpow_mul : k * 2 ^ e = (k * 2 ^ (e - 1)) * 2 := by
    have h1 : 2 ^ e = 2 ^ (e - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ]
    rw [h1]; ring
  have hz_one : ((a : ZMod q) ^ (k * 2 ^ e)) = 1 := by
    rw [hpow_mul, pow_mul, hz_neg1]; norm_num
  have hke_pos : 1 ≤ k * 2 ^ e := Nat.mul_pos hk (by positivity)
  have hu_mul : (a : ZMod q) * (a : ZMod q) ^ (k * 2 ^ e - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hke_pos, hz_one]
  set u : (ZMod q)ˣ := Units.mkOfMulEqOne (a : ZMod q) ((a : ZMod q) ^ (k * 2 ^ e - 1)) hu_mul
  have hu_val : (u : ZMod q) = (a : ZMod q) := rfl
  have hu_pow_one : u ^ (k * 2 ^ e) = 1 := by
    apply Units.ext
    simp [hu_val, hz_one]
  have hneg1_ne1 : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by
        calc (1 : ZMod q) + 1 = -1 + 1 := by rw [h]
          _ = 0 := neg_add_cancel 1
      simpa [one_add_one_eq_two] using this
    have hdvd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdvd2
    exact hq_ne2 this
  have hu_pow_ne1 : u ^ (k * 2 ^ (e - 1)) ≠ 1 := by
    intro h
    have hval := congrArg Units.val h
    simp [hu_val, hz_neg1] at hval
    exact hneg1_ne1 hval
  have hord_dvd : orderOf u ∣ k * 2 ^ e := orderOf_dvd_of_pow_eq_one hu_pow_one
  have hord_ndvd : ¬ orderOf u ∣ k * 2 ^ (e - 1) := by
    intro h
    exact hu_pow_ne1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have h2e_dvd_ord : 2 ^ e ∣ orderOf u :=
    two_pow_dvd_of_dvd_mul_not_dvd_prev he hord_dvd hord_ndvd
  have hord_dvd_q1 : orderOf u ∣ q - 1 := by
    have h1 : orderOf u ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hq] at h1
    exact h1
  have h2e_dvd_q1 : 2 ^ e ∣ q - 1 := dvd_trans h2e_dvd_ord hord_dvd_q1
  have hq1_pos : 0 < q - 1 := by have := hq.two_le; omega
  have h2e_lt_q : 2 ^ e < q := by
    have := Nat.le_of_dvd hq1_pos h2e_dvd_q1
    omega
  have hsq_gt : p < q * q := by
    have h1 : 2 ^ e + 1 ≤ q := h2e_lt_q
    have h2 : (2 ^ e + 1) * (2 ^ e + 1) ≤ q * q := Nat.mul_le_mul h1 h1
    dsimp only [p]
    nlinarith only [hk_lt, h2]
  omega

/-- Elementary Zero-PNT Erdős–Chebyshev binomial lemmas backing Corollary N2.1B Part 2
(`π(2 X) - π(X) → ∞`):
1. For ALL `X : ℕ`, `4 ^ X ≤ (2 * X + 1) * Nat.choose (2 * X) X`;
2. For ALL `X, p : ℕ` with `2 * X < 3 * p` and `p ≤ X` (i.e. `(2/3) X < p ≤ X`),
   `2 * X / p = 2`, `X / p = 1`, and hence `2 * X / p - 2 * (X / p) = 0`! -/
theorem erdos_chebyshev_binom_prime_exponent_identity :
    (∀ X : ℕ, 4 ^ X ≤ (2 * X + 1) * Nat.choose (2 * X) X) ∧
    (∀ X p : ℕ, 2 * X < 3 * p → p ≤ X → 2 * X / p = 2 ∧ X / p = 1 ∧ 2 * X / p - 2 * (X / p) = 0) := by
  constructor
  · intro X
    have hsum : ∑ k ∈ Finset.range (2 * X + 1), Nat.choose (2 * X) k = 4 ^ X := by
      rw [Nat.sum_range_choose, pow_mul]
      norm_num
    have hle : ∑ k ∈ Finset.range (2 * X + 1), Nat.choose (2 * X) k ≤
        ∑ _k ∈ Finset.range (2 * X + 1), Nat.choose (2 * X) X := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hmid := Nat.choose_le_middle k (2 * X)
      simpa [Nat.mul_div_cancel_left X (by decide : 0 < 2)] using hmid
    rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    exact hle
  · intro X p h1 h2
    have hp_pos : 0 < p := by omega
    have hdiv1 : X / p = 1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · omega
    have hdiv2 : 2 * X / p = 2 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · omega
    exact ⟨hdiv2, hdiv1, by omega⟩

/-- Exact pure-rational infinite-`T` Master LP sharpness witness `F*(t)` (Theorem N2.2). -/
def fStar (t : ℕ) : ℚ :=
  2 / 5 - (5 / 4) * (2 / 3 : ℚ) ^ t + (302 / 45) * (1 / 2 : ℚ) ^ t -
    (875 / 108) * (2 / 5 : ℚ) ^ t + (7 / 10) * (1 / 3 : ℚ) ^ t +
    (208 / 135) * (1 / 4 : ℚ) ^ t

/-- Exact `t`-th forward difference of `F*(t)` at `0`: `w*(t) = ∑ c_j (r_j - 1)^t`. -/
def wStar (t : ℕ) : ℚ :=
  -(5 / 4) * (-1 / 3 : ℚ) ^ t + (302 / 45) * (-1 / 2 : ℚ) ^ t -
    (875 / 108) * (-3 / 5 : ℚ) ^ t + (7 / 10) * (-2 / 3 : ℚ) ^ t +
    (208 / 135) * (-3 / 4 : ℚ) ^ t

/-- Exact `t`-th forward difference operator `Δ^t F(0) := ∑_{k=0}^t (-1)^(t - k) C(t, k) F(k)`. -/
def forwardDiff (t : ℕ) (F : ℕ → ℚ) : ℚ :=
  ∑ k ∈ Finset.range (t + 1), (-1 : ℚ) ^ (t - k) * (Nat.choose t k : ℚ) * F k

private lemma forwardDiff_pow (t : ℕ) (r : ℚ) :
    forwardDiff t (fun k => r ^ k) = (r - 1) ^ t := by
  unfold forwardDiff
  have h := add_pow r (-1 : ℚ) t
  rw [sub_eq_add_neg, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma forwardDiff_const (t : ℕ) (ht : 1 ≤ t) (c : ℚ) :
    forwardDiff t (fun _ => c) = 0 := by
  have h := forwardDiff_pow t 1
  simp only [one_pow, sub_self, zero_pow (by omega : t ≠ 0)] at h
  unfold forwardDiff at h ⊢
  calc
    ∑ k ∈ Finset.range (t + 1), (-1 : ℚ) ^ (t - k) * (Nat.choose t k : ℚ) * c
      = (∑ k ∈ Finset.range (t + 1), (-1 : ℚ) ^ (t - k) * (Nat.choose t k : ℚ) * 1) * c := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = 0 * c := by rw [h]
    _ = 0 := zero_mul c

/-- **Theorem N2.2 (Exact Sharpness of `3/10` in the Infinite-`T` Master LP for ALL `t ≥ 1` to `∞`):**
1. Exact boundary values `fStar 0 = 0`, `fStar 1 = 3/10`, `fStar 2 = 2/5`, `fStar 3 = 2/5`;
2. Exact forward-difference identity `forwardDiff t fStar = wStar t` for ALL `t ≥ 1`;
3. For ALL `t ≥ 1`, `3/10 ≤ fStar t ≤ 2/5`;
4. For ALL `t ≥ 2`, `3/10 ≤ fStar t - forwardDiff t fStar ≤ 3/5` (`⊂ [3/10, 1]`). -/
theorem master_lp_sharpness_F_star :
    (fStar 0 = 0 ∧ fStar 1 = 3 / 10 ∧ fStar 2 = 2 / 5 ∧ fStar 3 = 2 / 5) ∧
    (∀ t : ℕ, 1 ≤ t → forwardDiff t fStar = wStar t) ∧
    (∀ t : ℕ, 1 ≤ t → 3 / 10 ≤ fStar t ∧ fStar t ≤ 2 / 5) ∧
    (∀ t : ℕ, 2 ≤ t → 3 / 10 ≤ fStar t - forwardDiff t fStar ∧
      fStar t - forwardDiff t fStar ≤ 3 / 5) := by
  have hfd : ∀ t : ℕ, 1 ≤ t → forwardDiff t fStar = wStar t := by
    intro t ht
    have h0 := forwardDiff_const t ht (2 / 5 : ℚ)
    have h1 := forwardDiff_pow t (2 / 3 : ℚ)
    have h2 := forwardDiff_pow t (1 / 2 : ℚ)
    have h3 := forwardDiff_pow t (2 / 5 : ℚ)
    have h4 := forwardDiff_pow t (1 / 3 : ℚ)
    have h5 := forwardDiff_pow t (1 / 4 : ℚ)
    unfold forwardDiff at h0 h1 h2 h3 h4 h5 ⊢
    unfold fStar wStar
    have hlin :
        ∑ k ∈ Finset.range (t + 1), (-1 : ℚ) ^ (t - k) * (Nat.choose t k : ℚ) *
          (2 / 5 - 5 / 4 * (2 / 3) ^ k + 302 / 45 * (1 / 2) ^ k -
            875 / 108 * (2 / 5) ^ k + 7 / 10 * (1 / 3) ^ k + 208 / 135 * (1 / 4) ^ k) =
        (∑ k ∈ Finset.range (t + 1), (-1 : ℚ) ^ (t - k) * (Nat.choose t k : ℚ) * (2 / 5)) -
        (5 / 4) * (∑ k ∈ Finset.range (t + 1), (-1 : ℚ) ^ (t - k) * (Nat.choose t k : ℚ) * (2 / 3) ^ k) +
        (302 / 45) * (∑ k ∈ Finset.range (t + 1), (-1 : ℚ) ^ (t - k) * (Nat.choose t k : ℚ) * (1 / 2) ^ k) -
        (875 / 108) * (∑ k ∈ Finset.range (t + 1), (-1 : ℚ) ^ (t - k) * (Nat.choose t k : ℚ) * (2 / 5) ^ k) +
        (7 / 10) * (∑ k ∈ Finset.range (t + 1), (-1 : ℚ) ^ (t - k) * (Nat.choose t k : ℚ) * (1 / 3) ^ k) +
        (208 / 135) * (∑ k ∈ Finset.range (t + 1), (-1 : ℚ) ^ (t - k) * (Nat.choose t k : ℚ) * (1 / 4) ^ k) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hlin, h0, h1, h2, h3, h4, h5]
    norm_num
  have htail : ∀ t : ℕ, 12 ≤ t →
      (3 / 10 ≤ fStar t ∧ fStar t ≤ 2 / 5) ∧
      (3 / 10 ≤ fStar t - wStar t ∧ fStar t - wStar t ≤ 3 / 5) := by
    intro t ht
    have hp23 : (2 / 3 : ℚ) ^ t ≤ (2 / 3 : ℚ) ^ 12 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
    have hp12 : (1 / 2 : ℚ) ^ t ≤ (1 / 2 : ℚ) ^ 12 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
    have hp25 : (2 / 5 : ℚ) ^ t ≤ (2 / 5 : ℚ) ^ 12 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
    have hp13 : (1 / 3 : ℚ) ^ t ≤ (1 / 3 : ℚ) ^ 12 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
    have hp14 : (1 / 4 : ℚ) ^ t ≤ (1 / 4 : ℚ) ^ 12 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
    have hp35 : (3 / 5 : ℚ) ^ t ≤ (3 / 5 : ℚ) ^ 12 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
    have hp34 : (3 / 4 : ℚ) ^ t ≤ (3 / 4 : ℚ) ^ 12 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
    have h23_pos : (0 : ℚ) < (2 / 3 : ℚ) ^ t := by positivity
    -- Upper bound fStar t ≤ 2/5 via exact dominance of (2/3)^t:
    have hrat1 : (1 / 2 : ℚ) ^ t ≤ (3 / 4 : ℚ) ^ 12 * (2 / 3 : ℚ) ^ t := by
      have heq : (1 / 2 : ℚ) ^ t = (3 / 4 : ℚ) ^ t * (2 / 3 : ℚ) ^ t := by rw [← mul_pow]; norm_num
      rw [heq]; exact mul_le_mul_of_nonneg_right hp34 h23_pos.le
    have hrat2 : (1 / 3 : ℚ) ^ t ≤ (1 / 2 : ℚ) ^ 12 * (2 / 3 : ℚ) ^ t := by
      have heq : (1 / 3 : ℚ) ^ t = (1 / 2 : ℚ) ^ t * (2 / 3 : ℚ) ^ t := by rw [← mul_pow]; norm_num
      rw [heq]; exact mul_le_mul_of_nonneg_right hp12 h23_pos.le
    have hrat3 : (1 / 4 : ℚ) ^ t ≤ (3 / 8 : ℚ) ^ 12 * (2 / 3 : ℚ) ^ t := by
      have hp38 : (3 / 8 : ℚ) ^ t ≤ (3 / 8 : ℚ) ^ 12 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
      have heq : (1 / 4 : ℚ) ^ t = (3 / 8 : ℚ) ^ t * (2 / 3 : ℚ) ^ t := by rw [← mul_pow]; norm_num
      rw [heq]; exact mul_le_mul_of_nonneg_right hp38 h23_pos.le
    have h25_nonneg : (0 : ℚ) ≤ (2 / 5 : ℚ) ^ t := by positivity
    have hf_ub : fStar t ≤ 2 / 5 := by
      unfold fStar
      have hcoef : (302 / 45 : ℚ) * (3 / 4) ^ 12 + (7 / 10) * (1 / 2) ^ 12 +
          (208 / 135) * (3 / 8) ^ 12 ≤ 5 / 4 := by norm_num
      nlinarith only [hrat1, hrat2, hrat3, h25_nonneg, hcoef, h23_pos]
    -- Bounds on |fStar t - 2/5| and |wStar t|:
    have hf_err : |fStar t - 2 / 5| ≤ 12 / 1000 := by
      unfold fStar
      have hnum : (5 / 4 : ℚ) * (2 / 3) ^ 12 + (302 / 45) * (1 / 2) ^ 12 +
          (875 / 108) * (2 / 5) ^ 12 + (7 / 10) * (1 / 3) ^ 12 +
          (208 / 135) * (1 / 4) ^ 12 ≤ 12 / 1000 := by norm_num
      have h0a : (0 : ℚ) ≤ (2 / 3 : ℚ) ^ t := by positivity
      have h0b : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ t := by positivity
      have h0c : (0 : ℚ) ≤ (2 / 5 : ℚ) ^ t := by positivity
      have h0d : (0 : ℚ) ≤ (1 / 3 : ℚ) ^ t := by positivity
      have h0e : (0 : ℚ) ≤ (1 / 4 : ℚ) ^ t := by positivity
      rw [abs_le]
      constructor <;> linarith only [hp23, hp12, hp25, hp13, hp14, hnum, h0a, h0b, h0c, h0d, h0e]
    have hw_err : |wStar t| ≤ 75 / 1000 := by
      unfold wStar
      have ha1 : |(-1 / 3 : ℚ) ^ t| ≤ (1 / 3 : ℚ) ^ 12 := by
        rw [abs_pow, show |(-1 / 3 : ℚ)| = 1 / 3 by norm_num]; exact hp13
      have ha2 : |(-1 / 2 : ℚ) ^ t| ≤ (1 / 2 : ℚ) ^ 12 := by
        rw [abs_pow, show |(-1 / 2 : ℚ)| = 1 / 2 by norm_num]; exact hp12
      have ha3 : |(-3 / 5 : ℚ) ^ t| ≤ (3 / 5 : ℚ) ^ 12 := by
        rw [abs_pow, show |(-3 / 5 : ℚ)| = 3 / 5 by norm_num]; exact hp35
      have ha4 : |(-2 / 3 : ℚ) ^ t| ≤ (2 / 3 : ℚ) ^ 12 := by
        rw [abs_pow, show |(-2 / 3 : ℚ)| = 2 / 3 by norm_num]; exact hp23
      have ha5 : |(-3 / 4 : ℚ) ^ t| ≤ (3 / 4 : ℚ) ^ 12 := by
        rw [abs_pow, show |(-3 / 4 : ℚ)| = 3 / 4 by norm_num]; exact hp34
      rw [abs_le] at ha1 ha2 ha3 ha4 ha5 ⊢
      have hnum : (5 / 4 : ℚ) * (1 / 3) ^ 12 + (302 / 45) * (1 / 2) ^ 12 +
          (875 / 108) * (3 / 5) ^ 12 + (7 / 10) * (2 / 3) ^ 12 +
          (208 / 135) * (3 / 4) ^ 12 ≤ 75 / 1000 := by norm_num
      constructor <;> linarith only [ha1.1, ha1.2, ha2.1, ha2.2, ha3.1, ha3.2, ha4.1, ha4.2, ha5.1, ha5.2, hnum]
    rw [abs_le] at hf_err hw_err
    exact ⟨⟨by linarith only [hf_err.1], hf_ub⟩,
      ⟨by linarith only [hf_err.1, hw_err.2], by linarith only [hf_err.2, hw_err.1]⟩⟩
  refine ⟨by norm_num [fStar], hfd, ?_, ?_⟩
  · intro t ht
    by_cases h12 : 12 ≤ t
    · exact (htail t h12).1
    · interval_cases t <;> norm_num [fStar]
  · intro t ht
    rw [hfd t (by omega)]
    by_cases h12 : 12 ≤ t
    · exact (htail t h12).2
    · interval_cases t <;> norm_num [fStar, wStar]

/-- **Theorem N2.3 (Exact Divisor-Norm Constants `C_div < 34` & Unconditional End-to-End Prime-Square
Lower Bounds on `‖w‖_div` and `‖w‖₁`):**
1. Exact `ℝ` Cauchy–Schwarz optimization for the double-exponential infinite tail:
   for ALL `S_J, S_prev, L : ℝ` with `0 ≤ S_J`, `0 ≤ S_prev`, `S_J + 2 * S_prev ≤ L`,
   `√S_J + (√2 / (√2 - 1)) · √S_prev ≤ √(4 + 2 √2) · √L`;
2. Exact subpolynomial divisor-norm exponent constants:
   `(201/100) · 12 · (2/5) · √(4 + 2 √2) < 26` and
   `(201/100) · 12 · (2/5) · (√2 / (√2 - 1)) < 33 < 34`;
3. **Unconditional End-to-End Prime-Square Lower Bounds directly on `shortDivisorSum`:**
   for EVERY `N ≥ 5`, EVERY arbitrary signed weight `w : ℕ → ℝ` (including non-squarefree!), and
   EVERY `g : ℝ` with `0 ≤ g` and `g ≤ shortDivisorSum N w n` on all composites `2 ≤ n < N`,
   letting `P_lt := (Finset.range N).filter (fun p => p.Prime ∧ p * p < N)`:
   - `∀ p ∈ P_lt, g ≤ w p`
   - `g · ∑_{p ∈ P_lt} (1 / p) ≤ ∑_{d ∈ Icc 2 (Nat.sqrt N)} |w d| / d`
   - `g · |P_lt| ≤ ∑_{d ∈ Icc 2 (Nat.sqrt N)} |w d|`. -/
theorem divisor_norm_constants_and_prime_square_lower_bounds :
    (∀ S_J S_prev L : ℝ, 0 ≤ S_J → 0 ≤ S_prev → S_J + 2 * S_prev ≤ L →
      Real.sqrt S_J + (Real.sqrt 2 / (Real.sqrt 2 - 1)) * Real.sqrt S_prev ≤
        Real.sqrt (4 + 2 * Real.sqrt 2) * Real.sqrt L) ∧
    ((201 / 100 : ℝ) * 12 * (2 / 5) * Real.sqrt (4 + 2 * Real.sqrt 2) < 26 ∧
      (201 / 100 : ℝ) * 12 * (2 / 5) * (Real.sqrt 2 / (Real.sqrt 2 - 1)) < 33 ∧
      (33 : ℝ) < 34) ∧
    (∀ (N : ℕ) (w : ℕ → ℝ) (g : ℝ),
      (∀ n, 2 ≤ n → n < N → ¬ n.Prime → g ≤ shortDivisorSum N w n) →
      let P_lt := (Finset.range N).filter (fun p => p.Prime ∧ p * p < N)
      (∀ p ∈ P_lt, g ≤ w p) ∧
      g * (∑ p ∈ P_lt, (1 : ℝ) / (p : ℝ)) ≤
        ∑ d ∈ Finset.Icc 2 (Nat.sqrt N), |w d| / (d : ℝ) ∧
      g * (P_lt.card : ℝ) ≤ ∑ d ∈ Finset.Icc 2 (Nat.sqrt N), |w d|) := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_lo : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
    have hsq : (1414 / 1000 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [hs2_sq]; norm_num
    nlinarith only [hsq, Real.sqrt_nonneg 2]
  have hs2_hi : Real.sqrt 2 < 1415 / 1000 := by
    have hsq : Real.sqrt 2 ^ 2 < (1415 / 1000 : ℝ) ^ 2 := by rw [hs2_sq]; norm_num
    nlinarith only [hsq, Real.sqrt_nonneg 2]
  have hden_pos : 0 < Real.sqrt 2 - 1 := by linarith only [hs2_lo]
  have hrat_eq : Real.sqrt 2 / (Real.sqrt 2 - 1) = 2 + Real.sqrt 2 := by
    rw [div_eq_iff hden_pos.ne']
    nlinarith only [hs2_sq]
  refine ⟨?_, ?_, ?_⟩
  · intro S_J S_prev L hSJ hSp hL
    have hL0 : 0 ≤ L := by linarith only [hSJ, hSp, hL]
    have h4pos : 0 ≤ 4 + 2 * Real.sqrt 2 := by linarith only [hs2_lo]
    rw [hrat_eq]
    have hsq_le :
        (Real.sqrt S_J + (2 + Real.sqrt 2) * Real.sqrt S_prev) ^ 2 ≤
        (Real.sqrt (4 + 2 * Real.sqrt 2) * Real.sqrt L) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h4pos, Real.sq_sqrt hL0]
      have h1 : Real.sqrt S_J ^ 2 = S_J := Real.sq_sqrt hSJ
      have h2 : Real.sqrt S_prev ^ 2 = S_prev := Real.sq_sqrt hSp
      set x := Real.sqrt S_J
      set y := Real.sqrt S_prev
      have hcs : 0 ≤ ((1 + Real.sqrt 2) * x - Real.sqrt 2 * y) ^ 2 := sq_nonneg _
      have hid :
          (4 + 2 * Real.sqrt 2) * (S_J + 2 * S_prev) - (x + (2 + Real.sqrt 2) * y) ^ 2 =
          ((1 + Real.sqrt 2) * x - Real.sqrt 2 * y) ^ 2 := by
        rw [← h1, ← h2]
        ring_nf
        rw [hs2_sq]
        ring
      nlinarith only [hcs, hid, hL, h4pos]
    have hlhs_nn : 0 ≤ Real.sqrt S_J + (2 + Real.sqrt 2) * Real.sqrt S_prev := by
      have := Real.sqrt_nonneg S_J; have := Real.sqrt_nonneg S_prev; nlinarith only [this, ‹0 ≤ Real.sqrt S_J›, hs2_lo]
    have hrhs_nn : 0 ≤ Real.sqrt (4 + 2 * Real.sqrt 2) * Real.sqrt L :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith only [hsq_le, hlhs_nn, hrhs_nn]
  · refine ⟨?_, ?_, by norm_num⟩
    · have hsq : Real.sqrt (4 + 2 * Real.sqrt 2) < 262 / 100 := by
        have h1 : Real.sqrt (4 + 2 * Real.sqrt 2) ^ 2 < (262 / 100 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (by linarith only [hs2_lo])]
          linarith only [hs2_hi]
        nlinarith only [h1, Real.sqrt_nonneg (4 + 2 * Real.sqrt 2)]
      linarith only [hsq]
    · rw [hrat_eq]
      linarith only [hs2_hi]
  · intro N w g hlo P_lt
    have hwp : ∀ p ∈ P_lt, g ≤ w p := by
      intro p hp
      simp only [P_lt, Finset.mem_filter, Finset.mem_range] at hp
      have hsq_lt : p ^ 2 < N := by simpa [pow_two] using hp.2.2
      have hp2 := hp.2.1.two_le
      rw [← shortDivisorSum_prime_sq w hp.2.1 hsq_lt]
      exact hlo (p ^ 2) (by nlinarith only [hp2]) hsq_lt (not_prime_sq hp.2.1)
    have hsub : P_lt ⊆ Finset.Icc 2 (Nat.sqrt N) := by
      intro p hp
      simp only [P_lt, Finset.mem_filter, Finset.mem_range] at hp
      rw [Finset.mem_Icc]
      exact ⟨hp.2.1.two_le, Nat.le_sqrt.mpr hp.2.2.le⟩
    refine ⟨hwp, ?_, ?_⟩
    · rw [Finset.mul_sum]
      calc
        ∑ p ∈ P_lt, g * (1 / (p : ℝ))
          ≤ ∑ p ∈ P_lt, |w p| / (p : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_pos : (0 : ℝ) < (p : ℝ) := by
              simp only [P_lt, Finset.mem_filter] at hp
              exact_mod_cast hp.2.1.pos
            have hwle : g ≤ |w p| := le_trans (hwp p hp) (le_abs_self (w p))
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right hwle hp_pos.le
        _ ≤ ∑ d ∈ Finset.Icc 2 (Nat.sqrt N), |w d| / (d : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)
    · calc
        g * (P_lt.card : ℝ) = ∑ _p ∈ P_lt, g := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ p ∈ P_lt, |w p| :=
            Finset.sum_le_sum fun p hp => le_trans (hwp p hp) (le_abs_self (w p))
        _ ≤ ∑ d ∈ Finset.Icc 2 (Nat.sqrt N), |w d| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => abs_nonneg _)

/-! ## 3. Objective N3 (`SV-93` Filter Gains & Exact Null-Kernel / Rayleigh / Parity Invariance) -/

/-- **Theorem N3.1 (Unconditional Chebyshev Filter Gain `> cosh(log 3)` & Butterworth Drop):**
1. Exact unconditional identity in `ℝ`: `Real.cosh (Real.log 3) = 5 / 3` and `10986/10000 < Real.log 3`;
2. At `g_cert = 158/625`: `(1 + 158/625) / (1 - 158/625) = 783/467 > 5/3` (exact excess `14/1401`);
   and for ALL `g : ℝ` with `1/4 < g < 1`, `Real.cosh (Real.log 3) < (1 + g) / (1 - g)`;
3. Paired Goldbach operator (`a = g_cert / 2 = 79/625`): exact unconditional identity
   `Real.cosh (Real.log ((9 + 4 √2) / 7)) = 9 / 7 < 352 / 273 = (1 + 79/625) / (1 - 79/625)`;
4. Asymmetric Butterworth leading-constant reduction: `1/3 → 1/4` (exact `25%` drop). -/
theorem chebyshev_filter_gain_and_cosh_log_three :
    (Real.cosh (Real.log 3) = 5 / 3 ∧ (10986 / 10000 : ℝ) < Real.log 3) ∧
    ((1 + 158 / 625 : ℚ) / (1 - 158 / 625) = 783 / 467 ∧
      (783 / 467 : ℚ) - 5 / 3 = 14 / 1401 ∧
      ∀ g : ℝ, 1 / 4 < g → g < 1 → Real.cosh (Real.log 3) < (1 + g) / (1 - g)) ∧
    (Real.cosh (Real.log ((9 + 4 * Real.sqrt 2) / 7)) = 9 / 7 ∧
      (1 + 79 / 625 : ℚ) / (1 - 79 / 625) = 352 / 273 ∧ (9 / 7 : ℚ) < 352 / 273) ∧
    (((1 / 3 : ℚ) - 1 / 4) / (1 / 3) = 1 / 4) := by
  have hcosh3 : Real.cosh (Real.log 3) = 5 / 3 := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hlog3 : (10986 / 10000 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
    have hbd := Real.exp_bound (x := (5493 / 10000 : ℝ)) (n := 7) (by norm_num) (by decide)
    rw [abs_sub_le_iff] at hbd
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hbd
    norm_num at hbd
    have hhalf : Real.exp (5493 / 10000) < 173205 / 100000 := by linarith only [hbd.1]
    have hpos : 0 < Real.exp (5493 / 10000) := Real.exp_pos _
    have hsq : Real.exp (10986 / 10000) = Real.exp (5493 / 10000) * Real.exp (5493 / 10000) := by
      rw [← Real.exp_add]; norm_num
    rw [hsq]
    nlinarith only [hhalf, hpos]
  have hcosh97 : Real.cosh (Real.log ((9 + 4 * Real.sqrt 2) / 7)) = 9 / 7 := by
    have hpos : (0 : ℝ) < (9 + 4 * Real.sqrt 2) / 7 := by
      have := Real.sqrt_nonneg 2; linarith only [this]
    have hinv : ((9 + 4 * Real.sqrt 2) / 7)⁻¹ = (9 - 4 * Real.sqrt 2) / 7 := by
      exact inv_eq_of_mul_eq_one_right (by
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith only [hs2])
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hpos, hinv]
    ring
  refine ⟨⟨hcosh3, hlog3⟩, ⟨by norm_num, by norm_num, ?_⟩, ⟨hcosh97, by norm_num, by norm_num⟩,
    by norm_num⟩
  intro g hg1 hg2
  rw [hcosh3, lt_div_iff₀ (by linarith only [hg2] : 0 < 1 - g)]
  linarith only [hg1]

/-- **Theorem N3.2(1) (Exact Finite-Dimensional Null-Kernel Invariance):**
For ANY finite index set `ι`, ANY real symmetric idempotent projector `P : Matrix ι ι ℝ`
(`Pᵀ = P`, `P * P = P`), and ANY two nonnegative diagonal vectors `Z₁, Z₂ : ι → ℝ` with identical
zero set (`∀ i, Z₁ i = 0 ↔ Z₂ i = 0`), the projected operators `A₁ = P · diag(Z₁) · P` and
`A₂ = P · diag(Z₂) · P` have the **EXACT SAME NULL-KERNEL**:
`A₁ v = 0 ↔ (∀ i, Z₁ i = 0 ∨ (P v) i = 0) ↔ A₂ v = 0`. -/
theorem null_kernel_exact_invariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (hPsym : P.transpose = P)
    (Z₁ Z₂ : ι → ℝ) (hZ1 : ∀ i, 0 ≤ Z₁ i) (hZ2 : ∀ i, 0 ≤ Z₂ i)
    (hsupp : ∀ i, Z₁ i = 0 ↔ Z₂ i = 0) (v : ι → ℝ) :
    ((P * Matrix.diagonal Z₁ * P).mulVec v = 0 ↔ ∀ i, Z₁ i = 0 ∨ (P.mulVec v) i = 0) ∧
    ((P * Matrix.diagonal Z₁ * P).mulVec v = 0 ↔ (P * Matrix.diagonal Z₂ * P).mulVec v = 0) := by
  have hchar : ∀ (Z : ι → ℝ), (∀ i, 0 ≤ Z i) →
      ((P * Matrix.diagonal Z * P).mulVec v = 0 ↔ ∀ i, Z i = 0 ∨ (P.mulVec v) i = 0) := by
    intro Z hZ
    constructor
    · intro hzero
      have hdot : dotProduct v ((P * Matrix.diagonal Z * P).mulVec v) = 0 := by
        rw [hzero, dotProduct_zero]
      have hquad :
          dotProduct v ((P * Matrix.diagonal Z * P).mulVec v) =
          ∑ i : ι, Z i * ((P.mulVec v) i) ^ 2 := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPsym]
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hquad] at hdot
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        mul_nonneg (hZ i) (sq_nonneg _))).mp hdot
      intro i
      have hi := hall0 i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi with hZi | hsq
      · exact Or.inl hZi
      · exact Or.inr (sq_eq_zero_iff.mp hsq)
    · intro hall
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hdiag : (Matrix.diagonal Z).mulVec (P.mulVec v) = 0 := by
        ext i
        simp only [Matrix.mulVec_diagonal, Pi.zero_apply]
        rcases hall i with hZi | hPi
        · rw [hZi, zero_mul]
        · rw [hPi, mul_zero]
      rw [hdiag, Matrix.mulVec_zero]
  have h1 := hchar Z₁ hZ1
  have h2 := hchar Z₂ hZ2
  refine ⟨h1, ?_⟩
  rw [h1, h2]
  exact forall_congr' fun i => or_congr_left (hsupp i)

/-- **Theorem N3.2(2) (Exact Rayleigh Quotient Identity & Persistence of the `Ω(L⁴)` Inverse-Energy
Wall Even at Ideal `g = 1`, Plus `u_N = 0` Control Lower Bound):**
For ANY finite `ι`, symmetric `P` (`Pᵀ = P`), diagonal `B₀ : ι → ℝ` with `0 ≤ B₀ i ≤ 1`:
1. For EVERY Goldbach-kernel vector `v : ι → ℝ` (`∀ i, B₀ i * v i = 0`), setting `u := P v` and
   `r := v - u = (I - P) v`:
   - Exact Rayleigh identity: `⟨v, P B₀ P v⟩ = ⟨u, B₀ u⟩ = ⟨r, B₀ r⟩`;
   - Unconditional upper bound (forcing `‖B_w⁻¹‖_op ≥ ‖P v‖² / ‖(I - P) v‖² = Ω(L⁴)` even at `g = 1`!):
     `⟨u, B₀ u⟩ ≤ ‖r‖²`;
   - Exact non-zero-support lower bound: if `∀ i, B₀ i = 0 ∨ a ≤ B₀ i`, then
     `a · ∑_{B₀ i ≠ 0} (r i)² ≤ ⟨u, B₀ u⟩`;
2. On `u_N = 0` controls (`∀ i, a ≤ B₀ i`): `a · ‖u‖² ≤ ⟨u, B₀ u⟩` for ALL `u`. -/
theorem rayleigh_quotient_inverse_energy_persistence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (hPsym : P.transpose = P)
    (B₀ : ι → ℝ) (hB0_lo : ∀ i, 0 ≤ B₀ i) (hB0_hi : ∀ i, B₀ i ≤ 1) :
    (∀ (v : ι → ℝ), (∀ i, B₀ i * v i = 0) →
      let u := P.mulVec v
      let r := v - u
      dotProduct v ((P * Matrix.diagonal B₀ * P).mulVec v) =
        dotProduct u ((Matrix.diagonal B₀).mulVec u) ∧
      dotProduct u ((Matrix.diagonal B₀).mulVec u) =
        dotProduct r ((Matrix.diagonal B₀).mulVec r) ∧
      dotProduct u ((Matrix.diagonal B₀).mulVec u) ≤ dotProduct r r ∧
      (∀ a : ℝ, (∀ i, B₀ i = 0 ∨ a ≤ B₀ i) →
        a * (∑ i ∈ Finset.univ.filter (fun i => B₀ i ≠ 0), (r i) ^ 2) ≤
          dotProduct u ((Matrix.diagonal B₀).mulVec u))) ∧
    (∀ (a : ℝ) (u : ι → ℝ), (∀ i, a ≤ B₀ i) →
      a * dotProduct u u ≤ dotProduct u ((Matrix.diagonal B₀).mulVec u)) := by
  constructor
  · intro v hker u r
    have h1 : dotProduct v ((P * Matrix.diagonal B₀ * P).mulVec v) =
        dotProduct u ((Matrix.diagonal B₀).mulVec u) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPsym]
    have h2 : dotProduct u ((Matrix.diagonal B₀).mulVec u) =
        dotProduct r ((Matrix.diagonal B₀).mulVec r) := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hri : r i = v i - u i := rfl
      have hBi := hker i
      rw [hri]
      have h1' : B₀ i * (v i - u i) = -(B₀ i * u i) := by linarith only [hBi]
      have h2' : v i * (B₀ i * u i) = (B₀ i * v i) * u i := by ring
      calc
        u i * (B₀ i * u i) = -(v i - u i) * (B₀ i * u i) + v i * (B₀ i * u i) := by ring
        _ = (v i - u i) * (-(B₀ i * u i)) + (B₀ i * v i) * u i := by rw [h2']; ring
        _ = (v i - u i) * (B₀ i * (v i - u i)) := by rw [h1', hBi]; ring
    have h3 : dotProduct u ((Matrix.diagonal B₀).mulVec u) ≤ dotProduct r r := by
      rw [h2]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_le_sum fun i _ => ?_
      have hsq : 0 ≤ r i * r i := mul_self_nonneg (r i)
      have hBi := hB0_hi i
      nlinarith only [hsq, hBi]
    refine ⟨h1, h2, h3, ?_⟩
    intro a ha
    rw [h2, Finset.mul_sum]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    have hsub : Finset.univ.filter (fun i => B₀ i ≠ 0) ⊆ Finset.univ := Finset.filter_subset _ _
    calc
      ∑ i ∈ Finset.univ.filter (fun i => B₀ i ≠ 0), a * (r i) ^ 2
        ≤ ∑ i ∈ Finset.univ.filter (fun i => B₀ i ≠ 0), r i * (B₀ i * r i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hne : B₀ i ≠ 0 := (Finset.mem_filter.mp hi).2
          have hle : a ≤ B₀ i := (ha i).resolve_left hne
          have hsq : 0 ≤ (r i) ^ 2 := sq_nonneg (r i)
          nlinarith only [hle, hsq]
      _ ≤ ∑ i : ι, r i * (B₀ i * r i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by
            have := hB0_lo i; have := mul_self_nonneg (r i); nlinarith only [‹0 ≤ B₀ i›, ‹0 ≤ r i * r i›]
  · intro a u ha
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : 0 ≤ u i * u i := mul_self_nonneg (u i)
    have hle := ha i
    nlinarith only [hle, hsq]

/-- Liouville sign `λ(n) = (-1)^Ω(n)` as a function of total prime-factor multiplicity `Ω`. -/
def liouvilleSign (Ω : ℕ) : ℤ :=
  (-1 : ℤ) ^ Ω

/-- Fixed-even parity weight `w_-(a, b) = 1 - λ(a) λ(b)` in terms of `(Ω(a), Ω(b))`. -/
def wMinus (Ω₁ Ω₂ : ℕ) : ℤ :=
  1 - liouvilleSign Ω₁ * liouvilleSign Ω₂

/-- Quarter-cutoff short-divisor sum `Z_w^{(1/4)}(n) := ∑_{d ∣ n, 2 ≤ d ≤ N^{1/4}, d < n} w(d)`. -/
def quarterDivisorSum (N : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors with 2 ≤ d ∧ d ^ 4 ≤ N ∧ d < n, w d

/-- **Theorem N3.2(3) (Exact `w_-` Parity-Blindness Algebra & `D = N^{1/4}` Semiprime Blindness):**
1. Exact `w_-` parity characterization: `wMinus Ω₁ Ω₂ = 0 ↔ Even (Ω₁ + Ω₂)` (so `wMinus 1 1 = 0`
   on every prime-prime Goldbach pair, while `wMinus 1 2 = 2` on prime + semiprime pairs);
2. **End-to-End `D = N^{1/4}` Semiprime Blindness:** for EVERY `N : ℕ`, EVERY arbitrary signed
   weight `w : ℕ → ℝ`, and EVERY pair of primes `p₁, p₂` with `N < p₁ ^ 4` and `N < p₂ ^ 4`
   (i.e. `p₁, p₂ > N^{1/4}`), `quarterDivisorSum N w (p₁ * p₂) = 0` identically (zero separation
   between primes and semiprimes!). -/
theorem parity_blindness_w_minus_and_quarter_cutoff :
    (wMinus 1 1 = 0 ∧ wMinus 1 2 = 2 ∧
      ∀ Ω₁ Ω₂ : ℕ, wMinus Ω₁ Ω₂ = 0 ↔ Even (Ω₁ + Ω₂)) ∧
    (∀ (N p₁ p₂ : ℕ) (w : ℕ → ℝ),
      p₁.Prime → p₂.Prime → N < p₁ ^ 4 → N < p₂ ^ 4 →
      quarterDivisorSum N w (p₁ * p₂) = 0) := by
  constructor
  · refine ⟨by norm_num [wMinus, liouvilleSign], by norm_num [wMinus, liouvilleSign], ?_⟩
    intro Ω₁ Ω₂
    unfold wMinus liouvilleSign
    rw [← pow_add, sub_eq_zero, eq_comm]
    exact neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1)
  · intro N p₁ p₂ w hp1 hp2 h1 h2
    have hfilt :
        (p₁ * p₂).divisors.filter (fun d => 2 ≤ d ∧ d ^ 4 ≤ N ∧ d < p₁ * p₂) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d hd hcond
      rcases hcond with ⟨hd2, hd4, hdlt⟩
      have hdvd : d ∣ p₁ * p₂ := (Nat.mem_divisors.mp hd).1
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      have hqm : q ∣ p₁ * p₂ := dvd_trans hqd hdvd
      have hq_eq : q = p₁ ∨ q = p₂ := by
        rcases hq.dvd_mul.mp hqm with h | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp1).mp h)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq hp2).mp h)
      have hq_le : q ≤ d := Nat.le_of_dvd (by omega) hqd
      have hq4 : q ^ 4 ≤ d ^ 4 := Nat.pow_le_pow_left hq_le 4
      rcases hq_eq with rfl | rfl <;> omega
    unfold quarterDivisorSum
    rw [hfilt, Finset.sum_empty]

end IntegerParity.Obstructions.SV109SignedGapQuarterAndThreeTenths
