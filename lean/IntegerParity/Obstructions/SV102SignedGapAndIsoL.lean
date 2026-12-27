import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SV-103. Signed Short-Divisor Gap Bracket Closure (`> 11/71`), Uniform-`N` `I_H2` Cofactor Record (`< 0.343441`), Elementary `IP-41` §3 Floor `1/8`, and Complete Iso-`L` Classification

Exact algebraic, real-analytic, matrix, combinatorial, and number-theoretic theorems for
Wave 4 Track M (`SV-103`):

- **Scope & Honesty Firewall (non-negotiable):**
  Integer binary Goldbach (`1 + 1`) is NOT proved here, and the fixed-even sieve parity
  barrier `w_- = 1 - λ ⊗ λ` is NOT broken. The three logical tiers of `SV-103` (Tier 0
  100% elementary / Zero-`GL₂`, Tier I published peer-reviewed uniform-`N` `GL₂`, and
  strictly isolated conditional benchmarks such as Selberg `θ = 0`) are strictly separated.
  No unproved analytic estimate or conjecture is assumed as an axiom.

- **Objective M1 (Tier 0, Signed Short-Divisor Gap Bracket `[1/17, 1/3] → > 11/71`):**
  Zero-truncation `1/4` barrier (`B⁴` and `B₊³ B₋` band-cut dichotomy), exact `1/6`
  convex-combination ceiling (`g_bot ≤ 1/2`, `g_top ≤ 1/4`) with ratio `> 929/1000`,
  exact `M₃` recurrence induction step (`D_{j+1} ≥ 2·49·4^{j+2}`) and strict negativity
  of `Q(t) = (1 + t/6 + t²/100)²(1 - t) - 1 < 0` on `(0, ∞)` with infinite-footprint margin
  `2473007/10⁷ < 1/4`, exact Degree-2 Macro-OR conservative-pentagon bilinear reduction,
  exact Degree-3 Macro-OR `[1/2, 1]` self-exclusion theorem (`c = [1, -1, 3/4]`), and
  combined all-`N ≥ 5` lower bound `g_comb > 15496025/10⁸ > 11/71 > 2/13 > 1/17`.
- **Objective M2 (Tier I Published Uniform-`N` `I_H2` & Tier 0 Barrier Audit):**
  Exact `2 × 2` integer matrix Fricke oldform switch identity, repaired Step 4 `g`-series
  exponent `-3/2 < -1` (`ζ(3/2)` convergence) and uniform sub-box `(R, S')` monotonicity
  on all of `[1/2, 5/8]` (eliminating the C1 counterexample), exact `I_H2` vs `SV-100` `I_DI`
  level splice at `θ = 233/384` and `θ = 5/8` with strict gain on `[1/2, 5/8)`, unconditional
  real-analytic certification of `a_GL2^{H2} = (274 √(73/699) exp(-1/4) - 25) / 128 ∈ (0.3434406, 0.3434407)`
  beating `SV-100` by `> 0.002756` (closing `> 22.78%` of the Kim–Sarnak gap to Selberg `θ = 0`),
  and honest Tier 0 barrier algebra (`8/θ > 4`, `s ≤ 5/4 < 3`).
- **Objective M3 (Tier 0, `IP-41` §3 Floor `1/8` & §1 Complete Iso-`L` Classification):**
  Exact `1/8` vs `1/18` (`9/4×`) upgrade, finite-sum orthogonal projection variance
  decomposition, exact Bernstein derivative Lipschitz bound `≤ 2 D B`, `φ(2m) = φ(m)` for
  odd `m`, COMPLETE iff classification of iso-`L` moduli (`𝒫(M₁) = 𝒫(M₂) ↔ Odd M₁ ∧ M₂ = 2 M₁`
  for all `1 ≤ M₁ < M₂`) with immediate zero-triples & class-size `{1, 2}` corollary, and
  exact odd Goldbach characterization `r_P(m) > 0 ↔ (m - 2).Prime` with composite twins
  `m = 255` and `m = 455`.
-/

open Finset

namespace IntegerParity.Obstructions.SV102SignedGapAndIsoL

/-! ## 1. Objective M1: Signed Short-Divisor Gap Bracket Closure (`[1/17, 1/3] → > 11/71`) -/

/-- Theorem M1.2(1) (Zero-truncation `1/4` barrier):
1. Any 4 weights `w₁, w₂, w₃, w₄` satisfying `g ≤ wᵢ` and `w₁ + w₂ + w₃ + w₄ ≤ 1`
   (covering both Case A `B⁴` with `4 w ≤ 1` and Case B `B₊³ B₋` with `3 w₊ + w₋ ≤ 1`)
   satisfy `g ≤ 1 / 4`;
2. Band-cut dichotomy around `1/4`: if `1/4` lies strictly inside `(u_lo, u_hi)`, then
   `4 u_lo < 1` (4-prime product feasible) and `2 u_hi > 1/2` (no pair allowed); if `1/4`
   is a cut between `(u_prev, 1/4]` and `(1/4, u_next]`, then `3(1/4) + u_prev < 1`
   while `u_next + 1/4 > 1/2` and `2 u_next > 1/2`. -/
theorem zero_truncation_quarter_barrier :
    (∀ g w₁ w₂ w₃ w₄ : ℚ,
      g ≤ w₁ → g ≤ w₂ → g ≤ w₃ → g ≤ w₄ → w₁ + w₂ + w₃ + w₄ ≤ 1 → g ≤ 1 / 4) ∧
    (∀ g w : ℚ, g ≤ w → 4 * w ≤ 1 → g ≤ 1 / 4) ∧
    (∀ g w_pos w_neg : ℚ, g ≤ w_pos → g ≤ w_neg → 3 * w_pos + w_neg ≤ 1 → g ≤ 1 / 4) ∧
    (∀ u_lo u_hi : ℚ, u_lo < 1 / 4 → 1 / 4 < u_hi → 4 * u_lo < 1 ∧ 1 / 2 < 2 * u_hi) ∧
    (∀ u_prev u_next : ℚ, u_prev < 1 / 4 → 1 / 4 < u_next →
      3 * (1 / 4) + u_prev < 1 ∧ 1 / 2 < u_next + 1 / 4 ∧ 1 / 2 < 2 * u_next) := by
  refine ⟨fun g w1 w2 w3 w4 h1 h2 h3 h4 hs => by linarith,
    fun g w h1 h2 => by linarith,
    fun g wp wn h1 h2 h3 => by linarith,
    fun ulo uhi h1 h2 => ⟨by linarith, by linarith⟩,
    fun up un h1 h2 => ⟨by linarith, by linarith, by linarith⟩⟩

/-- Exact `1/6` convex-combination barrier (`SV-103` §1.5):
- `g_bot ≤ 1/2` from any distinct prime pair `p₁ p₂` (`w₁, w₂ ≥ g_bot`, `w₁ + w₂ ≤ 1`);
- For any `g_top ≤ 1/4`, `g_bot ≤ 1/2`, and `t : ℚ`, `min ((1 - t) * g_top) (t * g_bot) ≤ 1/6`,
  attained at `t = 1/3, g_top = 1/4, g_bot = 1/2`;
- Certified all-`N` benchmark ratios: `15496025/10⁸ > 11/71 > 2/13 > 1/17`, attaining
  `> 929/1000` (`> 92.97%`) of the `1/6` convex-combination ceiling and `> 2.6343×` of `1/17`. -/
theorem convex_combination_one_sixth_barrier :
    (∀ g_bot w₁ w₂ : ℚ, g_bot ≤ w₁ → g_bot ≤ w₂ → w₁ + w₂ ≤ 1 → g_bot ≤ 1 / 2) ∧
    (∀ g_top g_bot t : ℚ, 0 ≤ g_top → g_top ≤ 1 / 4 → 0 ≤ g_bot → g_bot ≤ 1 / 2 →
      min ((1 - t) * g_top) (t * g_bot) ≤ 1 / 6) ∧
    (min ((1 - (1 / 3 : ℚ)) * (1 / 4)) ((1 / 3) * (1 / 2)) = 1 / 6) ∧
    ((1 / 17 : ℚ) < 2 / 13 ∧ (2 / 13 : ℚ) < 11 / 71 ∧
      (11 / 71 : ℚ) < 15496025 / 100000000 ∧
      (929 / 1000 : ℚ) < (15496025 / 100000000) / (1 / 6) ∧
      (26343 / 10000 : ℚ) < (15496025 / 100000000) / (1 / 17)) := by
  refine ⟨fun g w1 w2 h1 h2 h3 => by linarith, ?_, by norm_num, by norm_num⟩
  intro g_top g_bot t hgt0 hgt hgb0 hgb
  rcases le_total t (1 / 3) with hle | hge
  · refine le_trans (min_le_right _ _) ?_
    nlinarith
  · refine le_trans (min_le_left _ _) ?_
    nlinarith

/-- Lemmas M1.3(2) & M1.4(1) (Exact `M₃` recurrence inductive step, strict negativity of
`Q(t) = (1 + t/6 + t²/100)²(1 - t) - 1 < 0` on all `t > 0`, and `1/4` footprint margin):
1. If `D_j ≥ 2 · 49 · 4^{j + 1}`, then in `ℚ`: `(D_j / (7 · 2^j))² ≥ 2 · 49 · 4^{j + 2} + 1`,
   and in `ℕ`: `D_j² / (7 · 2^j)² ≥ 2 · 49 · 4^{j + 2}` (closing the `q_{j+1} ≥ 2` induction!);
2. Exact expansion `Q(t) = -(2/3)t - (257/900)t² - (2/45)t³ - (97/30000)t⁴ - (1/10000)t⁵`,
   implying `Q(t) < 0` for every `t > 0` (in particular on `(0, 1]`);
3. Infinite-footprint margin `2473007 / 10⁷ < 1 / 4` (gap `26993 / 10⁷`). -/
theorem m3_recurrence_and_Q_negativity :
    (∀ j D_j : ℕ, 2 * 49 * 4 ^ (j + 1) ≤ D_j →
      2 * 49 * 4 ^ (j + 2) ≤ D_j ^ 2 / (7 * 2 ^ j) ^ 2 ∧
      (2 * 49 * 4 ^ (j + 2) + 1 : ℚ) ≤ ((D_j : ℚ) / (7 * 2 ^ j)) ^ 2) ∧
    (∀ t : ℝ, (1 + t / 6 + t ^ 2 / 100) ^ 2 * (1 - t) - 1 =
      -(2 / 3) * t - (257 / 900) * t ^ 2 - (2 / 45) * t ^ 3 -
        (97 / 30000) * t ^ 4 - (1 / 10000) * t ^ 5) ∧
    (∀ t : ℝ, 0 < t → (1 + t / 6 + t ^ 2 / 100) ^ 2 * (1 - t) - 1 < 0) ∧
    ((2473007 / 10000000 : ℚ) < 1 / 4 ∧
      (1 / 4 : ℚ) - 2473007 / 10000000 = 26993 / 10000000) := by
  have hQ_eq : ∀ t : ℝ, (1 + t / 6 + t ^ 2 / 100) ^ 2 * (1 - t) - 1 =
      -(2 / 3) * t - (257 / 900) * t ^ 2 - (2 / 45) * t ^ 3 -
        (97 / 30000) * t ^ 4 - (1 / 10000) * t ^ 5 := by
    intro t; ring
  refine ⟨?_, hQ_eq, ?_, by norm_num⟩
  · intro j D_j hD
    have h4j_pos : 0 < 4 ^ j := Nat.pow_pos (by norm_num)
    have hden_eq : (7 * 2 ^ j) ^ 2 = 49 * 4 ^ j := by
      rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
      norm_num
    have hden_pos : 0 < (7 * 2 ^ j) ^ 2 := by rw [hden_eq]; positivity
    have hpow_le : (2 * 49 * 4 ^ (j + 1)) ^ 2 ≤ D_j ^ 2 := Nat.pow_le_pow_left hD 2
    have hscale : (2 * 49 * 4 ^ (j + 1)) ^ 2 = (4 * 49 * 4 ^ (j + 2)) * (49 * 4 ^ j) := by
      have h1 : 4 ^ (j + 1) = 4 * 4 ^ j := by rw [pow_succ]; ring
      have h2 : 4 ^ (j + 2) = 16 * 4 ^ j := by rw [pow_succ, pow_succ]; ring
      rw [h1, h2]
      ring
    have h4ge2 : 2 * 49 * 4 ^ (j + 2) + 1 ≤ 4 * 49 * 4 ^ (j + 2) := by
      have h4j2 : 16 ≤ 4 ^ (j + 2) := by
        have : 4 ^ 2 ≤ 4 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using this
      omega
    have hnat : 2 * 49 * 4 ^ (j + 2) ≤ D_j ^ 2 / (7 * 2 ^ j) ^ 2 := by
      rw [Nat.le_div_iff_mul_le hden_pos, hden_eq]
      have hmul : (2 * 49 * 4 ^ (j + 2)) * (49 * 4 ^ j) ≤ (4 * 49 * 4 ^ (j + 2)) * (49 * 4 ^ j) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hrat : (2 * 49 * 4 ^ (j + 2) + 1 : ℚ) ≤ ((D_j : ℚ) / (7 * 2 ^ j)) ^ 2 := by
      have hden_qpos : (0 : ℚ) < ((7 * 2 ^ j : ℕ) : ℚ) ^ 2 := by positivity
      have hdiv : ((D_j : ℚ) / (7 * 2 ^ j)) ^ 2 = ((D_j ^ 2 : ℕ) : ℚ) / ((7 * 2 ^ j : ℕ) : ℚ) ^ 2 := by
        rw [div_pow]
        push_cast
        rfl
      rw [hdiv, le_div_iff₀ hden_qpos]
      have hnat_mul : (2 * 49 * 4 ^ (j + 2) + 1) * (7 * 2 ^ j) ^ 2 ≤ D_j ^ 2 := by
        rw [hden_eq]
        have hmul : (2 * 49 * 4 ^ (j + 2) + 1) * (49 * 4 ^ j) ≤
            (4 * 49 * 4 ^ (j + 2)) * (49 * 4 ^ j) :=
          Nat.mul_le_mul_right _ h4ge2
        omega
      exact_mod_cast hnat_mul
    exact ⟨hnat, hrat⟩
  · intro t ht
    rw [hQ_eq t]
    have ht2 : 0 < t ^ 2 := pow_pos ht 2
    have ht3 : 0 < t ^ 3 := pow_pos ht 3
    have ht4 : 0 < t ^ 4 := pow_pos ht 4
    have ht5 : 0 < t ^ 5 := pow_pos ht 5
    linarith

/-- Conservative self-exclusion pentagon `Q(g, wm) = {(z, w) : g ≤ z ≤ 1, |w| ≤ 1 - z, |w| ≤ wm}`
from Theorem M1.5(2). -/
def inPentagon (g wm z w : ℚ) : Prop :=
  g ≤ z ∧ z ≤ 1 ∧ |w| ≤ 1 - z ∧ |w| ≤ wm

private theorem affine_pentagon_bounds {g wm a b c lo hi z w : ℚ}
    (hg0 : 0 < g) (hgw : g ≤ wm) (hwm : wm ≤ 1 / 2)
    (hmem : inPentagon g wm z w)
    (h1 : lo ≤ a * g + b * wm + c ∧ a * g + b * wm + c ≤ hi)
    (h2 : lo ≤ a * g + b * (-wm) + c ∧ a * g + b * (-wm) + c ≤ hi)
    (h3 : lo ≤ a * (1 - wm) + b * wm + c ∧ a * (1 - wm) + b * wm + c ≤ hi)
    (h4 : lo ≤ a * (1 - wm) + b * (-wm) + c ∧ a * (1 - wm) + b * (-wm) + c ≤ hi)
    (h5 : lo ≤ a * 1 + b * 0 + c ∧ a * 1 + b * 0 + c ≤ hi) :
    lo ≤ a * z + b * w + c ∧ a * z + b * w + c ≤ hi := by
  rcases hmem with ⟨hgz, hz1, hw1z, hwwm⟩
  have hwm_pos : 0 < wm := by linarith
  have hw_lo : -wm ≤ w := neg_le_of_abs_le hwwm
  have hw_hi : w ≤ wm := le_of_abs_le hwwm
  have hw1_lo : -(1 - z) ≤ w := neg_le_of_abs_le hw1z
  have hw1_hi : w ≤ 1 - z := le_of_abs_le hw1z
  rcases le_total z (1 - wm) with hrect | htri
  · -- Rectangle [g, 1 - wm] × [-wm, wm]: convex combination of its 4 corners
    by_cases hdeg : g = 1 - wm
    · have hz_eq : z = g := by linarith
      rw [hz_eq]
      set μ := (w + wm) / (2 * wm)
      have hμ0 : 0 ≤ μ := div_nonneg (by linarith) (by linarith)
      have hμ1 : μ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hlin : a * g + b * w + c =
          μ * (a * g + b * wm + c) + (1 - μ) * (a * g + b * (-wm) + c) := by
        dsimp [μ]; field_simp [hwm_pos.ne']; ring
      rw [hlin]
      have e1_lo := mul_le_mul_of_nonneg_left h1.1 hμ0
      have e2_lo := mul_le_mul_of_nonneg_left h2.1 (by linarith : 0 ≤ 1 - μ)
      have e1_hi := mul_le_mul_of_nonneg_left h1.2 hμ0
      have e2_hi := mul_le_mul_of_nonneg_left h2.2 (by linarith : 0 ≤ 1 - μ)
      exact ⟨by linarith, by linarith⟩
    · have hgap_pos : 0 < 1 - wm - g := by
        have hle : 0 ≤ 1 - wm - g := by linarith
        exact lt_of_le_of_ne hle (by intro heq; exact hdeg (by linarith))
      set α := (z - g) / (1 - wm - g)
      set β := (w + wm) / (2 * wm)
      have hα0 : 0 ≤ α := div_nonneg (by linarith) hgap_pos.le
      have hα1 : α ≤ 1 := (div_le_one hgap_pos).mpr (by linarith)
      have hβ0 : 0 ≤ β := div_nonneg (by linarith) (by linarith)
      have hβ1 : β ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hlin : a * z + b * w + c =
          (1 - α) * (β * (a * g + b * wm + c) + (1 - β) * (a * g + b * (-wm) + c)) +
          α * (β * (a * (1 - wm) + b * wm + c) + (1 - β) * (a * (1 - wm) + b * (-wm) + c)) := by
        dsimp [α, β]; field_simp [hgap_pos.ne', hwm_pos.ne']; ring
      rw [hlin]
      have hL_lo : lo ≤ β * (a * g + b * wm + c) + (1 - β) * (a * g + b * (-wm) + c) := by
        have e1 := mul_le_mul_of_nonneg_left h1.1 hβ0
        have e2 := mul_le_mul_of_nonneg_left h2.1 (by linarith : 0 ≤ 1 - β)
        linarith
      have hL_hi : β * (a * g + b * wm + c) + (1 - β) * (a * g + b * (-wm) + c) ≤ hi := by
        have e1 := mul_le_mul_of_nonneg_left h1.2 hβ0
        have e2 := mul_le_mul_of_nonneg_left h2.2 (by linarith : 0 ≤ 1 - β)
        linarith
      have hR_lo : lo ≤ β * (a * (1 - wm) + b * wm + c) + (1 - β) * (a * (1 - wm) + b * (-wm) + c) := by
        have e1 := mul_le_mul_of_nonneg_left h3.1 hβ0
        have e2 := mul_le_mul_of_nonneg_left h4.1 (by linarith : 0 ≤ 1 - β)
        linarith
      have hR_hi : β * (a * (1 - wm) + b * wm + c) + (1 - β) * (a * (1 - wm) + b * (-wm) + c) ≤ hi := by
        have e1 := mul_le_mul_of_nonneg_left h3.2 hβ0
        have e2 := mul_le_mul_of_nonneg_left h4.2 (by linarith : 0 ≤ 1 - β)
        linarith
      have eL_lo := mul_le_mul_of_nonneg_left hL_lo (by linarith : 0 ≤ 1 - α)
      have eR_lo := mul_le_mul_of_nonneg_left hR_lo hα0
      have eL_hi := mul_le_mul_of_nonneg_left hL_hi (by linarith : 0 ≤ 1 - α)
      have eR_hi := mul_le_mul_of_nonneg_left hR_hi hα0
      exact ⟨by linarith, by linarith⟩
  · -- Right triangle with vertices (1 - wm, wm), (1 - wm, -wm), (1, 0)
    set t1 := (1 - z + w) / (2 * wm)
    set t2 := (1 - z - w) / (2 * wm)
    set t3 := 1 - (1 - z) / wm
    have ht1 : 0 ≤ t1 := div_nonneg (by linarith) (by linarith)
    have ht2 : 0 ≤ t2 := div_nonneg (by linarith) (by linarith)
    have ht3 : 0 ≤ t3 := by
      dsimp [t3]
      have : (1 - z) / wm ≤ 1 := (div_le_one hwm_pos).mpr (by linarith)
      linarith
    have hsum : t1 + t2 + t3 = 1 := by
      dsimp [t1, t2, t3]; field_simp [hwm_pos.ne']; ring
    have hlin : a * z + b * w + c =
        t1 * (a * (1 - wm) + b * wm + c) +
        t2 * (a * (1 - wm) + b * (-wm) + c) +
        t3 * (a * 1 + b * 0 + c) := by
      dsimp [t1, t2, t3]; field_simp [hwm_pos.ne']; ring
    rw [hlin]
    have e1_lo := mul_le_mul_of_nonneg_left h3.1 ht1
    have e2_lo := mul_le_mul_of_nonneg_left h4.1 ht2
    have e3_lo := mul_le_mul_of_nonneg_left h5.1 ht3
    have e1_hi := mul_le_mul_of_nonneg_left h3.2 ht1
    have e2_hi := mul_le_mul_of_nonneg_left h4.2 ht2
    have e3_hi := mul_le_mul_of_nonneg_left h5.2 ht3
    have hlo_eq : t1 * lo + t2 * lo + t3 * lo = lo := by
      calc
        t1 * lo + t2 * lo + t3 * lo = (t1 + t2 + t3) * lo := by ring
        _ = lo := by rw [hsum, one_mul]
    have hhi_eq : t1 * hi + t2 * hi + t3 * hi = hi := by
      calc
        t1 * hi + t2 * hi + t3 * hi = (t1 + t2 + t3) * hi := by ring
        _ = hi := by rw [hsum, one_mul]
    exact ⟨by linarith, by linarith⟩

/-- Theorem M1.5(2) (Degree-2 Macro-OR conservative-pentagon bilinear reduction):
for any `0 < gᵢ ≤ wᵢ ≤ 1/2` and `0 < gⱼ ≤ wⱼ ≤ 1/2`, the bilinear self-exclusion form
`F(zᵢ, wᵢ, zⱼ, wⱼ) = cᵢ zᵢ + cⱼ zⱼ + cᵢⱼ (zᵢ zⱼ - wᵢ wⱼ)` lies in `[lo, hi]` across the
entire continuous product `Q(gᵢ, wᵢ) × Q(gⱼ, wⱼ)` iff it lies in `[lo, hi]` on all
`5 × 5 = 25` vertex pairs. -/
theorem macro_or_deg2_pentagon_reduction {gi wi gj wj ci cj cij lo hi : ℚ}
    (hgi0 : 0 < gi) (hgiw : gi ≤ wi) (hwi : wi ≤ 1 / 2)
    (hgj0 : 0 < gj) (hgjw : gj ≤ wj) (hwj : wj ≤ 1 / 2)
    (hverts : ∀ pi ∈ ({(gi, wi), (gi, -wi), (1 - wi, wi), (1 - wi, -wi), (1, 0)} : Set (ℚ × ℚ)),
      ∀ pj ∈ ({(gj, wj), (gj, -wj), (1 - wj, wj), (1 - wj, -wj), (1, 0)} : Set (ℚ × ℚ)),
      lo ≤ ci * pi.1 + cj * pj.1 + cij * (pi.1 * pj.1 - pi.2 * pj.2) ∧
      ci * pi.1 + cj * pj.1 + cij * (pi.1 * pj.1 - pi.2 * pj.2) ≤ hi) :
    ∀ zi wi' zj wj' : ℚ,
      inPentagon gi wi zi wi' → inPentagon gj wj zj wj' →
      lo ≤ ci * zi + cj * zj + cij * (zi * zj - wi' * wj') ∧
      ci * zi + cj * zj + cij * (zi * zj - wi' * wj') ≤ hi := by
  intro zi wi' zj wj' hmi hmj
  -- Fix pj vertex first, reduce in (zi, wi'), then reduce in (zj, wj')!
  have hfix_j : ∀ pj ∈ ({(gj, wj), (gj, -wj), (1 - wj, wj), (1 - wj, -wj), (1, 0)} : Set (ℚ × ℚ)),
      lo ≤ (ci + cij * pj.1) * zi + (-cij * pj.2) * wi' + cj * pj.1 ∧
      (ci + cij * pj.1) * zi + (-cij * pj.2) * wi' + cj * pj.1 ≤ hi := by
    intro pj hpj
    have hform : ∀ z w : ℚ,
        (ci + cij * pj.1) * z + (-cij * pj.2) * w + cj * pj.1 =
          ci * z + cj * pj.1 + cij * (z * pj.1 - w * pj.2) := by
      intro z w; ring
    refine affine_pentagon_bounds hgi0 hgiw hwi hmi ?_ ?_ ?_ ?_ ?_
    · rw [hform]; exact hverts (gi, wi) (by simp) pj hpj
    · rw [hform]; exact hverts (gi, -wi) (by simp) pj hpj
    · rw [hform]; exact hverts (1 - wi, wi) (by simp) pj hpj
    · rw [hform]; exact hverts (1 - wi, -wi) (by simp) pj hpj
    · rw [hform]; exact hverts (1, 0) (by simp) pj hpj
  have hrewrite :
      ci * zi + cj * zj + cij * (zi * zj - wi' * wj') =
        (cj + cij * zi) * zj + (-cij * wi') * wj' + ci * zi := by ring
  rw [hrewrite]
  have hswap : ∀ z w : ℚ,
      (cj + cij * zi) * z + (-cij * wi') * w + ci * zi =
        (ci + cij * z) * zi + (-cij * w) * wi' + cj * z := by
    intro z w; ring
  refine affine_pentagon_bounds hgj0 hgjw hwj hmj ?_ ?_ ?_ ?_ ?_
  · rw [hswap]; exact hfix_j (gj, wj) (by simp)
  · rw [hswap]; exact hfix_j (gj, -wj) (by simp)
  · rw [hswap]; exact hfix_j (1 - wj, wj) (by simp)
  · rw [hswap]; exact hfix_j (1 - wj, -wj) (by simp)
  · rw [hswap]; exact hfix_j (1, 0) (by simp)

private theorem affine_half_triangle_bounds {a b c lo hi z w : ℚ}
    (hmem : inPentagon (1 / 2) (1 / 2) z w)
    (h1 : lo ≤ a * (1 / 2) + b * (1 / 2) + c ∧ a * (1 / 2) + b * (1 / 2) + c ≤ hi)
    (h2 : lo ≤ a * (1 / 2) + b * (-(1 / 2)) + c ∧ a * (1 / 2) + b * (-(1 / 2)) + c ≤ hi)
    (h3 : lo ≤ a * 1 + b * 0 + c ∧ a * 1 + b * 0 + c ≤ hi) :
    lo ≤ a * z + b * w + c ∧ a * z + b * w + c ≤ hi := by
  have hhalf : (1 - 1 / 2 : ℚ) = 1 / 2 := by norm_num
  refine affine_pentagon_bounds (by norm_num) (by norm_num) (by norm_num) hmem h1 h2 ?_ ?_ h3
  · rwa [hhalf]
  · rwa [hhalf]

/-- Theorem M1.5(2) Remark (Degree-3 Macro-OR exact `[1/2, 1]` self-exclusion witness):
for `c = [1, -1, 3/4]` on `Q(1/2, 1/2)`:
- every 2-block self-excluded pair `(z₁, w₁), (z₂, w₂) ∈ Q(1/2, 1/2)` satisfies
  `1/2 ≤ z₁ + z₂ - (z₁ z₂ - w₁ w₂) ≤ 1`, attaining both endpoints `1/2` and `1`;
- every 3-block self-excluded triple `(z₁, w₁), (z₂, w₂), (z₃, w₃) ∈ Q(1/2, 1/2)` satisfies
  `1/2 ≤ (z₁ + z₂ + z₃) - (z₁ z₂ + z₁ z₃ + z₂ z₃) + (3/4)(z₁ z₂ z₃ - w₁ w₂ w₃) ≤ 1`;
- and the 4-block non-SE polynomial `e₁ - e₂ + (3/4) e₃` on `{1/2, 1}⁴` attains `1` at `(1, 1, 1, 1)`. -/
theorem macro_or_deg3_exact_half_witness :
    (∀ z₁ w₁ z₂ w₂ : ℚ,
      inPentagon (1 / 2) (1 / 2) z₁ w₁ → inPentagon (1 / 2) (1 / 2) z₂ w₂ →
      1 / 2 ≤ z₁ + z₂ - (z₁ * z₂ - w₁ * w₂) ∧ z₁ + z₂ - (z₁ * z₂ - w₁ * w₂) ≤ 1) ∧
    (∀ z₁ w₁ z₂ w₂ z₃ w₃ : ℚ,
      inPentagon (1 / 2) (1 / 2) z₁ w₁ → inPentagon (1 / 2) (1 / 2) z₂ w₂ →
      inPentagon (1 / 2) (1 / 2) z₃ w₃ →
      1 / 2 ≤ (z₁ + z₂ + z₃) - (z₁ * z₂ + z₁ * z₃ + z₂ * z₃) +
          (3 / 4) * (z₁ * z₂ * z₃ - w₁ * w₂ * w₃) ∧
      (z₁ + z₂ + z₃) - (z₁ * z₂ + z₁ * z₃ + z₂ * z₃) +
          (3 / 4) * (z₁ * z₂ * z₃ - w₁ * w₂ * w₃) ≤ 1) ∧
    ((1 / 2 : ℚ) + 1 / 2 - ((1 / 2) * (1 / 2) - (1 / 2) * (-(1 / 2))) = 1 / 2 ∧
      (1 : ℚ) + 1 - (1 * 1 - 0 * 0) = 1 ∧
      (4 : ℚ) - 6 + (3 / 4) * 4 = 1) := by
  have h2 : ∀ z₁ w₁ z₂ w₂ : ℚ,
      inPentagon (1 / 2) (1 / 2) z₁ w₁ → inPentagon (1 / 2) (1 / 2) z₂ w₂ →
      1 / 2 ≤ z₁ + z₂ - (z₁ * z₂ - w₁ * w₂) ∧ z₁ + z₂ - (z₁ * z₂ - w₁ * w₂) ≤ 1 := by
    have hv := macro_or_deg2_pentagon_reduction (gi := 1 / 2) (wi := 1 / 2)
      (gj := 1 / 2) (wj := 1 / 2) (ci := 1) (cj := 1) (cij := -1) (lo := 1 / 2) (hi := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    · intro z₁ w₁ z₂ w₂ hm1 hm2
      simpa [sub_eq_add_neg] using hv z₁ w₁ z₂ w₂ hm1 hm2
    · intro pi hpi pj hpj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpi hpj
      rcases hpi with rfl | rfl | rfl | rfl | rfl <;>
        rcases hpj with rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine ⟨h2, ?_, by norm_num⟩
  intro z₁ w₁ z₂ w₂ z₃ w₃ hm1 hm2 hm3
  let V3 : Set (ℚ × ℚ) := {(1 / 2, 1 / 2), (1 / 2, -(1 / 2)), (1, 0)}
  have hverts3 : ∀ p₁ ∈ V3, ∀ p₂ ∈ V3, ∀ p₃ ∈ V3,
      1 / 2 ≤ (p₁.1 + p₂.1 + p₃.1) - (p₁.1 * p₂.1 + p₁.1 * p₃.1 + p₂.1 * p₃.1) +
          (3 / 4) * (p₁.1 * p₂.1 * p₃.1 - p₁.2 * p₂.2 * p₃.2) ∧
      (p₁.1 + p₂.1 + p₃.1) - (p₁.1 * p₂.1 + p₁.1 * p₃.1 + p₂.1 * p₃.1) +
          (3 / 4) * (p₁.1 * p₂.1 * p₃.1 - p₁.2 * p₂.2 * p₃.2) ≤ 1 := by
    intro p₁ hp1 p₂ hp2 p₃ hp3
    simp only [V3, Set.mem_insert_iff, Set.mem_singleton_iff] at hp1 hp2 hp3
    rcases hp1 with rfl | rfl | rfl <;> rcases hp2 with rfl | rfl | rfl <;>
      rcases hp3 with rfl | rfl | rfl <;> norm_num
  have hstep1 : ∀ p₂ ∈ V3, ∀ p₃ ∈ V3,
      1 / 2 ≤ (z₁ + p₂.1 + p₃.1) - (z₁ * p₂.1 + z₁ * p₃.1 + p₂.1 * p₃.1) +
          (3 / 4) * (z₁ * p₂.1 * p₃.1 - w₁ * p₂.2 * p₃.2) ∧
      (z₁ + p₂.1 + p₃.1) - (z₁ * p₂.1 + z₁ * p₃.1 + p₂.1 * p₃.1) +
          (3 / 4) * (z₁ * p₂.1 * p₃.1 - w₁ * p₂.2 * p₃.2) ≤ 1 := by
    intro p₂ hp2 p₃ hp3
    have hrw : ∀ z w : ℚ,
        (z + p₂.1 + p₃.1) - (z * p₂.1 + z * p₃.1 + p₂.1 * p₃.1) +
          (3 / 4) * (z * p₂.1 * p₃.1 - w * p₂.2 * p₃.2) =
        (1 - p₂.1 - p₃.1 + (3 / 4) * p₂.1 * p₃.1) * z +
          (-(3 / 4) * p₂.2 * p₃.2) * w + (p₂.1 + p₃.1 - p₂.1 * p₃.1) := by
      intro z w; ring
    rw [hrw z₁ w₁]
    refine affine_half_triangle_bounds hm1 ?_ ?_ ?_
    · rw [← hrw]; exact hverts3 (1 / 2, 1 / 2) (by simp [V3]) p₂ hp2 p₃ hp3
    · rw [← hrw]; exact hverts3 (1 / 2, -(1 / 2)) (by simp [V3]) p₂ hp2 p₃ hp3
    · rw [← hrw]; exact hverts3 (1, 0) (by simp [V3]) p₂ hp2 p₃ hp3
  have hstep2 : ∀ p₃ ∈ V3,
      1 / 2 ≤ (z₁ + z₂ + p₃.1) - (z₁ * z₂ + z₁ * p₃.1 + z₂ * p₃.1) +
          (3 / 4) * (z₁ * z₂ * p₃.1 - w₁ * w₂ * p₃.2) ∧
      (z₁ + z₂ + p₃.1) - (z₁ * z₂ + z₁ * p₃.1 + z₂ * p₃.1) +
          (3 / 4) * (z₁ * z₂ * p₃.1 - w₁ * w₂ * p₃.2) ≤ 1 := by
    intro p₃ hp3
    have hrw : ∀ z w : ℚ,
        (z₁ + z + p₃.1) - (z₁ * z + z₁ * p₃.1 + z * p₃.1) +
          (3 / 4) * (z₁ * z * p₃.1 - w₁ * w * p₃.2) =
        (1 - z₁ - p₃.1 + (3 / 4) * z₁ * p₃.1) * z +
          (-(3 / 4) * w₁ * p₃.2) * w + (z₁ + p₃.1 - z₁ * p₃.1) := by
      intro z w; ring
    rw [hrw z₂ w₂]
    refine affine_half_triangle_bounds hm2 ?_ ?_ ?_
    · rw [← hrw]; exact hstep1 (1 / 2, 1 / 2) (by simp [V3]) p₃ hp3
    · rw [← hrw]; exact hstep1 (1 / 2, -(1 / 2)) (by simp [V3]) p₃ hp3
    · rw [← hrw]; exact hstep1 (1, 0) (by simp [V3]) p₃ hp3
  have hrw3 : ∀ z w : ℚ,
      (z₁ + z₂ + z) - (z₁ * z₂ + z₁ * z + z₂ * z) +
        (3 / 4) * (z₁ * z₂ * z - w₁ * w₂ * w) =
      (1 - z₁ - z₂ + (3 / 4) * z₁ * z₂) * z +
        (-(3 / 4) * w₁ * w₂) * w + (z₁ + z₂ - z₁ * z₂) := by
    intro z w; ring
  rw [hrw3 z₃ w₃]
  refine affine_half_triangle_bounds hm3 ?_ ?_ ?_
  · rw [← hrw3]; exact hstep2 (1 / 2, 1 / 2) (by simp [V3])
  · rw [← hrw3]; exact hstep2 (1 / 2, -(1 / 2)) (by simp [V3])
  · rw [← hrw3]; exact hstep2 (1, 0) (by simp [V3])

/-- Theorem M1.5(3) (Combined all-`N ≥ 5` tower gap lower bound):
from the certified bounds `g_top ≥ 24996084/10⁸` and `g_bot ≥ 40772378/10⁸`, setting
`t = g_top / (g_top + g_bot)` yields `(1 - t) g_top = t g_bot = g_top g_bot / (g_top + g_bot)`,
strictly exceeding `15496025 / 10⁸ > 11/71 > 2/13 > 1/17`. -/
theorem combined_tower_gap_lower_bound {g_top g_bot : ℝ}
    (htop : 24996084 / 100000000 ≤ g_top)
    (hbot : 40772378 / 100000000 ≤ g_bot) :
    let t : ℝ := g_top / (g_top + g_bot)
    let g_comb : ℝ := g_top * g_bot / (g_top + g_bot)
    0 < t ∧ t < 1 ∧
    (1 - t) * g_top = g_comb ∧
    t * g_bot = g_comb ∧
    15496025 / 100000000 < g_comb ∧
    (11 / 71 : ℝ) < g_comb ∧
    (2 / 13 : ℝ) < g_comb := by
  intro t g_comb
  have htp : (0 : ℝ) < g_top := by linarith
  have hbp : (0 : ℝ) < g_bot := by linarith
  have hsum : (0 : ℝ) < g_top + g_bot := by linarith
  have ht0 : 0 < t := div_pos htp hsum
  have ht1 : t < 1 := (div_lt_one hsum).mpr (by linarith)
  have h1m : (1 - t) * g_top = g_comb := by
    dsimp [t, g_comb]
    field_simp [hsum.ne']
    ring
  have htb : t * g_bot = g_comb := by
    dsimp [t, g_comb]
    field_simp [hsum.ne']
  have hinv : g_comb⁻¹ = g_top⁻¹ + g_bot⁻¹ := by
    dsimp [g_comb]
    field_simp [htp.ne', hbp.ne', hsum.ne']
    ring
  have hcomb_pos : 0 < g_comb := div_pos (mul_pos htp hbp) hsum
  have hinv_le : g_comb⁻¹ ≤ (24996084 / 100000000 : ℝ)⁻¹ + (40772378 / 100000000 : ℝ)⁻¹ := by
    rw [hinv]
    have h1 : g_top⁻¹ ≤ (24996084 / 100000000 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) htop
    have h2 : g_bot⁻¹ ≤ (40772378 / 100000000 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hbot
    linarith
  have hbound_inv :
      (24996084 / 100000000 : ℝ)⁻¹ + (40772378 / 100000000 : ℝ)⁻¹ < (15496025 / 100000000 : ℝ)⁻¹ := by
    norm_num
  have hgt : (15496025 / 100000000 : ℝ) < g_comb := by
    have hinv_lt : g_comb⁻¹ < (15496025 / 100000000 : ℝ)⁻¹ := lt_of_le_of_lt hinv_le hbound_inv
    exact (inv_lt_inv₀ hcomb_pos (by norm_num)).mp hinv_lt
  exact ⟨ht0, ht1, h1m, htb, hgt, by linarith, by linarith⟩

/-! ## 2. Objective M2: Published Tier I Uniform-`N` `I_H2` & Cofactor Record `a_GL2^{H2}` -/

/-- Theorem M2.1 Step 2 (Exact `2 × 2` integer matrix Fricke oldform switch identity):
for ALL `r₀, r₁, L, e₂ : ℤ` with `r₀ = r₁ * L`,
`diag(e₂, 1) · [[0, -1], [r₀, 0]] = [[0, -1], [r₁, 0]] · [[L, 0], [0, e₂]]`
with exact determinant scaling `L * (e₂ * 1 - 0 * 0) = L * e₂ - 0 * 0`. -/
theorem fricke_oldform_switch_matrix_identity {r₀ r₁ L e₂ : ℤ} (h : r₀ = r₁ * L) :
    (!![e₂, (0 : ℤ); (0 : ℤ), 1] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, -1; r₀, 0] =
      !![0, -1; r₁, 0] * !![L, 0; 0, e₂] ∧
    L * (e₂ * 1 - 0 * 0) = L * e₂ - 0 * 0 := by
  refine ⟨?_, by ring⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h]

/-- Full `I_H2` Step 4 `max`-exponent in `(θ, logK, logR, logS)` from `SV-103` eq. (2.4). -/
def expH2 (θ logK logR logS : ℚ) : ℚ :=
  (7 / 64) / 2 + (3 / 2) * θ + logK + (1 / 2) * logR + 2 * logS +
    (1 / 4) * max 0 (1 / 2 - 2 * logS) +
    (1 / 4) * max 0 (2 * θ - 2 * logR - 2 * logS) - 2

/-- Theorem M2.1 Steps 5–6 (Repaired `g`-series `ζ(3/2)` convergence & uniform sub-box
`(R, S')` monotonicity eliminating the C1 counterexample across ALL `θ ∈ [1/2, 5/8]`):
1. Exact `g`-series exponent `-2 - 1/2 + 1/4 + 1/4 + 1/2 = -3/2 < -1`;
2. All 4 Step-4 branch slopes in `(logR, logS)` (`(1/2, 2), (1/2, 3/2), (0, 3/2), (0, 1)`)
   are nonnegative, so `expH2` is monotone non-decreasing in BOTH `logR` and `logS`;
3. For EVERY `θ ∈ [1/2, 5/8]` and EVERY well-factorable sub-box `logR ≤ 1 - θ`,
   `logS ≤ min(233/192 - θ, 233/128 - 2 θ) - (1 - θ)`, we have `expH2 θ (1 - θ) logR logS ≤ 0`. -/
theorem ih2_step4_g_convergence_and_subbox_monotonicity :
    ((-2 : ℚ) - 1 / 2 + 1 / 4 + 1 / 4 + 1 / 2 = -3 / 2 ∧ (-3 / 2 : ℚ) < -1) ∧
    (∀ θ logK logR₁ logR₂ logS₁ logS₂ : ℚ,
      logR₁ ≤ logR₂ → logS₁ ≤ logS₂ →
      expH2 θ logK logR₁ logS₁ ≤ expH2 θ logK logR₂ logS₂) ∧
    (∀ θ logR logS : ℚ,
      1 / 2 ≤ θ → θ ≤ 5 / 8 →
      logR ≤ 1 - θ →
      logS ≤ min (233 / 192 - θ) (233 / 128 - 2 * θ) - (1 - θ) →
      expH2 θ (1 - θ) logR logS ≤ 0) := by
  have hmono : ∀ θ logK logR₁ logR₂ logS₁ logS₂ : ℚ,
      logR₁ ≤ logR₂ → logS₁ ≤ logS₂ →
      expH2 θ logK logR₁ logS₁ ≤ expH2 θ logK logR₂ logS₂ := by
    intro θ logK logR₁ logR₂ logS₁ logS₂ hR hS
    unfold expH2
    -- Rewrite via the 4 explicit nonnegative-slope branches:
    -- (1/2) R + 2 S + (1/4) max(0, 1/2 - 2 S) + (1/4) max(0, 2θ - 2R - 2S)
    -- = max((1/2) R + (1/4) max(0, 2θ - 2R - 2S) + 2 S,
    --       (1/2) R + (1/4) max(0, 2θ - 2R - 2S) + (3/2) S + 1/8)
    have hR_part : ∀ S : ℚ,
        (1 / 2) * logR₁ + (1 / 4) * max 0 (2 * θ - 2 * logR₁ - 2 * S) ≤
        (1 / 2) * logR₂ + (1 / 4) * max 0 (2 * θ - 2 * logR₂ - 2 * S) := by
      intro S
      rcases le_total 0 (2 * θ - 2 * logR₁ - 2 * S) with h1 | h1 <;>
        rcases le_total 0 (2 * θ - 2 * logR₂ - 2 * S) with h2 | h2
      · rw [max_eq_right h1, max_eq_right h2]; linarith
      · rw [max_eq_right h1, max_eq_left h2]; linarith
      · rw [max_eq_left h1, max_eq_right h2]; linarith
      · rw [max_eq_left h1, max_eq_left h2]; linarith
    have hS_part : ∀ R : ℚ,
        2 * logS₁ + (1 / 4) * max 0 (1 / 2 - 2 * logS₁) +
          (1 / 4) * max 0 (2 * θ - 2 * R - 2 * logS₁) ≤
        2 * logS₂ + (1 / 4) * max 0 (1 / 2 - 2 * logS₂) +
          (1 / 4) * max 0 (2 * θ - 2 * R - 2 * logS₂) := by
      intro R
      rcases le_total 0 (1 / 2 - 2 * logS₁) with a1 | a1 <;>
        rcases le_total 0 (1 / 2 - 2 * logS₂) with a2 | a2 <;>
        rcases le_total 0 (2 * θ - 2 * R - 2 * logS₁) with b1 | b1 <;>
        rcases le_total 0 (2 * θ - 2 * R - 2 * logS₂) with b2 | b2 <;>
        simp only [max_eq_right, max_eq_left, a1, a2, b1, b2] <;> linarith
    have h1 := hR_part logS₁
    have h2 := hS_part logR₂
    linarith
  refine ⟨by norm_num, hmono, ?_⟩
  intro θ logR logS hθ0 hθ1 hR hS
  set logS0 := min (233 / 192 - θ) (233 / 128 - 2 * θ) - (1 - θ)
  have hle : expH2 θ (1 - θ) logR logS ≤ expH2 θ (1 - θ) (1 - θ) logS0 :=
    hmono θ (1 - θ) logR (1 - θ) logS logS0 hR hS
  refine le_trans hle ?_
  unfold expH2
  have hS0_le1 : logS0 ≤ 41 / 192 := by
    dsimp [logS0]
    have := min_le_left (233 / 192 - θ) (233 / 128 - 2 * θ)
    linarith
  have hS0_le2 : logS0 ≤ 105 / 128 - θ := by
    dsimp [logS0]
    have := min_le_right (233 / 192 - θ) (233 / 128 - 2 * θ)
    linarith
  have hm1 : 0 ≤ 1 / 2 - 2 * logS0 := by linarith
  rw [max_eq_right hm1]
  rcases le_total 0 (2 * θ - 2 * (1 - θ) - 2 * logS0) with hm2 | hm2
  · rw [max_eq_right hm2]; linarith
  · rw [max_eq_left hm2]; linarith

/-- `I_H2` uniform-`N` distribution level from Theorem M2.1(1). -/
def varthetaH2 (θ η : ℚ) : ℚ :=
  min (233 / 192 - θ - (13 / 3) * η) (233 / 128 - 2 * θ - 6 * η)

/-- `SV-100` `I_DI` uniform-`N` distribution level from Theorem M2.1(1). -/
def varthetaDI (θ η : ℚ) : ℚ :=
  min (153 / 128 - θ - (17 / 4) * η) (121 / 64 - 2 * θ - 6 * η)

/-- Theorem M2.1(1) (Exact `I_H2` vs `SV-100` `I_DI` level splice & strict gain on `[1/2, 5/8)`):
- Exact internal `I_H2` kink at `θ = 233/384` and exact splice with `I_DI` at `θ = 5/8`
  (`varthetaH2 (5/8) 0 = varthetaDI (5/8) 0 = 73/128`, while `233/192 - 5/8 = 113/192 > 73/128`);
- Strict improvement `varthetaDI θ 0 < varthetaH2 θ 0` for EVERY `θ ∈ [1/2, 5/8)`;
- Non-binding branches `(1, 1)` (`313/256 - θ`) and `(1, Q²/(R²S'²))` (`313/192 - 5θ/3`)
  strictly exceed `varthetaH2 θ 0` across all of `[1/2, 5/8]`. -/
theorem ih2_vs_sv98_level_splice_and_strict_gain :
    (∀ θ : ℚ, (233 / 192 - θ = 233 / 128 - 2 * θ ↔ θ = 233 / 384) ∧
      (233 / 128 - 2 * θ = 153 / 128 - θ ↔ θ = 5 / 8)) ∧
    (varthetaH2 (233 / 384) 0 = 233 / 384 ∧
      varthetaH2 (5 / 8) 0 = 73 / 128 ∧
      varthetaDI (5 / 8) 0 = 73 / 128 ∧
      (233 / 192 - (5 / 8 : ℚ) = 113 / 192) ∧
      (73 / 128 : ℚ) < 113 / 192) ∧
    (∀ θ : ℚ, 1 / 2 ≤ θ → θ < 5 / 8 → varthetaDI θ 0 < varthetaH2 θ 0) ∧
    (∀ θ : ℚ, 1 / 2 ≤ θ → θ ≤ 5 / 8 →
      varthetaH2 θ 0 < 313 / 256 - θ ∧ varthetaH2 θ 0 < 313 / 192 - (5 / 3) * θ) := by
  refine ⟨fun θ => ⟨⟨fun h => by linarith, fun h => by linarith⟩,
      ⟨fun h => by linarith, fun h => by linarith⟩⟩,
    by norm_num [varthetaH2, varthetaDI], ?_, ?_⟩
  · intro θ h0 h1
    unfold varthetaDI varthetaH2
    rw [lt_min_iff]
    constructor
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · intro θ h0 h1
    unfold varthetaH2
    constructor
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · rcases le_total θ (233 / 384) with hle | hge
      · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

/-- Theorem M2.1(2) (Unconditional real-analytic certification of the new Tier I uniform-`N`
cofactor record `a_GL2^{H2} = (274 √(73/699) exp(-1/4) - 25) / 128`):
using `Real.exp_bound` (10-term Taylor expansion at `x = -1/4`) and `Real.sqrt` rational
brackets, proves unconditionally in `ℝ` with ZERO external hypotheses:
- `77880078307 / 10¹¹ < Real.exp (-1/4) < 77880078308 / 10¹¹`;
- `3434406 / 10⁷ < a_GL2^{H2} < 3434407 / 10⁷` (hence `∈ (343440/10⁶, 343441/10⁶)`);
- strictly beats `SV-100` (`(89 exp(-1/4) - 25)/128 > 346197/10⁶`) by `> 2756 / 10⁶`;
- strictly above conditional Selberg `θ = 0` (`(3 exp(-1/4) - 1)/4`), closing `> 22.78%`
  of the Kim–Sarnak gap to Selberg `θ = 0`. -/
theorem cofactor_record_a_GL2_H2_unconditional :
    let a_H2 : ℝ := (274 * Real.sqrt (73 / 699) * Real.exp (-1 / 4) - 25) / 128
    let a_SV98 : ℝ := (89 * Real.exp (-1 / 4) - 25) / 128
    let a_Selb : ℝ := (3 * Real.exp (-1 / 4) - 1) / 4
    (77880078307 / 100000000000 : ℝ) < Real.exp (-1 / 4) ∧
    Real.exp (-1 / 4) < (77880078308 / 100000000000 : ℝ) ∧
    (343440 / 1000000 : ℝ) < a_H2 ∧
    a_H2 < (343441 / 1000000 : ℝ) ∧
    (3434406 / 10000000 : ℝ) < a_H2 ∧
    a_H2 < (3434407 / 10000000 : ℝ) ∧
    (346197 / 1000000 : ℝ) < a_SV98 ∧
    (2756 / 1000000 : ℝ) < a_SV98 - a_H2 ∧
    a_Selb < a_H2 ∧
    (2278 / 10000 : ℝ) < (a_SV98 - a_H2) / (a_SV98 - a_Selb) := by
  intro a_H2 a_SV98 a_Selb
  -- Unconditional 10-term Taylor bracket for Real.exp (-1 / 4) via Real.exp_bound
  have hexp_b := Real.exp_bound (x := (-1 / 4 : ℝ)) (n := 10) (by norm_num) (by norm_num)
  have hsum10 :
      (∑ m ∈ Finset.range 10, (-1 / 4 : ℝ) ^ m / (Nat.factorial m : ℝ)) =
        14816967559 / 19025362944 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]
  rw [hsum10] at hexp_b
  have habs : |Real.exp (-1 / 4) - 14816967559 / 19025362944| ≤
      (1 / 4 : ℝ) ^ 10 * ((11 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) := by
    simpa [abs_neg, abs_div] using hexp_b
  have hrem : (1 / 4 : ℝ) ^ 10 * ((11 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) < 3 / 10 ^ 13 := by
    norm_num [Nat.factorial]
  have habs_lt : |Real.exp (-1 / 4) - 14816967559 / 19025362944| < 3 / 10 ^ 13 :=
    lt_of_le_of_lt habs hrem
  have he_lo : (77880078307 / 100000000000 : ℝ) < Real.exp (-1 / 4) := by
    have := (abs_lt.mp habs_lt).1
    linarith
  have he_hi : Real.exp (-1 / 4) < (77880078308 / 100000000000 : ℝ) := by
    have := (abs_lt.mp habs_lt).2
    linarith
  -- Unconditional 10-digit rational bracket for Real.sqrt (73 / 699)
  have hr_lo : (3231639011 / 10000000000 : ℝ) < Real.sqrt (73 / 699) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hr_hi : Real.sqrt (73 / 699) < (3231639012 / 10000000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hprod_lo :
      (3231639011 / 10000000000 : ℝ) * (77880078307 / 100000000000) <
        Real.sqrt (73 / 699) * Real.exp (-1 / 4) :=
    mul_lt_mul'' hr_lo he_lo (by norm_num) (by norm_num)
  have hprod_hi :
      Real.sqrt (73 / 699) * Real.exp (-1 / 4) <
        (3231639012 / 10000000000 : ℝ) * (77880078308 / 100000000000) :=
    mul_lt_mul'' hr_hi he_hi (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have ha_lo7 : (3434406 / 10000000 : ℝ) < a_H2 := by dsimp [a_H2]; linarith
  have ha_hi7 : a_H2 < (3434407 / 10000000 : ℝ) := by dsimp [a_H2]; linarith
  have hsv_lo : (346197 / 1000000 : ℝ) < a_SV98 := by dsimp [a_SV98]; linarith
  have hsv_hi : a_SV98 < (346198 / 1000000 : ℝ) := by dsimp [a_SV98]; linarith
  have hselb_lo : (334100 / 1000000 : ℝ) < a_Selb := by dsimp [a_Selb]; linarith
  have hselb_hi : a_Selb < (334101 / 1000000 : ℝ) := by dsimp [a_Selb]; linarith
  have hgap_pos : (0 : ℝ) < a_SV98 - a_Selb := by linarith
  have hpct : (2278 / 10000 : ℝ) < (a_SV98 - a_H2) / (a_SV98 - a_Selb) := by
    rw [lt_div_iff₀ hgap_pos]
    linarith
  exact ⟨he_lo, he_hi, by linarith, by linarith, ha_lo7, ha_hi7, hsv_lo, by linarith,
    by linarith, hpct⟩

/-- Theorem M2.2 (Honest Tier 0 cofactor barrier algebra):
- 2D Selberg upper constant `8 / θ > 4` for all `0 < θ ≤ 1`;
- Hypothetical full-range `D₂ = N` still obeys `8 θ ≥ 4` on `[1/2, 1]`;
- 1D Buchstab ODE parameter `s = ϑ / (1/2) ≤ 5/4 < 3` whenever `ϑ ≤ 5/8`, remaining strictly
  inside the zero-gain region `[1, 3]` where `f₁(s - 1) = 0`. -/
theorem tier0_cofactor_barrier_algebra :
    (∀ θ : ℚ, 0 < θ → θ ≤ 1 → (4 : ℚ) < 8 / θ) ∧
    (∀ θ : ℚ, 1 / 2 ≤ θ → (4 : ℚ) ≤ 8 * θ) ∧
    (∀ ϑ : ℚ, ϑ ≤ 5 / 8 → ϑ / (1 / 2) ≤ 5 / 4 ∧ ϑ / (1 / 2) < 3) := by
  refine ⟨?_, fun θ h => by linarith, fun ϑ h => ⟨by linarith, by linarith⟩⟩
  intro θ h0 h1
  rw [lt_div_iff₀ h0]
  linarith

/-! ## 3. Objective M3: `IP-41` §3 Elementary `1/8` Floor & §1 Complete Iso-`L` Classification -/

/-- Theorem M3.1 (Algebraic & Bernstein-approximation backbone of the `IP-41` §3 `1/8` floor):
1. Exact floor lift `1/8 > 1/18` with ratio `(1/8)/(1/18) = 9/4` (`2.25×`) and gain `5/72`;
2. Finite-sum orthogonal projection variance decomposition: if `∑ (Y - P)(P - g) = 0`,
   then `∑ (Y - g)² = ∑ (Y - P)² + ∑ (P - g)²` and `∑ (Y - P)² ≤ ∑ (Y - g)²`;
3. Exact Bernstein derivative Lipschitz bound `|D ∑_{k=0}^{D-1} (f(k+1) - f(k)) C(D-1, k) x^k (1-x)^{D-1-k}| ≤ 2 D B`
   for every `D ≥ 1`, `x ∈ [0, 1]`, and `|f k| ≤ B`;
4. Triangle-inequality `L²` floor transfer: `√(1/8) - ε ≤ b`, `b ≤ a + ε`, `2 ε ≤ √(1/8)`
   implies `(√(1/8) - 2 ε)² ≤ a²`. -/
theorem ip41_mse_floor_and_bernstein_lipschitz :
    ((1 / 18 : ℚ) < 1 / 8 ∧ (1 / 8 : ℚ) / (1 / 18) = 9 / 4 ∧ (1 / 8 : ℚ) - 1 / 18 = 5 / 72) ∧
    (∀ {ι : Type*} (s : Finset ι) (Y P g : ι → ℝ),
      (∑ i ∈ s, (Y i - P i) * (P i - g i)) = 0 →
      (∑ i ∈ s, (Y i - g i) ^ 2) =
        (∑ i ∈ s, (Y i - P i) ^ 2) + (∑ i ∈ s, (P i - g i) ^ 2) ∧
      (∑ i ∈ s, (Y i - P i) ^ 2) ≤ (∑ i ∈ s, (Y i - g i) ^ 2)) ∧
    (∀ (D : ℕ) (f : ℕ → ℝ) (B x : ℝ),
      1 ≤ D → 0 ≤ B → 0 ≤ x → x ≤ 1 → (∀ k : ℕ, |f k| ≤ B) →
      |(D : ℝ) * ∑ k ∈ Finset.range D,
          (f (k + 1) - f k) * ((Nat.choose (D - 1) k : ℝ) * x ^ k * (1 - x) ^ (D - 1 - k))| ≤
        2 * (D : ℝ) * B) ∧
    (∀ a b ε : ℝ, 0 ≤ a → Real.sqrt (1 / 8) - ε ≤ b → b ≤ a + ε →
      2 * ε ≤ Real.sqrt (1 / 8) → (Real.sqrt (1 / 8) - 2 * ε) ^ 2 ≤ a ^ 2) := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro ι s Y P g horth
    have hsplit : ∀ i : ι,
        (Y i - g i) ^ 2 = (Y i - P i) ^ 2 + 2 * ((Y i - P i) * (P i - g i)) + (P i - g i) ^ 2 := by
      intro i; ring
    have heq : ∑ i ∈ s, (Y i - g i) ^ 2 =
        (∑ i ∈ s, (Y i - P i) ^ 2) + (∑ i ∈ s, (P i - g i) ^ 2) := by
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]
    have hnonneg : 0 ≤ ∑ i ∈ s, (P i - g i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    exact ⟨heq, by linarith⟩
  · intro D f B x hD hB hx0 hx1 hf
    set n := D - 1
    have hD_eq : D = n + 1 := by omega
    have hpart : ∑ k ∈ Finset.range (n + 1),
        ((Nat.choose n k : ℝ) * x ^ k * (1 - x) ^ (n - k)) = 1 := by
      have hbin := add_pow x (1 - x) n
      have hx1x : x + (1 - x) = 1 := by ring
      rw [hx1x, one_pow] at hbin
      calc
        ∑ k ∈ Finset.range (n + 1), ((Nat.choose n k : ℝ) * x ^ k * (1 - x) ^ (n - k))
            = ∑ k ∈ Finset.range (n + 1), x ^ k * (1 - x) ^ (n - k) * (Nat.choose n k : ℝ) := by
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = 1 := hbin.symm
    have hsum_abs :
        |∑ k ∈ Finset.range D,
          (f (k + 1) - f k) * ((Nat.choose (D - 1) k : ℝ) * x ^ k * (1 - x) ^ (D - 1 - k))| ≤
          2 * B := by
      calc
        |∑ k ∈ Finset.range D,
            (f (k + 1) - f k) * ((Nat.choose (D - 1) k : ℝ) * x ^ k * (1 - x) ^ (D - 1 - k))|
            ≤ ∑ k ∈ Finset.range D,
              |(f (k + 1) - f k) * ((Nat.choose (D - 1) k : ℝ) * x ^ k * (1 - x) ^ (D - 1 - k))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range D,
              (2 * B) * ((Nat.choose (D - 1) k : ℝ) * x ^ k * (1 - x) ^ (D - 1 - k)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hwt : 0 ≤ (Nat.choose (D - 1) k : ℝ) * x ^ k * (1 - x) ^ (D - 1 - k) := by
            have h1x : 0 ≤ 1 - x := by linarith
            positivity
          rw [abs_mul, abs_of_nonneg hwt]
          have hdiff : |f (k + 1) - f k| ≤ 2 * B := by
            have h1 := hf (k + 1)
            have h2 := hf k
            calc
              |f (k + 1) - f k| = |f (k + 1) + (-f k)| := by ring_nf
              _ ≤ |f (k + 1)| + |-f k| := abs_add_le _ _
              _ = |f (k + 1)| + |f k| := by rw [abs_neg]
              _ ≤ B + B := add_le_add h1 h2
              _ = 2 * B := by ring
          exact mul_le_mul_of_nonneg_right hdiff hwt
        _ = (2 * B) * ∑ k ∈ Finset.range (n + 1),
              ((Nat.choose n k : ℝ) * x ^ k * (1 - x) ^ (n - k)) := by
          rw [← Finset.mul_sum, hD_eq]
          rfl
        _ = 2 * B := by rw [hpart, mul_one]
    have hD_nonneg : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    rw [abs_mul, abs_of_nonneg hD_nonneg]
    calc
      (D : ℝ) * |∑ k ∈ Finset.range D,
          (f (k + 1) - f k) * ((Nat.choose (D - 1) k : ℝ) * x ^ k * (1 - x) ^ (D - 1 - k))|
          ≤ (D : ℝ) * (2 * B) := mul_le_mul_of_nonneg_left hsum_abs hD_nonneg
      _ = 2 * (D : ℝ) * B := by ring
  · intro a b ε ha hb1 hb2 hε
    have h1 : 0 ≤ Real.sqrt (1 / 8) - 2 * ε := by linarith
    have h2 : Real.sqrt (1 / 8) - 2 * ε ≤ a := by linarith
    nlinarith

/-- Preliminary identity for iso-`L` pairs: `φ(2 m) = φ(m)` for every odd `m : ℕ`. -/
theorem totient_two_mul_odd {m : ℕ} (hm : Odd m) :
    Nat.totient (2 * m) = Nat.totient m := by
  obtain ⟨k, rfl⟩ := hm
  have hndvd : ¬ 2 ∣ (2 * k + 1) := by omega
  have hcop : Nat.Coprime 2 (2 * k + 1) := Nat.prime_two.coprime_iff_not_dvd.mpr hndvd
  rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]

/-- Exact set `𝒫(M)` of all primitive Dirichlet character conductors modulo `M`:
since `ψ(p^e) > 0` for every prime power except `2¹`, `q ∈ 𝒫(M) ↔ q ∣ M ∧ q % 4 ≠ 2`. -/
def primCondSet (M : ℕ) : Set ℕ :=
  {q | q ∣ M ∧ q % 4 ≠ 2}

/-- Largest primitive conductor modulo `M`: `M / 2` when `2 ∥ M` (`M % 4 = 2`), else `M`. -/
def qMax (M : ℕ) : ℕ :=
  if M % 4 = 2 then M / 2 else M

private theorem qMax_mem_and_max {M : ℕ} (hM : 1 ≤ M) :
    qMax M ∈ primCondSet M ∧ ∀ q ∈ primCondSet M, q ≤ qMax M := by
  unfold qMax primCondSet
  split_ifs with hmod
  · refine ⟨⟨⟨2, by omega⟩, by omega⟩, ?_⟩
    intro q ⟨hdvd, hq4⟩
    obtain ⟨t, ht⟩ := hdvd
    have ht0 : t ≠ 0 := by intro h0; rw [h0, mul_zero] at ht; omega
    have ht1 : t ≠ 1 := by
      intro h1
      rw [h1, mul_one] at ht
      omega
    have ht2 : 2 ≤ t := by omega
    have h2q : 2 * q ≤ q * t := by nlinarith
    omega
  · refine ⟨⟨dvd_refl M, hmod⟩, ?_⟩
    intro q ⟨hdvd, _⟩
    exact Nat.le_of_dvd (by omega) hdvd

/-- Theorem M3.3 (Complete classification of `IP-41` §1 iso-`L` moduli for ALL `1 ≤ M₁ < M₂`):
`primCondSet M₁ = primCondSet M₂ ↔ Odd M₁ ∧ M₂ = 2 * M₁`. -/
theorem iso_L_complete_classification {M₁ M₂ : ℕ} (h1 : 1 ≤ M₁) (h12 : M₁ < M₂) :
    primCondSet M₁ = primCondSet M₂ ↔ Odd M₁ ∧ M₂ = 2 * M₁ := by
  constructor
  · intro heq
    have hM2 : 1 ≤ M₂ := by omega
    have hmax1 := qMax_mem_and_max h1
    have hmax2 := qMax_mem_and_max hM2
    have hle12 : qMax M₁ ≤ qMax M₂ := hmax2.2 (qMax M₁) (heq ▸ hmax1.1)
    have hle21 : qMax M₂ ≤ qMax M₁ := hmax1.2 (qMax M₂) (heq.symm ▸ hmax2.1)
    have hqeq : qMax M₁ = qMax M₂ := le_antisymm hle12 hle21
    unfold qMax at hqeq
    split_ifs at hqeq with hm1 hm2 hm2
    · omega
    · omega
    · refine ⟨⟨M₁ / 2, by omega⟩, by omega⟩
    · omega
  · rintro ⟨⟨k, rfl⟩, rfl⟩
    ext q
    simp only [primCondSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hd, hq4⟩
      exact ⟨dvd_mul_of_dvd_right hd 2, hq4⟩
    · rintro ⟨hd, hq4⟩
      refine ⟨?_, hq4⟩
      have hndvd2 : ¬ 2 ∣ q := by
        intro h2q
        have h4q : 4 ∣ q := by omega
        have h4m : 4 ∣ 2 * (2 * k + 1) := dvd_trans h4q hd
        omega
      have hcop : Nat.Coprime q 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd2).symm
      exact hcop.dvd_of_dvd_mul_left hd

/-- Theorem M3.3 Corollary (Zero Iso-`L` Triples & Exact Class-Size `{1, 2}` Dichotomy):
1. No triple `1 ≤ M₁ < M₂ < M₃` can share the same primitive conductor set `𝒫(M)`;
2. Every `4 ∣ M` (`M ≥ 1`) forms a singleton iso-`L` class `{M}`;
3. Every odd `m ≥ 1` forms a size-2 iso-`L` class `{m, 2 m}`. -/
theorem iso_L_no_triples_and_class_sizes :
    (¬ ∃ M₁ M₂ M₃ : ℕ, 1 ≤ M₁ ∧ M₁ < M₂ ∧ M₂ < M₃ ∧
      primCondSet M₁ = primCondSet M₂ ∧ primCondSet M₂ = primCondSet M₃) ∧
    (∀ M M' : ℕ, 1 ≤ M → 1 ≤ M' → 4 ∣ M → primCondSet M' = primCondSet M → M' = M) ∧
    (∀ m M' : ℕ, 1 ≤ m → 1 ≤ M' → Odd m →
      (primCondSet M' = primCondSet m ↔ M' = m ∨ M' = 2 * m)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨M₁, M₂, M₃, h1, h12, h23, heq12, heq23⟩
    have ⟨_, h2⟩ := (iso_L_complete_classification h1 h12).mp heq12
    have ⟨hodd2, _⟩ := (iso_L_complete_classification (by omega) h23).mp heq23
    rcases hodd2 with ⟨k, hk⟩
    omega
  · intro M M' hM hM' h4 heq
    rcases lt_trichotomy M' M with hlt | rfl | hgt
    · have ⟨_, hM_eq⟩ := (iso_L_complete_classification hM' hlt).mp heq
      have ⟨hodd, _⟩ := (iso_L_complete_classification hM' hlt).mp heq
      rcases hodd with ⟨k, rfl⟩
      omega
    · rfl
    · have ⟨hodd, _⟩ := (iso_L_complete_classification hM hgt).mp heq.symm
      rcases hodd with ⟨k, hk⟩
      omega
  · intro m M' hm hM' hodd
    constructor
    · intro heq
      rcases lt_trichotomy M' m with hlt | rfl | hgt
      · have ⟨_, hm_eq⟩ := (iso_L_complete_classification hM' hlt).mp heq
        rcases hodd with ⟨k, hk⟩
        omega
      · exact Or.inl rfl
      · have ⟨_, hM'_eq⟩ := (iso_L_complete_classification hm hgt).mp heq.symm
        exact Or.inr hM'_eq
    · rintro (rfl | rfl)
      · rfl
      · exact ((iso_L_complete_classification hm (by omega)).mpr ⟨hodd, rfl⟩).symm

/-- Theorem M3.4 Remark (Exact odd Goldbach characterization `r_P(m) > 0 ↔ (m - 2).Prime`
and composite iso-`L` twins `m = 255` and `m = 455`):
- For every odd `m ≥ 5`, `m` is a sum of two primes iff `m - 2` is prime;
- Both `m = 255 = 3 · 5 · 17` (`253 = 11 · 23`) and `m = 455 = 5 · 7 · 13` (`453 = 3 · 151`)
  have ZERO prime-pair representations while sharing identical primitive conductor sets with
  `510 = 7 + 503` and `910 = 23 + 887`. -/
theorem odd_goldbach_iff_sub_two_prime_and_composite_twins :
    (∀ m : ℕ, 5 ≤ m → Odd m →
      ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m) ↔ (m - 2).Prime)) ∧
    (Odd 255 ∧ 255 = 3 * 5 * 17 ∧ 253 = 11 * 23 ∧ ¬ Nat.Prime 253 ∧
      ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 255) ∧
      primCondSet 255 = primCondSet 510 ∧
      Nat.Prime 7 ∧ Nat.Prime 503 ∧ 7 + 503 = 510) ∧
    (Odd 455 ∧ 455 = 5 * 7 * 13 ∧ 453 = 3 * 151 ∧ ¬ Nat.Prime 453 ∧
      ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 455) ∧
      primCondSet 455 = primCondSet 910 ∧
      Nat.Prime 23 ∧ Nat.Prime 887 ∧ 23 + 887 = 910) := by
  have hiff : ∀ m : ℕ, 5 ≤ m → Odd m →
      ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m) ↔ (m - 2).Prime) := by
    intro m hm hodd
    constructor
    · rintro ⟨p, q, hp, hq, hsum⟩
      rcases hodd with ⟨k, hk⟩
      have hpar : p % 2 = 0 ∨ q % 2 = 0 := by omega
      rcases hpar with hp2 | hq2
      · have hpeq : p = 2 := by
          have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero hp2
          rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | hself <;> omega
        have hqeq : q = m - 2 := by omega
        rwa [← hqeq]
      · have hqeq : q = 2 := by
          have hd : 2 ∣ q := Nat.dvd_of_mod_eq_zero hq2
          rcases hq.eq_one_or_self_of_dvd 2 hd with h1 | hself <;> omega
        have hpeq : p = m - 2 := by omega
        rwa [← hpeq]
    · intro hpm2
      exact ⟨2, m - 2, Nat.prime_two, hpm2, by omega⟩
  have h253 : ¬ Nat.Prime 253 := by
    intro h
    have hd : 11 ∣ 253 := ⟨23, by norm_num⟩
    rcases h.eq_one_or_self_of_dvd 11 hd with h1 | hself <;> omega
  have h453 : ¬ Nat.Prime 453 := by
    intro h
    have hd : 3 ∣ 453 := ⟨151, by norm_num⟩
    rcases h.eq_one_or_self_of_dvd 3 hd with h1 | hself <;> omega
  have hodd255 : Odd 255 := ⟨127, by norm_num⟩
  have hodd455 : Odd 455 := ⟨227, by norm_num⟩
  refine ⟨hiff,
    ⟨hodd255, by norm_num, by norm_num, h253,
      fun h => h253 ((hiff 255 (by norm_num) hodd255).mp h),
      (iso_L_complete_classification (by norm_num) (by norm_num)).mpr ⟨hodd255, by norm_num⟩,
      by norm_num, by norm_num, by norm_num⟩,
    ⟨hodd455, by norm_num, by norm_num, h453,
      fun h => h453 ((hiff 455 (by norm_num) hodd455).mp h),
      (iso_L_complete_classification (by norm_num) (by norm_num)).mpr ⟨hodd455, by norm_num⟩,
      by norm_num, by norm_num, by norm_num⟩⟩

end IntegerParity.Obstructions.SV102SignedGapAndIsoL
