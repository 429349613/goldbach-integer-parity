import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SV-110. Split-Y 2-Stage Dispersion Breaking `c_H = 2`, Reversed-Poisson Cofactor Records, and Top-Shell `Lock η_2` Anatomy

Exact algebraic, real-analytic, number-theoretic, rational-certificate, and finite-group
Parseval theorems for Wave 5 Track O (`SV-110`):

- **Scope & Honesty Firewall (non-negotiable):**
  Integer binary Goldbach (`1 + 1`) is NOT proved here, and the fixed-even sieve parity
  barrier `w_- = 1 - λ ⊗ λ` is NOT broken. All reductions in Objective O1 remain strictly
  conditional on unproved pointwise one-sided `λ`-cone bounds `-U₁(N) ≤ α_* U₀(N)` (strictly
  `α_* < 1` on `w_-`-compatible mixed bands); Objective O2 produces cofactor representations
  `N = p + ℓ q` (`ℓ ≤ N^a`, not `ℓ = 1`); and Objective O3 quantitatively characterizes the
  top-shell `Lock η_2` obstruction under strictly isolated formalized `GL(1)` Dirichlet GRH.
  The four logical tiers of `SV-110` (Tier 0 Zero-`GL₂`, Tier I-Strict published uniform-`N`
  `GL₂` with zero preprints, strictly isolated `GL(1)` Dirichlet GRH, and conditional
  benchmarks) are strictly separated, and no unproved analytic estimate or conjecture is
  assumed as an axiom.

- **Objective O1 (Split-Y 2-Stage Dispersion Breaking `c_H = 2` in Tier 0 & Tier I-Strict):**
  * Exact Tier 0 Split-Y curve `thetaTier0Y u = min (1 - u) ((4 + 2 u) / 9)` (`> 1/2` on
    `[1/3, 1/2)`, exact peak `(5/11, 6/11)`, Lipschitz `≤ 1`, Weil sub-box bound) and
    unconditional real-analytic certification `cHTier0Y ∈ (18897286/10⁷, 18897287/10⁷) ⊂ (1889728/10⁶, 1889729/10⁶)`
    yielding the first Tier 0 strictly positive `α_*^opt(w_-) > 58353 / 10⁶ > 0`;
  * Exact Tier I-Strict published `I_H4` 4-segment curve `thetaPubH4` with all 5 vertices
    `(1/3, 11/21), (4/11, 6/11), (19/48, 9/16), (3/7, 4/7), (1/2, 1/2)`, global peak `4/7`
    at `3/7`, dominance over `thetaTier0Y` (strict on `[1/3, 5/11)`, equal `1 - u` on `[5/11, 1/2]`),
    exact matching with conditional `θ = 0` on `[1/3, 4/11]`, and unconditional certification
    `cHPubH4 ∈ (18363374/10⁷, 18363375/10⁷) ⊂ (1836337/10⁶, 1836338/10⁶)` yielding
    `2 / c_H - 1 > 89124 / 10⁶ > 0` and triband lift `> 20582 / 10⁵`;
  * Universal Holomorphic/Eisenstein dominance `fDI0 ≤ fH4`, full 8D analytic sub-box
    monotonicity of `expH4` with uniform bound `expH4 ≤ 0` and `k' = 0` excess `≤ -2/7 < 0`;
  * Exact non-squarefree radical coprimality `Nat.Coprime (natRad a / gcd (natRad a) b) b`,
    exact prime-power main-term totient identity `φ(q₁ gcd(s₁, s₂)) φ(q₁ lcm(s₁, s₂)) = φ(q₁ s₁) φ(q₁ s₂)`,
    and exact non-squarefree Step-4 divisor factorization `b₀ ∣ m g`.
- **Objective O2 (Reversed-Poisson Duality Shattering BOTH Tier 0 & Tier I-Strict Cofactor Records):**
  * Exact primorial coprimality equivalence `m d m_s + k q = N → Coprime (m d) N → Coprime q N → (Coprime m_s N ↔ Coprime k N)`;
  * Exact Tier 0 curve patch (`SV-98` vs Reversed-Poisson `SV-89` `I_2`, exact splice `17/30` at `θ = 8/15`, strict gain on `(8/15, 1)`, `I_2` sub-box monotonicity);
  * Exact Tier I-Strict unbroken curve patch (`SV-102` `I_H2` vs Reversed-Poisson `SV-91` `I_H2`, strict positive overlap width `η / 4 > 0`, unbroken curve `233/192 - θ - 13η/3`, `I_H2` sub-box monotonicity);
  * Unconditional `ℝ` certification of BOTH new cofactor records:
    - Tier I-Strict `a_GL2^{O2} = (137 exp(-1/4) - 41) / 192 ∈ (3421651/10⁷, 3421652/10⁷)`,
      beating `SV-102` by `> 1275/10⁶` and proving the EXACT `1/3` Kim–Sarnak gap closure
      identity `a_SV98 - a_GL2_O2 = (1/3) * (a_SV98 - a_Selb)`;
    - Tier 0 `a_Tier0^{O2} = (17 exp(-1/8) (75/68)^(2/7) - 10) / 15 ∈ (3618910/10⁷, 3618911/10⁷)`,
      beating `SV-98` (`> 3673267/10⁷`) by `> 5435/10⁶`;
  * Exact prime-`q` Heath-Brown cap `12/11 < 233/192` (`gap = 259/2112`) and Buchstab lock algebra.
- **Objective O3 (Smoothed Selberg Exact `C_4 = 3/4` & Top-Shell Countermodel Algebra):**
  * Exact rational Laurent identity `(1 + 2 x) - (1 + x)^3 (1 - x) = 2 x^3 + x^4`, exact
    5-pole `z₄`-residue algebra, and exact constants `C₂ = 1, C₃ = 3/4, I_A = -1/4, I_B = 0, C₄ = 3/4, 4 C₄ = 3`;
  * Exact 4-variable Selberg Euler factor identity `E_p(x₁, x₂, x₃, x₄)` with `H_p(0, 0, 0, 0) = 1`
    and exact 2-variable singular-series local Euler identities;
  * Exact finite-group top-shell parity countermodels (scaled `-ρ`, unit-circle exact-energy
    `(-ρ + i √(1 - ρ²))`, and flat-amplitude super-GRH model) proving exact Parseval energy,
    exact sub-top vanishing, and exact complete annihilation `-U₁ = U₀`.
-/

open Finset

namespace IntegerParity.Rough.SV110SplitYAndCofactor

/-! ## Private Real-Analytic Taylor Helpers (`Real.exp_bound` & `atanh` 4-term `Real.log` brackets) -/

private lemma exp_lt_of_taylor {x c : ℝ} {n : ℕ} (hx : |x| ≤ 1) (hn : 0 < n)
    (h : (∑ m ∈ Finset.range n, x ^ m / (Nat.factorial m : ℝ)) +
      |x| ^ n * ((n.succ : ℝ) / ((Nat.factorial n : ℝ) * (n : ℝ))) < c) :
    Real.exp x < c := by
  have hb := Real.exp_bound (x := x) (n := n) hx hn
  have h2 := (abs_le.mp hb).2
  linarith

private lemma lt_exp_of_taylor {x c : ℝ} {n : ℕ} (hx : |x| ≤ 1) (hn : 0 < n)
    (h : c < (∑ m ∈ Finset.range n, x ^ m / (Nat.factorial m : ℝ)) -
      |x| ^ n * ((n.succ : ℝ) / ((Nat.factorial n : ℝ) * (n : ℝ)))) :
    c < Real.exp x := by
  have hb := Real.exp_bound (x := x) (n := n) hx hn
  have h1 := (abs_le.mp hb).1
  linarith

private noncomputable def atanhPoly (z : ℝ) : ℝ :=
  2 * (z + z ^ 3 / 3 + z ^ 5 / 5 + z ^ 7 / 7)

private lemma hasDerivAt_atanhPoly (t : ℝ) :
    HasDerivAt atanhPoly (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6)) t := by
  have ha := (hasDerivAt_id t).add ((hasDerivAt_pow 3 t).div_const 3)
  have hb := ha.add ((hasDerivAt_pow 5 t).div_const 5)
  have hc := hb.add ((hasDerivAt_pow 7 t).div_const 7)
  have hd := hc.const_mul 2
  convert hd using 1
  · ext x; simp [atanhPoly]
  · ring

private lemma nonneg_on_Icc_of_deriv {f : ℝ → ℝ} {z : ℝ} (hz : 0 ≤ z) (h0 : f 0 = 0)
    (hd : ∀ t ∈ Set.Icc 0 z, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt f d t) :
    0 ≤ f z := by
  have hm : MonotoneOn f (Set.Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
    · intro t ht
      obtain ⟨_, _, h⟩ := hd t ht
      exact h.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_, _, h⟩ := hd t (interior_subset ht)
      exact h.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d, hd0, h⟩ := hd t (interior_subset ht)
      rwa [h.deriv]
  simpa only [h0] using hm (Set.left_mem_Icc.mpr hz) (Set.right_mem_Icc.mpr hz) hz

private lemma atanh_log_bounds {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    atanhPoly z ≤ Real.log ((1 + z) / (1 - z)) ∧
    Real.log ((1 + z) / (1 - z)) ≤ atanhPoly z + 2 * z ^ 9 / (9 * (1 - z ^ 2)) := by
  have hlog_eq : Real.log ((1 + z) / (1 - z)) = Real.log (1 + z) - Real.log (1 - z) :=
    Real.log_div (by linarith) (by linarith)
  have hlog_deriv : ∀ t ∈ Set.Icc 0 z,
      HasDerivAt (fun x : ℝ => Real.log (1 + x) - Real.log (1 - x)) (2 / (1 - t ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hz1
    have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log (by simp; linarith)
      simpa using this
    have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - t)) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log (by simp; linarith)
      simpa using this
    convert h1.sub h2 using 1
    field_simp [show 1 + t ≠ 0 by linarith, show 1 - t ≠ 0 by linarith,
      show 1 - t ^ 2 ≠ 0 by nlinarith]
    ring
  rw [hlog_eq]
  constructor
  · apply sub_nonneg.mp
    apply nonneg_on_Icc_of_deriv hz0 (by norm_num [atanhPoly])
    intro t ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hz1
    have hden_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
    refine ⟨2 * t ^ 8 / (1 - t ^ 2), by positivity, ?_⟩
    convert (hlog_deriv t ht).sub (hasDerivAt_atanhPoly t) using 1
    field_simp [hden_pos.ne']
    ring
  · apply sub_nonneg.mp
    apply nonneg_on_Icc_of_deriv
      (f := fun x => atanhPoly x + 2 * x ^ 9 / (9 * (1 - z ^ 2)) - (Real.log (1 + x) - Real.log (1 - x)))
      hz0 (by norm_num [atanhPoly])
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have htz : t ≤ z := ht.2
    have hden_z : 0 < 1 - z ^ 2 := by nlinarith
    have hden_t : 0 < 1 - t ^ 2 := by nlinarith
    have hnum_nn : 0 ≤ 2 * t ^ 8 * (z ^ 2 - t ^ 2) / ((1 - z ^ 2) * (1 - t ^ 2)) := by
      have hzt : 0 ≤ z ^ 2 - t ^ 2 := by nlinarith
      positivity
    refine ⟨2 * t ^ 8 * (z ^ 2 - t ^ 2) / ((1 - z ^ 2) * (1 - t ^ 2)), hnum_nn, ?_⟩
    have hterm : HasDerivAt (fun x : ℝ => 2 * x ^ 9 / (9 * (1 - z ^ 2)))
        (2 * t ^ 8 / (1 - z ^ 2)) t := by
      have := ((hasDerivAt_pow 9 t).const_mul 2).div_const (9 * (1 - z ^ 2))
      convert this using 1
      field_simp [hden_z.ne']
      ring
    convert ((hasDerivAt_atanhPoly t).add hterm).sub (hlog_deriv t ht) using 1
    field_simp [hden_z.ne', hden_t.ne']
    ring

private lemma log_small_ratios_bounds :
    ((1177830356 / 10000000000 : ℝ) < Real.log (9 / 8) ∧
      Real.log (9 / 8) < (1177830357 / 10000000000 : ℝ)) ∧
    ((237165266 / 10000000000 : ℝ) < Real.log (128 / 125) ∧
      Real.log (128 / 125) < (237165267 / 10000000000 : ℝ)) ∧
    ((1335313926 / 10000000000 : ℝ) < Real.log (8 / 7) ∧
      Real.log (8 / 7) < (1335313927 / 10000000000 : ℝ)) ∧
    ((870113769 / 10000000000 : ℝ) < Real.log (12 / 11) ∧
      Real.log (12 / 11) < (870113770 / 10000000000 : ℝ)) ∧
    ((540672212 / 10000000000 : ℝ) < Real.log (19 / 18) ∧
      Real.log (19 / 18) < (540672213 / 10000000000 : ℝ)) ∧
    ((714589639 / 10000000000 : ℝ) < Real.log (29 / 27) ∧
      Real.log (29 / 27) < (714589640 / 10000000000 : ℝ)) := by
  have h1 := atanh_log_bounds (z := (1 / 17 : ℝ)) (by norm_num) (by norm_num)
  have h2 := atanh_log_bounds (z := (3 / 253 : ℝ)) (by norm_num) (by norm_num)
  have h3 := atanh_log_bounds (z := (1 / 15 : ℝ)) (by norm_num) (by norm_num)
  have h4 := atanh_log_bounds (z := (1 / 23 : ℝ)) (by norm_num) (by norm_num)
  have h5 := atanh_log_bounds (z := (1 / 37 : ℝ)) (by norm_num) (by norm_num)
  have h6 := atanh_log_bounds (z := (1 / 28 : ℝ)) (by norm_num) (by norm_num)
  have e1 : ((1 + 1 / 17 : ℝ) / (1 - 1 / 17)) = 9 / 8 := by norm_num
  have e2 : ((1 + 3 / 253 : ℝ) / (1 - 3 / 253)) = 128 / 125 := by norm_num
  have e3 : ((1 + 1 / 15 : ℝ) / (1 - 1 / 15)) = 8 / 7 := by norm_num
  have e4 : ((1 + 1 / 23 : ℝ) / (1 - 1 / 23)) = 12 / 11 := by norm_num
  have e5 : ((1 + 1 / 37 : ℝ) / (1 - 1 / 37)) = 19 / 18 := by norm_num
  have e6 : ((1 + 1 / 28 : ℝ) / (1 - 1 / 28)) = 29 / 27 := by norm_num
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4; rw [e5] at h5; rw [e6] at h6
  refine ⟨⟨lt_of_lt_of_le (by norm_num [atanhPoly]) h1.1, lt_of_le_of_lt h1.2 (by norm_num [atanhPoly])⟩,
    ⟨lt_of_lt_of_le (by norm_num [atanhPoly]) h2.1, lt_of_le_of_lt h2.2 (by norm_num [atanhPoly])⟩,
    ⟨lt_of_lt_of_le (by norm_num [atanhPoly]) h3.1, lt_of_le_of_lt h3.2 (by norm_num [atanhPoly])⟩,
    ⟨lt_of_lt_of_le (by norm_num [atanhPoly]) h4.1, lt_of_le_of_lt h4.2 (by norm_num [atanhPoly])⟩,
    ⟨lt_of_lt_of_le (by norm_num [atanhPoly]) h5.1, lt_of_le_of_lt h5.2 (by norm_num [atanhPoly])⟩,
    ⟨lt_of_lt_of_le (by norm_num [atanhPoly]) h6.1, lt_of_le_of_lt h6.2 (by norm_num [atanhPoly])⟩⟩

private lemma log_small_primes_identities :
    Real.log (9 / 8 : ℝ) = 2 * Real.log 3 - 3 * Real.log 2 ∧
    Real.log (128 / 125 : ℝ) = 7 * Real.log 2 - 3 * Real.log 5 ∧
    Real.log (8 / 7 : ℝ) = 3 * Real.log 2 - Real.log 7 ∧
    Real.log (12 / 11 : ℝ) = 2 * Real.log 2 + Real.log 3 - Real.log 11 ∧
    Real.log (19 / 18 : ℝ) = Real.log 19 - Real.log 2 - 2 * Real.log 3 ∧
    Real.log (29 / 27 : ℝ) = Real.log 29 - 3 * Real.log 3 ∧
    Real.log (5 / 4 : ℝ) = (Real.log 2 - Real.log (128 / 125)) / 3 := by
  have h9 : (9 : ℝ) = 3 ^ (2 : ℕ) := by norm_num
  have h8 : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
  have h125 : (125 : ℝ) = 5 ^ (3 : ℕ) := by norm_num
  have h128 : (128 : ℝ) = 2 ^ (7 : ℕ) := by norm_num
  have h12 : (12 : ℝ) = 2 ^ (2 : ℕ) * 3 := by norm_num
  have h18 : (18 : ℝ) = 2 * 3 ^ (2 : ℕ) := by norm_num
  have h27 : (27 : ℝ) = 3 ^ (3 : ℕ) := by norm_num
  have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
  have h2_id : Real.log (128 / 125 : ℝ) = 7 * Real.log 2 - 3 * Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), h128, h125, Real.log_pow, Real.log_pow]
    norm_num
  refine ⟨?_, h2_id, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.log_div (by norm_num) (by norm_num), h9, h8, Real.log_pow, Real.log_pow]
    norm_num
  · rw [Real.log_div (by norm_num) (by norm_num), h8, Real.log_pow]
    norm_num
  · rw [Real.log_div (by norm_num) (by norm_num), h12, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  · rw [Real.log_div (by norm_num) (by norm_num), h18, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
    ring
  · rw [Real.log_div (by norm_num) (by norm_num), h27, Real.log_pow]
    norm_num
  · rw [Real.log_div (by norm_num) (by norm_num), h4, Real.log_pow, h2_id]
    norm_num
    ring

/-! ## 1. Objective O1: Split-Y 2-Stage Dispersion Breaking `c_H = 2` (Tier 0 & Tier I-Strict) -/

/-- Exact Tier 0 Split-Y Pure Weil distribution level `θ₁^{Tier0,Y}(u)` on `[1/3, 1/2)`. -/
def thetaTier0Y (u : ℚ) : ℚ :=
  min (1 - u) ((4 + 2 * u) / 9)

/-- Exact closed-form Tier 0 Split-Y integral constant `c_H^{Tier0,Y}` from `SV-110` Theorem O1-A. -/
noncomputable def cHTier0Y : ℝ :=
  (1 / 6 + Real.log 2 - (11 / 4) * Real.log 3 + (5 / 4) * Real.log 5 + (3 / 4) * Real.log 7) /
    Real.log 2

/-- Theorem O1-A(1) (Tier 0 Split-Y Pure Weil curve, peak, strict beat over `1/2`, Lipschitz
continuity, and uniform Weil sub-box bound):
- Exact piecewise formula: `(4 + 2 u)/9` on `u ≤ 5/11` and `1 - u` on `5/11 ≤ u`;
- Exact peak `(5/11, 6/11)` and global maximum `thetaTier0Y u ≤ 6/11` for ALL `u : ℚ`;
- Strictly exceeds `1/2` across ALL `u ∈ [1/3, 1/2)` (with `thetaTier0Y (1/3) = 14/27 > 1/2`,
  `thetaTier0Y (1/2) = 1/2`);
- Global 1-Lipschitz continuity `|thetaTier0Y u₁ - thetaTier0Y u₂| ≤ |u₁ - u₂|`;
- Uniform Weil sub-box monotonicity: `r + (9/2) s + (5/2) u - 2 ≤ 0` and `u + s ≤ 1 - u`
  for all `r ≤ u`, `s ≤ thetaTier0Y u - u`. -/
theorem tier0_splitY_curve_peak_and_lipschitz :
    (∀ u : ℚ, u ≤ 5 / 11 → thetaTier0Y u = (4 + 2 * u) / 9) ∧
    (∀ u : ℚ, 5 / 11 ≤ u → thetaTier0Y u = 1 - u) ∧
    (thetaTier0Y (5 / 11) = 6 / 11 ∧ thetaTier0Y (1 / 3) = 14 / 27 ∧ thetaTier0Y (1 / 2) = 1 / 2) ∧
    (∀ u : ℚ, thetaTier0Y u ≤ 6 / 11) ∧
    (∀ u : ℚ, 1 / 3 ≤ u → u < 1 / 2 → (1 / 2 : ℚ) < thetaTier0Y u) ∧
    (∀ u₁ u₂ : ℚ, |thetaTier0Y u₁ - thetaTier0Y u₂| ≤ |u₁ - u₂|) ∧
    (∀ u r s : ℚ, r ≤ u → s ≤ thetaTier0Y u - u →
      r + (9 / 2) * s + (5 / 2) * u - 2 ≤ 0 ∧ u + s ≤ 1 - u) := by
  refine ⟨?_, ?_, by norm_num [thetaTier0Y], ?_, ?_, ?_, ?_⟩
  · intro u hu
    unfold thetaTier0Y
    exact min_eq_right (by linarith)
  · intro u hu
    unfold thetaTier0Y
    exact min_eq_left (by linarith)
  · intro u
    unfold thetaTier0Y
    rcases le_total u (5 / 11) with hle | hge
    · exact le_trans (min_le_right _ _) (by linarith)
    · exact le_trans (min_le_left _ _) (by linarith)
  · intro u hu0 hu1
    unfold thetaTier0Y
    rw [lt_min_iff]
    exact ⟨by linarith, by linarith⟩
  · intro u₁ u₂
    have hstep : ∀ a b : ℚ, thetaTier0Y a - thetaTier0Y b ≤ |a - b| := by
      intro a b
      unfold thetaTier0Y
      rcases le_total a (5 / 11) with ha | ha <;> rcases le_total b (5 / 11) with hb | hb
      · rw [min_eq_right (by linarith), min_eq_right (by linarith)]
        have h1 : a - b ≤ |a - b| := le_abs_self _
        have h2 : -(a - b) ≤ |a - b| := neg_le_abs _
        linarith
      · rw [min_eq_right (by linarith), min_eq_left (by linarith)]
        have h1 : -(a - b) ≤ |a - b| := neg_le_abs _
        linarith
      · rw [min_eq_left (by linarith), min_eq_right (by linarith)]
        have h1 : a - b ≤ |a - b| := le_abs_self _
        linarith
      · rw [min_eq_left (by linarith), min_eq_left (by linarith)]
        have h1 : -(a - b) ≤ |a - b| := neg_le_abs _
        linarith
    rw [abs_le]
    refine ⟨?_, hstep u₁ u₂⟩
    have hrev := hstep u₂ u₁
    rw [abs_sub_comm] at hrev
    linarith
  · intro u r s hr hs
    have h1 : thetaTier0Y u ≤ 1 - u := min_le_left _ _
    have h2 : thetaTier0Y u ≤ (4 + 2 * u) / 9 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩

/-- Theorem O1-A(2) (Unconditional real-analytic certification of `c_H^{Tier0,Y} < 2` and the
first Tier 0 strictly positive `α_*^opt(w_-) > 0`):
- Unconditionally in `ℝ`: `1889728/10⁶ < cHTier0Y < 1889729/10⁶`, tightened to
  `18897286/10⁷ < cHTier0Y < 188972862/10⁸`, hence `cHTier0Y < 2`;
- Unconditionally: `58353/10⁶ < 2 / cHTier0Y - 1 < 58354/10⁶`, plus strictly positive
  `w_-`-compatible thresholds at flat peak (`> 1009/10⁵`) and continuous `u = 8.44` (`> 1240/10⁵`);
- Parametric deduction for any certified `c_H` in `(1889728/10⁶, 188972862/10⁸]` (and `> 58352/10⁶`
  from the 6-digit outward-rounded bound `c_H < 1889729/10⁶`). -/
theorem tier0_splitY_cH_and_alpha_cert :
    (1889728 / 1000000 : ℝ) < cHTier0Y ∧
    cHTier0Y < (1889729 / 1000000 : ℝ) ∧
    (18897286 / 10000000 : ℝ) < cHTier0Y ∧
    cHTier0Y < (188972862 / 100000000 : ℝ) ∧
    cHTier0Y < 2 ∧
    (58353 / 1000000 : ℝ) < 2 / cHTier0Y - 1 ∧
    2 / cHTier0Y - 1 < (58354 / 1000000 : ℝ) ∧
    (1009 / 100000 : ℝ) < (190880 / 100000) / cHTier0Y - 1 ∧
    (1240 / 100000 : ℝ) < (191317 / 100000) / cHTier0Y - 1 ∧
    (∀ c_H : ℝ, (1889728 / 1000000 : ℝ) < c_H → c_H < (1889729 / 1000000 : ℝ) →
      c_H < 2 ∧ (58352 / 1000000 : ℝ) < 2 / c_H - 1 ∧ 2 / c_H - 1 < (58354 / 1000000 : ℝ)) ∧
    (∀ c_H : ℝ, (1889728 / 1000000 : ℝ) < c_H → c_H ≤ (188972862 / 100000000 : ℝ) →
      (58353 / 1000000 : ℝ) < 2 / c_H - 1 ∧ 2 / c_H - 1 < (58354 / 1000000 : ℝ)) := by
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hl2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have ⟨⟨h98_lo, h98_hi⟩, ⟨h5_lo, h5_hi⟩, ⟨h7_lo, h7_hi⟩, _, _, _⟩ := log_small_ratios_bounds
  have ⟨hi98, hi5, hi7, _, _, _, _⟩ := log_small_primes_identities
  have hnum_eq :
      1 / 6 + Real.log 2 - (11 / 4) * Real.log 3 + (5 / 4) * Real.log 5 + (3 / 4) * Real.log 7 =
        1 / 6 + (49 / 24) * Real.log 2 - (11 / 8) * Real.log (9 / 8) -
          (5 / 12) * Real.log (128 / 125) - (3 / 4) * Real.log (8 / 7) := by
    rw [hi98, hi5, hi7]
    ring
  have hc_lo7 : (18897286 / 10000000 : ℝ) < cHTier0Y := by
    unfold cHTier0Y
    rw [hnum_eq, lt_div_iff₀ hl2_pos]
    linarith only [hl2_lo, h98_hi, h5_hi, h7_hi]
  have hc_hi8 : cHTier0Y < (188972862 / 100000000 : ℝ) := by
    unfold cHTier0Y
    rw [hnum_eq, div_lt_iff₀ hl2_pos]
    linarith only [hl2_hi, h98_lo, h5_lo, h7_lo]
  have hc_pos : (0 : ℝ) < cHTier0Y := by linarith only [hc_lo7]
  have hdiv_lo : (58353 / 1000000 : ℝ) < 2 / cHTier0Y - 1 := by
    have : (1058353 / 1000000 : ℝ) < 2 / cHTier0Y := by
      rw [lt_div_iff₀ hc_pos]; linarith only [hc_hi8]
    linarith only [this]
  have hdiv_hi : 2 / cHTier0Y - 1 < (58354 / 1000000 : ℝ) := by
    have : 2 / cHTier0Y < (1058354 / 1000000 : ℝ) := by
      rw [div_lt_iff₀ hc_pos]; linarith only [hc_lo7]
    linarith only [this]
  have hflat : (1009 / 100000 : ℝ) < (190880 / 100000) / cHTier0Y - 1 := by
    have : (101009 / 100000 : ℝ) < (190880 / 100000) / cHTier0Y := by
      rw [lt_div_iff₀ hc_pos]; linarith only [hc_hi8]
    linarith only [this]
  have hu844 : (1240 / 100000 : ℝ) < (191317 / 100000) / cHTier0Y - 1 := by
    have : (101240 / 100000 : ℝ) < (191317 / 100000) / cHTier0Y := by
      rw [lt_div_iff₀ hc_pos]; linarith only [hc_hi8]
    linarith only [this]
  refine ⟨by linarith only [hc_lo7], by linarith only [hc_hi8], hc_lo7, hc_hi8,
    by linarith only [hc_hi8], hdiv_lo, hdiv_hi, hflat, hu844, ?_, ?_⟩
  · intro c_H hlo hhi
    have hpos : (0 : ℝ) < c_H := by linarith only [hlo]
    refine ⟨by linarith only [hhi], ?_, ?_⟩
    · have : (1058352 / 1000000 : ℝ) < 2 / c_H := by rw [lt_div_iff₀ hpos]; linarith only [hhi]
      linarith only [this]
    · have : 2 / c_H < (1058354 / 1000000 : ℝ) := by rw [div_lt_iff₀ hpos]; linarith only [hlo]
      linarith only [this]
  · intro c_H hlo hhi
    have hpos : (0 : ℝ) < c_H := by linarith only [hlo]
    refine ⟨?_, ?_⟩
    · have : (1058353 / 1000000 : ℝ) < 2 / c_H := by rw [lt_div_iff₀ hpos]; linarith only [hhi]
      linarith only [this]
    · have : 2 / c_H < (1058354 / 1000000 : ℝ) := by rw [div_lt_iff₀ hpos]; linarith only [hlo]
      linarith only [this]

/-- Exact Tier I-Strict Published `I_H4` 4-segment distribution level `θ₁^{pub,H4}(u)`. -/
def thetaPubH4 (u : ℚ) : ℚ :=
  min (1 - u) (min ((2 + 5 * u) / 7) (min ((6 + 9 * u) / 17) ((5 + 3 * u) / 11)))

/-- Conditional Selberg/Ramanujan `θ = 0` Split-Y benchmark curve `min (1 - u) ((2 + 5 u)/7)`. -/
def thetaCondSplitY (u : ℚ) : ℚ :=
  min (1 - u) ((2 + 5 * u) / 7)

/-- Exact closed-form Tier I-Strict Published `I_H4` integral constant `c_H^{pub,H4}` from
`SV-110` Theorem O1-B. -/
noncomputable def cHPubH4 : ℝ :=
  (1 / 4 - (13 / 15) * Real.log 2 - (89 / 40) * Real.log 3 - (71 / 30) * Real.log 7 +
    (5 / 2) * Real.log 11 + (19 / 30) * Real.log 19 + (29 / 120) * Real.log 29) / Real.log 2

/-- Theorem O1-B(1) (Tier I-Strict Published `I_H4` 4-segment curve: all 5 vertices, exact
piecewise formulas, global maximum `4/7` at `u = 3/7`, and non-binding Branch 2 `(3 + 4 u)/8`):
- All 5 vertices: `(1/3, 11/21)`, `(4/11, 6/11)`, `(19/48, 9/16)`, `(3/7, 4/7)`, `(1/2, 1/2)`;
- Exact 4-segment branch formulas on `[1/3, 4/11]`, `[4/11, 19/48]`, `[19/48, 3/7]`, `[3/7, 1/2]`;
- Global maximum `thetaPubH4 u ≤ 4/7` for ALL `u : ℚ`, attained at `u = 3/7`;
- Non-binding Branch 2 `(3 + 4 u)/8` strictly exceeds `thetaPubH4 u` on all of `[1/3, 1/2]`. -/
theorem pubH4_curve_vertices_and_peak :
    (thetaPubH4 (1 / 3) = 11 / 21 ∧
      thetaPubH4 (4 / 11) = 6 / 11 ∧
      thetaPubH4 (19 / 48) = 9 / 16 ∧
      thetaPubH4 (3 / 7) = 4 / 7 ∧
      thetaPubH4 (1 / 2) = 1 / 2) ∧
    (∀ u : ℚ, 1 / 3 ≤ u → u ≤ 4 / 11 → thetaPubH4 u = (2 + 5 * u) / 7) ∧
    (∀ u : ℚ, 4 / 11 ≤ u → u ≤ 19 / 48 → thetaPubH4 u = (6 + 9 * u) / 17) ∧
    (∀ u : ℚ, 19 / 48 ≤ u → u ≤ 3 / 7 → thetaPubH4 u = (5 + 3 * u) / 11) ∧
    (∀ u : ℚ, 3 / 7 ≤ u → thetaPubH4 u = 1 - u) ∧
    (∀ u : ℚ, thetaPubH4 u ≤ 4 / 7) ∧
    (∀ u : ℚ, 1 / 3 ≤ u → u ≤ 1 / 2 → thetaPubH4 u < (3 + 4 * u) / 8) := by
  refine ⟨by norm_num [thetaPubH4], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu0 hu1
    unfold thetaPubH4
    rw [min_eq_left (by linarith : (6 + 9 * u) / 17 ≤ (5 + 3 * u) / 11)]
    rw [min_eq_left (by linarith : (2 + 5 * u) / 7 ≤ (6 + 9 * u) / 17)]
    exact min_eq_right (by linarith)
  · intro u hu0 hu1
    unfold thetaPubH4
    rw [min_eq_left (by linarith : (6 + 9 * u) / 17 ≤ (5 + 3 * u) / 11)]
    rw [min_eq_right (by linarith : (6 + 9 * u) / 17 ≤ (2 + 5 * u) / 7)]
    exact min_eq_right (by linarith)
  · intro u hu0 hu1
    unfold thetaPubH4
    rw [min_eq_right (by linarith : (5 + 3 * u) / 11 ≤ (6 + 9 * u) / 17)]
    rw [min_eq_right (by linarith : (5 + 3 * u) / 11 ≤ (2 + 5 * u) / 7)]
    exact min_eq_right (by linarith)
  · intro u hu
    unfold thetaPubH4
    exact min_eq_left (le_min (by linarith) (le_min (by linarith) (by linarith)))
  · intro u
    unfold thetaPubH4
    rcases le_total u (3 / 7) with hle | hge
    · exact le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith)))
    · exact le_trans (min_le_left _ _) (by linarith)
  · intro u hu0 hu1
    unfold thetaPubH4
    rcases le_total u (4 / 11) with h4 | h4
    · exact lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    · rcases le_total u (3 / 7) with h3 | h3
      · exact lt_of_le_of_lt (min_le_right _ _)
          (lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_right _ _) (by linarith)))
      · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

/-- Theorem O1-B(2) (Exact dominance of `thetaPubH4` over `thetaTier0Y` and exact matching with
conditional `θ = 0` on `[1/3, 4/11]`):
- Everywhere on `[1/3, 1/2]`: `thetaTier0Y u ≤ thetaPubH4 u ≤ thetaCondSplitY u`;
- STRICT dominance `thetaTier0Y u < thetaPubH4 u` for ALL `u ∈ [1/3, 5/11)` (and exact equality
  `thetaTier0Y u = 1 - u = thetaPubH4 u` on `[5/11, 1/2]`, where both curves meet the `1 - u` cap!);
- Exact matching `thetaPubH4 u = thetaCondSplitY u` on ALL `u ∈ [1/3, 4/11]` (zero Kim–Sarnak
  or `I_H4` penalty against conditional `θ = 0` on the entire lower third of the band!). -/
theorem pubH4_dominates_tier0_and_matches_theta0 :
    (∀ u : ℚ, 1 / 3 ≤ u → u ≤ 1 / 2 → thetaTier0Y u ≤ thetaPubH4 u) ∧
    (∀ u : ℚ, 1 / 3 ≤ u → u < 5 / 11 → thetaTier0Y u < thetaPubH4 u) ∧
    (∀ u : ℚ, 5 / 11 ≤ u → thetaTier0Y u = 1 - u ∧ thetaPubH4 u = 1 - u) ∧
    (∀ u : ℚ, 1 / 3 ≤ u → u ≤ 4 / 11 → thetaPubH4 u = thetaCondSplitY u) ∧
    (∀ u : ℚ, thetaPubH4 u ≤ thetaCondSplitY u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u hu0 hu1
    unfold thetaTier0Y thetaPubH4
    refine le_min (min_le_left _ _) (le_min ?_ (le_min ?_ ?_))
    · exact le_trans (min_le_right _ _) (by linarith)
    · exact le_trans (min_le_right _ _) (by linarith)
    · exact le_trans (min_le_right _ _) (by linarith)
  · intro u hu0 hu1
    have h0 : thetaTier0Y u = (4 + 2 * u) / 9 := by
      unfold thetaTier0Y
      exact min_eq_right (by linarith)
    rw [h0]
    unfold thetaPubH4
    rw [lt_min_iff, lt_min_iff, lt_min_iff]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro u hu
    refine ⟨?_, ?_⟩
    · unfold thetaTier0Y; exact min_eq_left (by linarith)
    · exact pubH4_curve_vertices_and_peak.2.2.2.2.1 u (by linarith)
  · intro u hu0 hu1
    have h1 := pubH4_curve_vertices_and_peak.2.1 u hu0 hu1
    have h2 : thetaCondSplitY u = (2 + 5 * u) / 7 := by
      unfold thetaCondSplitY
      exact min_eq_right (by linarith)
    rw [h1, h2]
  · intro u
    unfold thetaPubH4 thetaCondSplitY
    exact le_min (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))

/-- Theorem O1-B(3) (Unconditional real-analytic certification of `c_H^{pub,H4} < c_H^{Tier0,Y} < 2`,
first 100% published Tier I-Strict `α_*^opt(w_-) > 0`, and triband `+0.20582` lift):
- Unconditionally in `ℝ`: `1836337/10⁶ < cHPubH4 < 1836338/10⁶`, tightened to
  `18363374/10⁷ < cHPubH4 < 18363375/10⁷`, strictly beating `cHTier0Y` and `2`;
- Unconditionally: `89124/10⁶ < 2 / cHPubH4 - 1 < 89125/10⁶`, flat `w_-` `> 3946/10⁵`,
  continuous opt `u = 8.44` `> 4184/10⁵`, triband `u = 10` lift `> 20582/10⁵`, and
  honest razor miss `(183625/10⁵) / cHPubH4 - 1 < 0` on `W₀ = 30030` hybrid;
- Parametric deduction for any `c_H ≤ 1836338/10⁶` (`c_H > 1836337/10⁶`). -/
theorem pubH4_cH_and_alpha_triband_cert :
    (1836337 / 1000000 : ℝ) < cHPubH4 ∧
    cHPubH4 < (1836338 / 1000000 : ℝ) ∧
    (18363374 / 10000000 : ℝ) < cHPubH4 ∧
    cHPubH4 < (18363375 / 10000000 : ℝ) ∧
    cHPubH4 < cHTier0Y ∧
    (89124 / 1000000 : ℝ) < 2 / cHPubH4 - 1 ∧
    2 / cHPubH4 - 1 < (89125 / 1000000 : ℝ) ∧
    (3946 / 100000 : ℝ) < (190880 / 100000) / cHPubH4 - 1 ∧
    (4184 / 100000 : ℝ) < (191317 / 100000) / cHPubH4 - 1 ∧
    (20582 / 100000 : ℝ) < (221431 / 100000) / cHPubH4 - 1 ∧
    (183625 / 100000 : ℝ) / cHPubH4 - 1 < 0 ∧
    (∀ c_H : ℝ, (1836337 / 1000000 : ℝ) < c_H → c_H ≤ (1836338 / 1000000 : ℝ) →
      (89124 / 1000000 : ℝ) < 2 / c_H - 1 ∧
      2 / c_H - 1 < (89125 / 1000000 : ℝ) ∧
      (20582 / 100000 : ℝ) < (221431 / 100000) / c_H - 1) := by
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hl2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have ⟨⟨h98_lo, h98_hi⟩, _, ⟨h7_lo, h7_hi⟩, ⟨h11_lo, h11_hi⟩, ⟨h19_lo, h19_hi⟩, ⟨h29_lo, h29_hi⟩⟩ :=
    log_small_ratios_bounds
  have ⟨hi98, _, hi7, hi11, hi19, hi29, _⟩ := log_small_primes_identities
  have hnum_eq :
      1 / 4 - (13 / 15) * Real.log 2 - (89 / 40) * Real.log 3 - (71 / 30) * Real.log 7 +
        (5 / 2) * Real.log 11 + (19 / 30) * Real.log 19 + (29 / 120) * Real.log 29 =
        1 / 4 + (16 / 15) * Real.log 2 + (17 / 15) * Real.log (9 / 8) +
          (71 / 30) * Real.log (8 / 7) - (5 / 2) * Real.log (12 / 11) +
          (19 / 30) * Real.log (19 / 18) + (29 / 120) * Real.log (29 / 27) := by
    rw [hi98, hi7, hi11, hi19, hi29]
    ring
  have hc_lo7 : (18363374 / 10000000 : ℝ) < cHPubH4 := by
    unfold cHPubH4
    rw [hnum_eq, lt_div_iff₀ hl2_pos]
    linarith only [hl2_hi, h98_lo, h7_lo, h11_hi, h19_lo, h29_lo]
  have hc_hi7 : cHPubH4 < (18363375 / 10000000 : ℝ) := by
    unfold cHPubH4
    rw [hnum_eq, div_lt_iff₀ hl2_pos]
    linarith only [hl2_lo, h98_hi, h7_hi, h11_lo, h19_hi, h29_hi]
  have hc_pos : (0 : ℝ) < cHPubH4 := by linarith only [hc_lo7]
  have ht0_lo : (1889728 / 1000000 : ℝ) < cHTier0Y := tier0_splitY_cH_and_alpha_cert.1
  have hdiv_lo : (89124 / 1000000 : ℝ) < 2 / cHPubH4 - 1 := by
    have : (1089124 / 1000000 : ℝ) < 2 / cHPubH4 := by rw [lt_div_iff₀ hc_pos]; linarith only [hc_hi7]
    linarith only [this]
  have hdiv_hi : 2 / cHPubH4 - 1 < (89125 / 1000000 : ℝ) := by
    have : 2 / cHPubH4 < (1089125 / 1000000 : ℝ) := by rw [div_lt_iff₀ hc_pos]; linarith only [hc_lo7]
    linarith only [this]
  have hflat : (3946 / 100000 : ℝ) < (190880 / 100000) / cHPubH4 - 1 := by
    have : (103946 / 100000 : ℝ) < (190880 / 100000) / cHPubH4 := by
      rw [lt_div_iff₀ hc_pos]; linarith only [hc_hi7]
    linarith only [this]
  have hu844 : (4184 / 100000 : ℝ) < (191317 / 100000) / cHPubH4 - 1 := by
    have : (104184 / 100000 : ℝ) < (191317 / 100000) / cHPubH4 := by
      rw [lt_div_iff₀ hc_pos]; linarith only [hc_hi7]
    linarith only [this]
  have htri : (20582 / 100000 : ℝ) < (221431 / 100000) / cHPubH4 - 1 := by
    have : (120582 / 100000 : ℝ) < (221431 / 100000) / cHPubH4 := by
      rw [lt_div_iff₀ hc_pos]; linarith only [hc_hi7]
    linarith only [this]
  have hmiss : (183625 / 100000 : ℝ) / cHPubH4 - 1 < 0 := by
    have : (183625 / 100000 : ℝ) / cHPubH4 < 1 := by rw [div_lt_one hc_pos]; linarith only [hc_lo7]
    linarith only [this]
  refine ⟨by linarith only [hc_lo7], by linarith only [hc_hi7], hc_lo7, hc_hi7,
    by linarith only [hc_hi7, ht0_lo], hdiv_lo, hdiv_hi, hflat, hu844, htri, hmiss, ?_⟩
  intro c_H hlo hhi
  have hpos : (0 : ℝ) < c_H := by linarith only [hlo]
  refine ⟨?_, ?_, ?_⟩
  · have : (1089124 / 1000000 : ℝ) < 2 / c_H := by rw [lt_div_iff₀ hpos]; linarith only [hhi]
    linarith only [this]
  · have : 2 / c_H < (1089125 / 1000000 : ℝ) := by rw [div_lt_iff₀ hpos]; linarith only [hlo]
    linarith only [this]
  · have : (120582 / 100000 : ℝ) < (221431 / 100000) / c_H := by rw [lt_div_iff₀ hpos]; linarith only [hhi]
    linarith only [this]

/-- Log-level `r₀`, dual-`k` log-length, and dual-`Δ'` log-length in Split-Y `I_H4` (`SV-110` §1.5). -/
def r0Log (s g d13 eN egood es : ℚ) : ℚ :=
  3 * s - 2 * g - d13 + eN + egood + es

/-- Dual `k'` log-length in Split-Y `I_H4`. -/
def kLog (u r s g cl : ℚ) : ℚ :=
  u + s - r - g - cl

/-- Dual `Δ'` log-length in Split-Y `I_H4`. -/
def dLog (u r s g d13 : ℚ) : ℚ :=
  r + 3 * s - 2 * g - (1 - u) - d13

/-- Holomorphic / Eisenstein (`DI82` Thm 2) large-sieve exponent `F_DI0`. -/
def fDI0 (k d r0 : ℚ) : ℚ :=
  (1 / 2) * max 0 (k - r0) + (1 / 2) * max 0 (d - r0)

/-- Maass Hölder `(2, 4, 4)` (`I_H4`) large-sieve exponent `F_H4`. -/
def fH4 (k d r0 : ℚ) : ℚ :=
  (1 / 2) * max 0 (1 / 2 - r0) + (1 / 4) * max 0 (2 * k - r0) + (1 / 4) * max 0 (2 * d - r0)

/-- Full 8D Split-Y `I_H4` excess exponent `Ex_H4(u; r, s, g, d₁₃, c_ℓ, e_N, e_good, e_s)`
from `SV-110` eq. (1.10) / §1.5 Step 6. -/
def expH4 (u r s g d13 cl eN egood es : ℚ) : ℚ :=
  -u / 2 + r / 2 + (7 / 2) * s - (1 - u) - 4 * g - cl - (3 / 2) * d13 +
    (1 / 2) * max 0 (r + s + d13 - (1 - u)) +
    fH4 (kLog u r s g cl) (dLog u r s g d13) (r0Log s g d13 eN egood es) - (3 / 2) * eN

/-- Theorem O1-B Step 5 (Universal 1-line Holomorphic & Eisenstein dominance `F_DI0 ≤ F_H4`):
1. For ALL `x : ℚ` and `r0 ≥ 0`: `(1/2) max 0 (x - r0) ≤ (1/4) max 0 (2 x - r0)`;
2. Consequently `fDI0 k d r0 ≤ fH4 k d r0` pointwise for ALL `k, d : ℚ` and `r0 ≥ 0`;
3. On every valid Split-Y sub-box (`g ≤ s`, `d13 ≤ s - g`, `0 ≤ eN, egood, es`), `0 ≤ r0Log`,
   so Holomorphic & Eisenstein spectra are universally dominated by `F_H4`. -/
theorem holomorphic_eisenstein_dominance :
    (∀ x r0 : ℚ, 0 ≤ r0 → (1 / 2) * max 0 (x - r0) ≤ (1 / 4) * max 0 (2 * x - r0)) ∧
    (∀ k d r0 : ℚ, 0 ≤ r0 → fDI0 k d r0 ≤ fH4 k d r0) ∧
    (∀ s g d13 eN egood es : ℚ,
      0 ≤ g → g ≤ s → d13 ≤ s - g → 0 ≤ eN → 0 ≤ egood → 0 ≤ es →
      0 ≤ r0Log s g d13 eN egood es) := by
  have h1 : ∀ x r0 : ℚ, 0 ≤ r0 → (1 / 2) * max 0 (x - r0) ≤ (1 / 4) * max 0 (2 * x - r0) := by
    intro x r0 hr0
    rcases le_total 0 (x - r0) with h | h
    · rw [max_eq_right h]
      have h2 : 0 ≤ 2 * x - r0 := by linarith
      rw [max_eq_right h2]
      linarith
    · rw [max_eq_left h]
      have h2 : 0 ≤ max 0 (2 * x - r0) := le_max_left _ _
      linarith
  refine ⟨h1, ?_, ?_⟩
  · intro k d r0 hr0
    unfold fDI0 fH4
    have hk := h1 k r0 hr0
    have hd := h1 d r0 hr0
    have hf1 : 0 ≤ (1 / 2 : ℚ) * max 0 (1 / 2 - r0) := by
      have := le_max_left (0 : ℚ) (1 / 2 - r0); linarith
    linarith
  · intro s g d13 eN egood es hg0 hgs hd13 heN hegood hes
    unfold r0Log
    linarith

private lemma max0_lip_le {a b c : ℚ} (h : a ≤ b + c) (hc : 0 ≤ c) :
    max 0 a ≤ max 0 b + c := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]; linarith
  · rw [max_eq_right ha, max_eq_left hb]; linarith
  · rw [max_eq_left ha, max_eq_right hb]; linarith
  · rw [max_eq_left ha, max_eq_left hb]; linarith

private lemma expH4_le_of_shifts {b1 b2 m1 m2 f11 f12 f21 f22 f31 f32 e1 e2 cm c1 c2 c3 : ℚ}
    (hm : m1 ≤ m2 + cm) (hf1 : f11 ≤ f12 + c1) (hf2 : f21 ≤ f22 + c2) (hf3 : f31 ≤ f32 + c3)
    (hb : b1 - e1 + (1 / 2) * cm + (1 / 2) * c1 + (1 / 4) * c2 + (1 / 4) * c3 ≤ b2 - e2) :
    b1 + (1 / 2) * m1 + ((1 / 2) * f11 + (1 / 4) * f21 + (1 / 4) * f31) - e1 ≤
      b2 + (1 / 2) * m2 + ((1 / 2) * f12 + (1 / 4) * f22 + (1 / 4) * f32) - e2 := by
  linarith

/-- Theorem O1-B Step 6 (Full 8D analytic sub-box monotonicity & uniform non-positivity of
`expH4`, plus `k' = 0` Ramanujan excess `≤ -2/7 < 0`):
1. `expH4` is globally monotone non-increasing in all six auxiliary log-parameters
   `(g, d13, cl, eN, egood, es)` (`expH4 u r s g d13 cl eN egood es ≤ expH4 u r s 0 0 0 0 0 0`
   whenever `0 ≤ g, d13, cl, eN, egood, es`);
2. At `g = d13 = cl = eN = egood = es = 0`, `expH4` is globally monotone non-decreasing in `r`,
   and at `r = u` it is globally monotone non-decreasing in `s`;
3. Across the ENTIRE continuous 8D sub-box `u ∈ [1/3, 1/2]`, `r ≤ u`, `s ≤ thetaPubH4 u - u`,
   `0 ≤ g, d13, cl, eN, egood, es`, we have `expH4 u r s g d13 cl eN egood es ≤ 0`;
4. Simultaneously, the `k' = 0` Ramanujan excess satisfies `2 r + 3 s - (2 - u) ≤ -2/7 < 0`. -/
theorem splitY_8d_subbox_monotonicity_and_bound :
    (∀ u r s g d13 cl eN egood es : ℚ,
      0 ≤ g → 0 ≤ d13 → 0 ≤ cl → 0 ≤ eN → 0 ≤ egood → 0 ≤ es →
      expH4 u r s g d13 cl eN egood es ≤ expH4 u r s 0 0 0 0 0 0) ∧
    (∀ u r₁ r₂ s : ℚ, r₁ ≤ r₂ →
      expH4 u r₁ s 0 0 0 0 0 0 ≤ expH4 u r₂ s 0 0 0 0 0 0) ∧
    (∀ u s₁ s₂ : ℚ, s₁ ≤ s₂ →
      expH4 u u s₁ 0 0 0 0 0 0 ≤ expH4 u u s₂ 0 0 0 0 0 0) ∧
    (∀ u r s g d13 cl eN egood es : ℚ,
      1 / 3 ≤ u → u ≤ 1 / 2 → r ≤ u → s ≤ thetaPubH4 u - u →
      0 ≤ g → 0 ≤ d13 → 0 ≤ cl → 0 ≤ eN → 0 ≤ egood → 0 ≤ es →
      expH4 u r s g d13 cl eN egood es ≤ 0) ∧
    (∀ u r s : ℚ, r ≤ u → s ≤ thetaPubH4 u - u →
      2 * r + 3 * s - (2 - u) ≤ -2 / 7 ∧ 2 * r + 3 * s - (2 - u) < 0) := by
  have haux : ∀ u r s g d13 cl eN egood es : ℚ,
      0 ≤ g → 0 ≤ d13 → 0 ≤ cl → 0 ≤ eN → 0 ≤ egood → 0 ≤ es →
      expH4 u r s g d13 cl eN egood es ≤ expH4 u r s 0 0 0 0 0 0 := by
    intro u r s g d13 cl eN egood es hg hd13 hcl heN hegood hes
    unfold expH4 fH4 kLog dLog r0Log
    have hm : max 0 (r + s + d13 - (1 - u)) ≤ max 0 (r + s + 0 - (1 - u)) + d13 :=
      max0_lip_le (by linarith only []) hd13
    have hf1 : max 0 (1 / 2 - (3 * s - 2 * g - d13 + eN + egood + es)) ≤
        max 0 (1 / 2 - (3 * s - 2 * 0 - 0 + 0 + 0 + 0)) + (2 * g + d13) :=
      max0_lip_le (by linarith only [heN, hegood, hes]) (by linarith only [hg, hd13])
    have hf2 : max 0 (2 * (u + s - r - g - cl) - (3 * s - 2 * g - d13 + eN + egood + es)) ≤
        max 0 (2 * (u + s - r - 0 - 0) - (3 * s - 2 * 0 - 0 + 0 + 0 + 0)) + d13 :=
      max0_lip_le (by linarith only [hcl, heN, hegood, hes]) hd13
    have hf3 : max 0 (2 * (r + 3 * s - 2 * g - (1 - u) - d13) -
          (3 * s - 2 * g - d13 + eN + egood + es)) ≤
        max 0 (2 * (r + 3 * s - 2 * 0 - (1 - u) - 0) - (3 * s - 2 * 0 - 0 + 0 + 0 + 0)) + 0 :=
      max0_lip_le (by linarith only [hg, hd13, heN, hegood, hes]) (le_refl 0)
    exact expH4_le_of_shifts hm hf1 hf2 hf3 (by linarith only [hg, hd13, hcl, heN])
  have hmono_r : ∀ u r₁ r₂ s : ℚ, r₁ ≤ r₂ →
      expH4 u r₁ s 0 0 0 0 0 0 ≤ expH4 u r₂ s 0 0 0 0 0 0 := by
    intro u r₁ r₂ s hr
    unfold expH4 fH4 kLog dLog r0Log
    have hm : max 0 (r₁ + s + 0 - (1 - u)) ≤ max 0 (r₂ + s + 0 - (1 - u)) + 0 :=
      max0_lip_le (by linarith only [hr]) (le_refl 0)
    have hf1 : max 0 (1 / 2 - (3 * s - 2 * 0 - 0 + 0 + 0 + 0)) ≤
        max 0 (1 / 2 - (3 * s - 2 * 0 - 0 + 0 + 0 + 0)) + 0 :=
      max0_lip_le (by linarith only []) (le_refl 0)
    have hf2 : max 0 (2 * (u + s - r₁ - 0 - 0) - (3 * s - 2 * 0 - 0 + 0 + 0 + 0)) ≤
        max 0 (2 * (u + s - r₂ - 0 - 0) - (3 * s - 2 * 0 - 0 + 0 + 0 + 0)) + 2 * (r₂ - r₁) :=
      max0_lip_le (by linarith only []) (by linarith only [hr])
    have hf3 : max 0 (2 * (r₁ + 3 * s - 2 * 0 - (1 - u) - 0) -
          (3 * s - 2 * 0 - 0 + 0 + 0 + 0)) ≤
        max 0 (2 * (r₂ + 3 * s - 2 * 0 - (1 - u) - 0) -
          (3 * s - 2 * 0 - 0 + 0 + 0 + 0)) + 0 :=
      max0_lip_le (by linarith only [hr]) (le_refl 0)
    exact expH4_le_of_shifts hm hf1 hf2 hf3 (by linarith only [hr])
  have hmono_s : ∀ u s₁ s₂ : ℚ, s₁ ≤ s₂ →
      expH4 u u s₁ 0 0 0 0 0 0 ≤ expH4 u u s₂ 0 0 0 0 0 0 := by
    intro u s₁ s₂ hs
    unfold expH4 fH4 kLog dLog r0Log
    have hm : max 0 (u + s₁ + 0 - (1 - u)) ≤ max 0 (u + s₂ + 0 - (1 - u)) + 0 :=
      max0_lip_le (by linarith only [hs]) (le_refl 0)
    have hf1 : max 0 (1 / 2 - (3 * s₁ - 2 * 0 - 0 + 0 + 0 + 0)) ≤
        max 0 (1 / 2 - (3 * s₂ - 2 * 0 - 0 + 0 + 0 + 0)) + 3 * (s₂ - s₁) :=
      max0_lip_le (by linarith only []) (by linarith only [hs])
    have hf2 : max 0 (2 * (u + s₁ - u - 0 - 0) - (3 * s₁ - 2 * 0 - 0 + 0 + 0 + 0)) ≤
        max 0 (2 * (u + s₂ - u - 0 - 0) - (3 * s₂ - 2 * 0 - 0 + 0 + 0 + 0)) + (s₂ - s₁) :=
      max0_lip_le (by linarith only []) (by linarith only [hs])
    have hf3 : max 0 (2 * (u + 3 * s₁ - 2 * 0 - (1 - u) - 0) -
          (3 * s₁ - 2 * 0 - 0 + 0 + 0 + 0)) ≤
        max 0 (2 * (u + 3 * s₂ - 2 * 0 - (1 - u) - 0) -
          (3 * s₂ - 2 * 0 - 0 + 0 + 0 + 0)) + 0 :=
      max0_lip_le (by linarith only [hs]) (le_refl 0)
    exact expH4_le_of_shifts hm hf1 hf2 hf3 (by linarith only [hs])
  refine ⟨haux, hmono_r, hmono_s, ?_, ?_⟩
  · intro u r s g d13 cl eN egood es hu0 hu1 hr hs hg hd13 hcl heN hegood hes
    have h1 := haux u r s g d13 cl eN egood es hg hd13 hcl heN hegood hes
    have h2 := hmono_r u r u s hr
    have h3 := hmono_s u s (thetaPubH4 u - u) hs
    refine le_trans h1 (le_trans h2 (le_trans h3 ?_))
    set s0 := thetaPubH4 u - u
    have hth1 : thetaPubH4 u ≤ 1 - u := min_le_left _ _
    have hth2 : thetaPubH4 u ≤ (2 + 5 * u) / 7 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hth3 : thetaPubH4 u ≤ (6 + 9 * u) / 17 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hth4 : thetaPubH4 u ≤ (5 + 3 * u) / 11 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hth_br2 : thetaPubH4 u < (3 + 4 * u) / 8 :=
      pubH4_curve_vertices_and_peak.2.2.2.2.2.2 u hu0 hu1
    have hth_ge_half : (1 / 2 : ℚ) ≤ thetaPubH4 u := by
      unfold thetaPubH4
      exact le_min (by linarith) (le_min (by linarith) (le_min (by linarith) (by linarith)))
    have hs0_nn : 0 ≤ s0 := by dsimp [s0]; linarith
    unfold expH4 fH4 kLog dLog r0Log
    have hm0 : u + s0 + 0 - (1 - u) ≤ 0 := by dsimp [s0]; linarith
    have hf2_0 : 2 * (u + s0 - u - 0 - 0) - (3 * s0 - 2 * 0 - 0 + 0 + 0 + 0) ≤ 0 := by
      linarith
    rw [max_eq_left hm0, max_eq_left hf2_0]
    rcases le_total 0 (1 / 2 - (3 * s0 - 2 * 0 - 0 + 0 + 0 + 0)) with ha | ha <;>
      rcases le_total 0 (2 * (u + 3 * s0 - 2 * 0 - (1 - u) - 0) -
          (3 * s0 - 2 * 0 - 0 + 0 + 0 + 0)) with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]; dsimp [s0]; linarith only [hth4]
    · rw [max_eq_right ha, max_eq_left hb]; dsimp [s0]; linarith only [hth_br2]
    · rw [max_eq_left ha, max_eq_right hb]; dsimp [s0]; linarith only [hth3]
    · rw [max_eq_left ha, max_eq_left hb]; dsimp [s0]; linarith only [hth2]
  · intro u r s hr hs
    have hmax := pubH4_curve_vertices_and_peak.2.2.2.2.2.1 u
    exact ⟨by linarith, by linarith⟩

/-- Squarefree radical `rad(n) = ∏_{p ∣ n} p` of a positive natural number `n`. -/
def natRad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactorsList.toFinset, p

private lemma prime_dvd_finset_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    {p : ℕ} (hp : p.Prime) : p ∣ ∏ q ∈ S, q ↔ p ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, iff_false]
    intro hd
    have hle := Nat.le_of_dvd (by norm_num) hd
    have h2 := hp.two_le
    omega
  | @insert a s ha ih =>
    have ha_p : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs_p : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert ha, Finset.mem_insert, hp.dvd_mul, ih hs_p]
    constructor
    · rintro (hpa | hps)
      · left
        rcases ha_p.eq_one_or_self_of_dvd p hpa with h1 | hself
        · exact False.elim (hp.ne_one h1)
        · exact hself
      · exact Or.inr hps
    · rintro (rfl | hps)
      · exact Or.inl (dvd_refl p)
      · exact Or.inr hps

private lemma not_prime_sq_dvd_finset_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    {p : ℕ} (hp : p.Prime) : ¬ p ^ 2 ∣ ∏ q ∈ S, q := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    intro hd
    have h1 : p ^ 2 ≤ 1 := Nat.le_of_dvd (by norm_num) hd
    have h2 : 2 ≤ p := hp.two_le
    nlinarith
  | @insert a s ha ih =>
    have ha_p : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs_p : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert ha]
    intro hd
    by_cases hpa : p = a
    · subst hpa
      have hsq : p * p ∣ p * ∏ q ∈ s, q := by simpa [sq] using hd
      have hdvd : p ∣ ∏ q ∈ s, q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hsq
      have hmem : p ∈ s := (prime_dvd_finset_prod_primes hs_p hp).mp hdvd
      exact ha hmem
    · have hcop : Nat.Coprime p a := (Nat.coprime_primes hp ha_p).mpr hpa
      have hcop2 : Nat.Coprime (p ^ 2) a := hcop.pow_left 2
      have hdvd : p ^ 2 ∣ ∏ q ∈ s, q := hcop2.dvd_of_dvd_mul_left hd
      exact ih hs_p hdvd

/-- Theorem O1-B Step 1 (Exact non-squarefree radical coprimality `ℓ** = rad(ℓ*)/gcd(rad(ℓ*), r_new')`):
1. For every `a > 0`, `natRad a > 0`, `p ∣ natRad a ↔ p ∣ a` for every prime `p`, and no prime
   square divides `natRad a`;
2. For ALL `a > 0` and ALL `b : ℕ`, `Nat.Coprime (natRad a / Nat.gcd (natRad a) b) b`;
3. Exact Möbius coprimality equivalence: for `0 < lstar`, `Coprime lstar s2star`, `Coprime rnew s2star`,
   setting `lss := natRad lstar / Nat.gcd (natRad lstar) rnew` yields `Coprime lss rnew`,
   `Coprime lss s2star`, and `∀ m1, Coprime m1 (rnew * lstar * s2star) ↔ Coprime m1 rnew ∧ Coprime m1 (lss * s2star)`;
4. Explicit counterexample `(rnew, lstar, s2star) = (15, 9, 7)` where the naive `lstar / gcd(lstar, rnew)`
   has `gcd = 3 ≠ 1`, while `natRad 9 = 3` gives `lss = 1`. -/
theorem non_squarefree_radical_coprimality :
    (∀ a : ℕ, 0 < a →
      0 < natRad a ∧
      (∀ p : ℕ, p.Prime → (p ∣ natRad a ↔ p ∣ a)) ∧
      (∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ natRad a)) ∧
    (∀ a b : ℕ, 0 < a → Nat.Coprime (natRad a / Nat.gcd (natRad a) b) b) ∧
    (∀ rnew lstar s2star : ℕ, 0 < lstar →
      Nat.Coprime lstar s2star → Nat.Coprime rnew s2star →
      let lss := natRad lstar / Nat.gcd (natRad lstar) rnew
      Nat.Coprime lss rnew ∧ Nat.Coprime lss s2star ∧
      ∀ m1 : ℕ, Nat.Coprime m1 (rnew * lstar * s2star) ↔
        Nat.Coprime m1 rnew ∧ Nat.Coprime m1 (lss * s2star)) ∧
    (Nat.gcd (9 / Nat.gcd 9 15) 15 = 3 ∧ natRad 9 / Nat.gcd (natRad 9) 15 = 1) := by
  have hrad_props : ∀ a : ℕ, 0 < a →
      0 < natRad a ∧
      (∀ p : ℕ, p.Prime → (p ∣ natRad a ↔ p ∣ a)) ∧
      (∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ natRad a) := by
    intro a ha
    have hmem_prime : ∀ q ∈ a.primeFactorsList.toFinset, q.Prime := by
      intro q hq
      exact Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp hq)
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.prod_pos fun q hq => (hmem_prime q hq).pos
    · intro p hp
      unfold natRad
      rw [prime_dvd_finset_prod_primes hmem_prime hp, List.mem_toFinset,
        Nat.mem_primeFactorsList (Nat.ne_of_gt ha)]
      exact ⟨fun h => h.2, fun hd => ⟨hp, hd⟩⟩
    · intro p hp
      exact not_prime_sq_dvd_finset_prod_primes hmem_prime hp
  have hcop : ∀ a b : ℕ, 0 < a → Nat.Coprime (natRad a / Nat.gcd (natRad a) b) b := by
    intro a b ha
    have ⟨_, _, hsqf⟩ := hrad_props a ha
    by_contra hnc
    have hne1 : Nat.gcd (natRad a / Nat.gcd (natRad a) b) b ≠ 1 := hnc
    set g := Nat.gcd (natRad a / Nat.gcd (natRad a) b) b
    have hp : g.minFac.Prime := Nat.minFac_prime hne1
    have hpg : g.minFac ∣ g := Nat.minFac_dvd g
    have hp1 : g.minFac ∣ natRad a / Nat.gcd (natRad a) b := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hp_b : g.minFac ∣ b := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hdiv_dvd : natRad a / Nat.gcd (natRad a) b ∣ natRad a :=
      Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have hp_rad : g.minFac ∣ natRad a := dvd_trans hp1 hdiv_dvd
    have hp_g : g.minFac ∣ Nat.gcd (natRad a) b := Nat.dvd_gcd hp_rad hp_b
    have hmul : g.minFac * g.minFac ∣ (natRad a / Nat.gcd (natRad a) b) * Nat.gcd (natRad a) b :=
      mul_dvd_mul hp1 hp_g
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at hmul
    exact hsqf g.minFac hp (by simpa [sq] using hmul)
  have hrad9 : natRad 9 = 3 := by
    have hpos : 0 < natRad 9 := (hrad_props 9 (by norm_num)).1
    have hprime_dvd : ∀ p : ℕ, p.Prime → (p ∣ natRad 9 ↔ p = 3) := by
      intro p hp
      rw [(hrad_props 9 (by norm_num)).2.1 p hp]
      constructor
      · intro hd
        have h33 : (9 : ℕ) = 3 * 3 := by norm_num
        rw [h33] at hd
        rcases hp.dvd_mul.mp hd with h | h <;>
          rcases Nat.prime_three.eq_one_or_self_of_dvd p h with h1 | h3
        · exact False.elim (hp.ne_one h1)
        · exact h3
        · exact False.elim (hp.ne_one h1)
        · exact h3
      · rintro rfl; norm_num
    have h3 : 3 ∣ natRad 9 := (hprime_dvd 3 Nat.prime_three).mpr rfl
    obtain ⟨k, hk⟩ := h3
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp at hk; omega
      · exact hk0
    have hk1 : k = 1 := by
      by_contra hne
      have hkp : k.minFac.Prime := Nat.minFac_prime hne
      have hk_dvd : k.minFac ∣ k := Nat.minFac_dvd k
      have hr_dvd : k.minFac ∣ natRad 9 := dvd_trans hk_dvd ⟨3, by linarith⟩
      have heq3 : k.minFac = 3 := (hprime_dvd _ hkp).mp hr_dvd
      have h9dvd : 3 ^ 2 ∣ natRad 9 := by
        rw [hk, sq]
        exact mul_dvd_mul_left 3 (heq3 ▸ hk_dvd)
      exact (hrad_props 9 (by norm_num)).2.2 3 Nat.prime_three h9dvd
    omega
  refine ⟨hrad_props, hcop, ?_, ?_⟩
  · intro rnew lstar s2star hlstar hls hrs lss
    have hlss_r : Nat.Coprime lss rnew := hcop lstar rnew hlstar
    have hlss_rad : lss ∣ natRad lstar := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have hlss_s2 : Nat.Coprime lss s2star := by
      by_contra hnc
      set g := Nat.gcd lss s2star
      have hp : g.minFac.Prime := Nat.minFac_prime hnc
      have hpg : g.minFac ∣ g := Nat.minFac_dvd g
      have hp_lss : g.minFac ∣ lss := dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hp_s2 : g.minFac ∣ s2star := dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have hp_lstar : g.minFac ∣ lstar :=
        ((hrad_props lstar hlstar).2.1 _ hp).mp (dvd_trans hp_lss hlss_rad)
      have h1 : g.minFac ∣ Nat.gcd lstar s2star := Nat.dvd_gcd hp_lstar hp_s2
      rw [hls.gcd_eq_one] at h1
      have hle := Nat.le_of_dvd (by norm_num) h1
      have h2 := hp.two_le
      omega
    refine ⟨hlss_r, hlss_s2, ?_⟩
    intro m1
    have hcop_iff_prime : ∀ x y : ℕ, Nat.Coprime x y ↔ ∀ p : ℕ, p.Prime → ¬ (p ∣ x ∧ p ∣ y) := by
      intro x y
      constructor
      · intro h p hp ⟨hpx, hpy⟩
        have h1 : p ∣ Nat.gcd x y := Nat.dvd_gcd hpx hpy
        rw [h.gcd_eq_one] at h1
        have hle := Nat.le_of_dvd (by norm_num) h1
        have h2 := hp.two_le
        omega
      · intro h
        by_contra hnc
        have hp : (Nat.gcd x y).minFac.Prime := Nat.minFac_prime hnc
        have hd := Nat.minFac_dvd (Nat.gcd x y)
        exact h _ hp ⟨dvd_trans hd (Nat.gcd_dvd_left _ _), dvd_trans hd (Nat.gcd_dvd_right _ _)⟩
    rw [hcop_iff_prime, hcop_iff_prime, hcop_iff_prime]
    constructor
    · intro h
      refine ⟨fun p hp ⟨hpm, hpr⟩ =>
          h p hp ⟨hpm, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpr lstar) s2star⟩,
        fun p hp ⟨hpm, hp_ls⟩ => ?_⟩
      rcases hp.dvd_mul.mp hp_ls with hp_lss | hp_s2
      · have hp_lstar : p ∣ lstar :=
          ((hrad_props lstar hlstar).2.1 p hp).mp (dvd_trans hp_lss hlss_rad)
        exact h p hp ⟨hpm, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp_lstar rnew) s2star⟩
      · exact h p hp ⟨hpm, dvd_mul_of_dvd_right hp_s2 (rnew * lstar)⟩
    · rintro ⟨hr, hls2⟩ p hp ⟨hpm, hp_all⟩
      rcases hp.dvd_mul.mp hp_all with hp_rl | hp_s2
      · rcases hp.dvd_mul.mp hp_rl with hp_r | hp_l
        · exact hr p hp ⟨hpm, hp_r⟩
        · have hp_rad : p ∣ natRad lstar := ((hrad_props lstar hlstar).2.1 p hp).mpr hp_l
          by_cases hpr : p ∣ rnew
          · exact hr p hp ⟨hpm, hpr⟩
          · have hng : ¬ p ∣ Nat.gcd (natRad lstar) rnew := fun hg =>
              hpr (dvd_trans hg (Nat.gcd_dvd_right _ _))
            have hmul : lss * Nat.gcd (natRad lstar) rnew = natRad lstar :=
              Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
            rw [← hmul] at hp_rad
            rcases hp.dvd_mul.mp hp_rad with hp_lss | hp_g
            · exact hls2 p hp ⟨hpm, dvd_mul_of_dvd_left hp_lss s2star⟩
            · exact hng hp_g
      · exact hls2 p hp ⟨hpm, dvd_mul_of_dvd_right hp_s2 lss⟩
  · refine ⟨by norm_num, ?_⟩
    rw [hrad9]
    norm_num

private lemma extract_prime_pow (p : ℕ) (hp : p.Prime) :
    ∀ n : ℕ, 0 < n → ∃ e m : ℕ, n = p ^ e * m ∧ ¬ p ∣ m := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hd : p ∣ n
    · obtain ⟨k, rfl⟩ := hd
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at hn
        · exact hk
      have hlt : k < p * k := by
        have h2 := hp.two_le
        nlinarith only [h2, hk0]
      obtain ⟨e, m, heq, hnd⟩ := ih k hlt hk0
      refine ⟨e + 1, m, ?_, hnd⟩
      rw [pow_succ', mul_assoc, ← heq]
    · exact ⟨0, n, by simp, hd⟩

private lemma totient_gcd_mul_totient_lcm :
    ∀ a b : ℕ, Nat.totient (Nat.gcd a b) * Nat.totient (Nat.lcm a b) =
      Nat.totient a * Nat.totient b := by
  intro a b
  have hgen : ∀ s a b : ℕ, a + b = s →
      Nat.totient (Nat.gcd a b) * Nat.totient (Nat.lcm a b) =
        Nat.totient a * Nat.totient b := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro a b hs
      rcases Nat.eq_zero_or_pos a with rfl | ha0
      · simp
      rcases Nat.eq_zero_or_pos b with rfl | hb0
      · simp
      by_cases ha1 : a = 1
      · subst ha1; simp
      by_cases hb1 : b = 1
      · subst hb1; simp
      set p := a.minFac
      have hp : p.Prime := Nat.minFac_prime ha1
      obtain ⟨e₁, a', ha_eq, hpa'⟩ := extract_prime_pow p hp a ha0
      obtain ⟨e₂, b', hb_eq, hpb'⟩ := extract_prime_pow p hp b hb0
      have he1_pos : 0 < e₁ := by
        by_contra h0
        have he10 : e₁ = 0 := by omega
        subst he10
        simp only [pow_zero, one_mul] at ha_eq
        exact hpa' (ha_eq ▸ Nat.minFac_dvd a)
      have ha'_pos : 0 < a' := by
        rcases Nat.eq_zero_or_pos a' with rfl | h
        · simp at ha_eq; omega
        · exact h
      have hb'_pos : 0 < b' := by
        rcases Nat.eq_zero_or_pos b' with rfl | h
        · simp at hb_eq; omega
        · exact h
      have hpe1_ge2 : 2 ≤ p ^ e₁ := by
        have h1 : p ^ 1 ≤ p ^ e₁ := Nat.pow_le_pow_right hp.pos he1_pos
        rw [pow_one] at h1
        exact le_trans hp.two_le h1
      have ha'_lt : a' < a := by nlinarith only [ha_eq, hpe1_ge2, ha'_pos]
      have hb'_le : b' ≤ b := by
        have h1 : 1 ≤ p ^ e₂ := Nat.one_le_pow _ _ hp.pos
        nlinarith only [hb_eq, h1]
      have hcop_a : Nat.Coprime (p ^ e₁) a' :=
        (hp.coprime_iff_not_dvd.mpr hpa').pow_left e₁
      have hcop_b : Nat.Coprime (p ^ e₂) b' :=
        (hp.coprime_iff_not_dvd.mpr hpb').pow_left e₂
      have hcop_ab' : ∀ k : ℕ, Nat.Coprime (p ^ k) (Nat.gcd a' b') := fun k =>
        (hp.coprime_iff_not_dvd.mpr fun hd => hpa' (dvd_trans hd (Nat.gcd_dvd_left _ _))).pow_left k
      have hcop_lcm' : ∀ k : ℕ, Nat.Coprime (p ^ k) (Nat.lcm a' b') := fun k =>
        (hp.coprime_iff_not_dvd.mpr fun hd => by
          have hd2 : p ∣ a' * b' := dvd_trans hd (Nat.lcm_dvd (dvd_mul_right a' b') (dvd_mul_left b' a'))
          rcases hp.dvd_mul.mp hd2 with h | h
          · exact hpa' h
          · exact hpb' h).pow_left k
      have hgcd_eq : Nat.gcd a b = p ^ min e₁ e₂ * Nat.gcd a' b' := by
        apply Nat.dvd_antisymm
        · set G := Nat.gcd a b
          have hG0 : 0 < G := Nat.gcd_pos_of_pos_left b ha0
          obtain ⟨eG, G', hG_eq, hpG'⟩ := extract_prime_pow p hp G hG0
          have hGa : p ^ eG * G' ∣ p ^ e₁ * a' := by
            rw [← hG_eq, ← ha_eq]; exact Nat.gcd_dvd_left a b
          have hGb : p ^ eG * G' ∣ p ^ e₂ * b' := by
            rw [← hG_eq, ← hb_eq]; exact Nat.gcd_dvd_right a b
          have heG_le1 : eG ≤ e₁ := by
            have h1 : p ^ eG ∣ p ^ e₁ * a' := dvd_trans (dvd_mul_right _ _) hGa
            have h2 : p ^ eG ∣ p ^ e₁ :=
              ((hp.coprime_iff_not_dvd.mpr hpa').pow_left eG).dvd_of_dvd_mul_right h1
            exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h2
          have heG_le2 : eG ≤ e₂ := by
            have h1 : p ^ eG ∣ p ^ e₂ * b' := dvd_trans (dvd_mul_right _ _) hGb
            have h2 : p ^ eG ∣ p ^ e₂ :=
              ((hp.coprime_iff_not_dvd.mpr hpb').pow_left eG).dvd_of_dvd_mul_right h1
            exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h2
          have hG'a : G' ∣ a' := by
            have h1 : G' ∣ p ^ e₁ * a' := dvd_trans (dvd_mul_left _ _) hGa
            exact ((hp.coprime_iff_not_dvd.mpr hpG').symm.pow_right e₁).dvd_of_dvd_mul_left h1
          have hG'b : G' ∣ b' := by
            have h1 : G' ∣ p ^ e₂ * b' := dvd_trans (dvd_mul_left _ _) hGb
            exact ((hp.coprime_iff_not_dvd.mpr hpG').symm.pow_right e₂).dvd_of_dvd_mul_left h1
          rw [hG_eq]
          exact mul_dvd_mul (Nat.pow_dvd_pow p (le_min heG_le1 heG_le2)) (Nat.dvd_gcd hG'a hG'b)
        · rw [ha_eq, hb_eq]
          exact Nat.dvd_gcd
            (mul_dvd_mul (Nat.pow_dvd_pow p (min_le_left _ _)) (Nat.gcd_dvd_left _ _))
            (mul_dvd_mul (Nat.pow_dvd_pow p (min_le_right _ _)) (Nat.gcd_dvd_right _ _))
      have hlcm_eq : Nat.lcm a b = p ^ max e₁ e₂ * Nat.lcm a' b' := by
        have hmul_ab := Nat.gcd_mul_lcm a b
        have hmul_ab' := Nat.gcd_mul_lcm a' b'
        have hpow_add : p ^ min e₁ e₂ * p ^ max e₁ e₂ = p ^ e₁ * p ^ e₂ := by
          rcases le_total e₁ e₂ with hle | hge
          · rw [min_eq_left hle, max_eq_right hle]
          · rw [min_eq_right hge, max_eq_left hge, mul_comm]
        have hgcd_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha0
        apply Nat.eq_of_mul_eq_mul_left hgcd_pos
        rw [hmul_ab, hgcd_eq]
        calc
          a * b = (p ^ e₁ * a') * (p ^ e₂ * b') := by rw [ha_eq, hb_eq]
          _ = (p ^ e₁ * p ^ e₂) * (a' * b') := by ring
          _ = (p ^ min e₁ e₂ * p ^ max e₁ e₂) * (Nat.gcd a' b' * Nat.lcm a' b') := by
                rw [hpow_add, hmul_ab']
          _ = p ^ min e₁ e₂ * Nat.gcd a' b' * (p ^ max e₁ e₂ * Nat.lcm a' b') := by ring
      have hih := ih (a' + b') (by omega) a' b' rfl
      rw [hgcd_eq, hlcm_eq, ha_eq, hb_eq,
        Nat.totient_mul (hcop_ab' _), Nat.totient_mul (hcop_lcm' _),
        Nat.totient_mul hcop_a, Nat.totient_mul hcop_b]
      have hptot : Nat.totient (p ^ min e₁ e₂) * Nat.totient (p ^ max e₁ e₂) =
          Nat.totient (p ^ e₁) * Nat.totient (p ^ e₂) := by
        rcases le_total e₁ e₂ with hle | hge
        · rw [min_eq_left hle, max_eq_right hle]
        · rw [min_eq_right hge, max_eq_left hge, mul_comm]
      calc
        Nat.totient (p ^ min e₁ e₂) * Nat.totient (Nat.gcd a' b') *
            (Nat.totient (p ^ max e₁ e₂) * Nat.totient (Nat.lcm a' b'))
            = (Nat.totient (p ^ min e₁ e₂) * Nat.totient (p ^ max e₁ e₂)) *
              (Nat.totient (Nat.gcd a' b') * Nat.totient (Nat.lcm a' b')) := by ring
        _ = (Nat.totient (p ^ e₁) * Nat.totient (p ^ e₂)) *
              (Nat.totient a' * Nat.totient b') := by rw [hptot, hih]
        _ = Nat.totient (p ^ e₁) * Nat.totient a' *
              (Nat.totient (p ^ e₂) * Nat.totient b') := by ring
  exact hgen (a + b) a b rfl

/-- Exact prime-power main-term Euler totient identity (`SV-110` eq. (1.4)) and exact
non-squarefree Step-4 divisor factorization (`SV-110` §2.3 `[O2.3]`):
1. For ALL `q₁ s₁ s₂ : ℕ` (no coprimality or squarefreeness needed!),
   `φ(q₁ gcd(s₁, s₂)) · φ(q₁ lcm(s₁, s₂)) = φ(q₁ s₁) · φ(q₁ s₂)`,
   establishing `S₁^{MT} = S₂^{MT} = S₃^{MT}` identically;
2. For ALL `m g t₁ t₂ e₁ : ℕ` with `Coprime t₁ t₂` and `e₁ ∣ m * g * t₁ * t₂`, setting
   `b₁ := gcd e₁ t₁`, `b₂ := gcd e₁ t₂`, `b₀ := e₁ / (b₁ * b₂)` gives `b₁ * b₂ ∣ e₁`,
   `e₁ = b₁ * b₂ * b₀`, and `b₀ ∣ m * g` (even when `gcd(m, t₁ t₂) > 1` and `m` is non-squarefree!). -/
theorem main_term_totient_identity_and_step4_divisibility :
    (∀ q₁ s₁ s₂ : ℕ,
      Nat.totient (q₁ * Nat.gcd s₁ s₂) * Nat.totient (q₁ * Nat.lcm s₁ s₂) =
        Nat.totient (q₁ * s₁) * Nat.totient (q₁ * s₂)) ∧
    (∀ m g t₁ t₂ e₁ : ℕ, 0 < t₁ → 0 < t₂ → Nat.Coprime t₁ t₂ → e₁ ∣ m * g * t₁ * t₂ →
      let b₁ := Nat.gcd e₁ t₁
      let b₂ := Nat.gcd e₁ t₂
      let b₀ := e₁ / (b₁ * b₂)
      b₁ * b₂ ∣ e₁ ∧ e₁ = b₁ * b₂ * b₀ ∧ b₀ ∣ m * g) := by
  constructor
  · intro q₁ s₁ s₂
    have hgcd : Nat.gcd (q₁ * s₁) (q₁ * s₂) = q₁ * Nat.gcd s₁ s₂ := Nat.gcd_mul_left q₁ s₁ s₂
    have hlcm : Nat.lcm (q₁ * s₁) (q₁ * s₂) = q₁ * Nat.lcm s₁ s₂ := Nat.lcm_mul_left q₁ s₁ s₂
    rw [← hgcd, ← hlcm]
    exact totient_gcd_mul_totient_lcm (q₁ * s₁) (q₁ * s₂)
  · intro m g t₁ t₂ e₁ ht1_pos ht2_pos hcop hdvd b₁ b₂ b₀
    have hcop_b : Nat.Coprime b₁ b₂ :=
      hcop.coprime_dvd_left (Nat.gcd_dvd_right _ _) |>.coprime_dvd_right (Nat.gcd_dvd_right _ _)
    have hb12_dvd : b₁ * b₂ ∣ e₁ :=
      hcop_b.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have he1_eq : e₁ = b₁ * b₂ * b₀ := (Nat.mul_div_cancel' hb12_dvd).symm
    refine ⟨hb12_dvd, he1_eq, ?_⟩
    rcases Nat.eq_zero_or_pos e₁ with rfl | he1_pos
    · have hb0 : b₀ = 0 := by dsimp [b₀]; exact Nat.zero_div _
      have h0 : m * g * t₁ * t₂ = 0 := zero_dvd_iff.mp hdvd
      have hmg0 : m * g = 0 := by
        rcases mul_eq_zero.mp h0 with h1 | h2
        · rcases mul_eq_zero.mp h1 with h3 | h4
          · exact h3
          · omega
        · omega
      rw [hb0, hmg0]
    · have hb1_pos : 0 < b₁ := Nat.gcd_pos_of_pos_left t₁ he1_pos
      have hb2_pos : 0 < b₂ := Nat.gcd_pos_of_pos_left t₂ he1_pos
      obtain ⟨t₁', ht₁⟩ := Nat.gcd_dvd_right e₁ t₁
      obtain ⟨t₂', ht₂⟩ := Nat.gcd_dvd_right e₁ t₂
      have hcop_b0_t1' : Nat.Coprime b₀ t₁' := by
        have h1 : b₁ * Nat.gcd (b₂ * b₀) t₁' = b₁ := by
          rw [← Nat.gcd_mul_left, ← mul_assoc, ← he1_eq, ← ht₁]
        have hg1 : Nat.gcd (b₂ * b₀) t₁' = 1 := by nlinarith only [h1, hb1_pos]
        exact (Nat.coprime_iff_gcd_eq_one.mpr hg1).coprime_dvd_left (dvd_mul_left b₀ b₂)
      have hcop_b0_t2' : Nat.Coprime b₀ t₂' := by
        have h1 : b₂ * Nat.gcd (b₁ * b₀) t₂' = b₂ := by
          rw [← Nat.gcd_mul_left]
          have : b₂ * (b₁ * b₀) = e₁ := by rw [he1_eq]; ring
          rw [this, ← ht₂]
        have hg1 : Nat.gcd (b₁ * b₀) t₂' = 1 := by nlinarith only [h1, hb2_pos]
        exact (Nat.coprime_iff_gcd_eq_one.mpr hg1).coprime_dvd_left (dvd_mul_left b₀ b₁)
      have hdvd' : (b₁ * b₂) * b₀ ∣ (b₁ * b₂) * (m * g * (t₁' * t₂')) := by
        rw [← he1_eq]
        have hrhs : (b₁ * b₂) * (m * g * (t₁' * t₂')) = m * g * t₁ * t₂ := by
          rw [ht₁, ht₂]; ring
        rwa [hrhs]
      have hb0_dvd : b₀ ∣ m * g * (t₁' * t₂') :=
        (Nat.mul_dvd_mul_iff_left (mul_pos hb1_pos hb2_pos)).mp hdvd'
      exact (hcop_b0_t1'.mul_right hcop_b0_t2').dvd_of_dvd_mul_right hb0_dvd

/-! ## 2. Objective O2: Reversed-Poisson Duality Cofactor Records (Tier 0 & Tier I-Strict) -/

/-- Theorem O2 Prelim (Exact primorial coprimality equivalence on `m d m_s + k q = N`):
for ALL `N, m, d, m_s, k, q : ℕ` with `m * d * m_s + k * q = N`, `Coprime (m * d) N`, and
`Coprime q N`, we have `Coprime m_s N ↔ Coprime k N` identically. -/
theorem primorial_coprimality_equivalence {N m d m_s k q : ℕ}
    (heq : m * d * m_s + k * q = N)
    (hmd : Nat.Coprime (m * d) N) (hq : Nat.Coprime q N) :
    Nat.Coprime m_s N ↔ Nat.Coprime k N := by
  have hcop_iff : ∀ x : ℕ, Nat.Coprime x N ↔ ∀ p : ℕ, p.Prime → p ∣ N → ¬ p ∣ x := by
    intro x
    constructor
    · intro h p hp hpN hpx
      have hd : p ∣ Nat.gcd x N := Nat.dvd_gcd hpx hpN
      rw [h.gcd_eq_one] at hd
      have hle := Nat.le_of_dvd (by norm_num) hd
      have h2 := hp.two_le
      omega
    · intro h
      by_contra hnc
      have hp : (Nat.gcd x N).minFac.Prime := Nat.minFac_prime hnc
      have hd := Nat.minFac_dvd (Nat.gcd x N)
      exact h _ hp (dvd_trans hd (Nat.gcd_dvd_right _ _)) (dvd_trans hd (Nat.gcd_dvd_left _ _))
  rw [hcop_iff, hcop_iff]
  constructor
  · intro hms p hp hpN hpk
    have hpkq : p ∣ k * q := dvd_mul_of_dvd_left hpk q
    have hp_mdms : p ∣ m * d * m_s := (Nat.dvd_add_left hpkq).mp (heq.symm ▸ hpN)
    rcases hp.dvd_mul.mp hp_mdms with hp_md | hp_ms
    · exact (hcop_iff (m * d)).mp hmd p hp hpN hp_md
    · exact hms p hp hpN hp_ms
  · intro hk p hp hpN hpms
    have hp_mdms : p ∣ m * d * m_s := dvd_mul_of_dvd_right hpms (m * d)
    have hpkq : p ∣ k * q := (Nat.dvd_add_right hp_mdms).mp (heq.symm ▸ hpN)
    rcases hp.dvd_mul.mp hpkq with hp_k | hp_q
    · exact hk p hp hpN hp_k
    · exact (hcop_iff q).mp hq p hp hpN hp_q

/-- `SV-98` Tier 0 well-factorable cofactor level `(6 - 7 θ) / 4 - (7/2) η`. -/
def varthetaSV98Tier0 (θ η : ℚ) : ℚ :=
  (6 - 7 * θ) / 4 - (7 / 2) * η

/-- Reversed-Poisson `SV-89` `I_2` Tier 0 cofactor level `(5 - 3 θ) / 6 - η`. -/
def varthetaRevI2 (θ η : ℚ) : ℚ :=
  (5 - 3 * θ) / 6 - η

/-- Theorem O2-A(1) (Exact Tier 0 curve patch `SV-98` vs Reversed-Poisson `SV-89` `I_2`, exact
splice `17/30` at `θ = 8/15`, strict gain on `(8/15, 1)`, and fixed-`m` `I_2` sub-box monotonicity):
- At `η = 0`, `varthetaSV98Tier0 θ 0 = varthetaRevI2 θ 0 ↔ θ = 8/15`, with common value `17/30`;
- Strict gain `varthetaSV98Tier0 θ 0 < varthetaRevI2 θ 0` for all `θ > 8/15` (and for all `η > 0`,
  `varthetaSV98Tier0 θ η < varthetaRevI2 θ η` already at `θ ≥ 8/15`!);
- Exact `SV-89` `I_2` open-interval non-emptiness and sub-box monotonicity across every dyadic
  box `dp ≤ d_cut`, `mp ≤ u_max - d_cut`. -/
theorem tier0_reversed_poisson_patch_and_subbox :
    (∀ θ : ℚ, varthetaSV98Tier0 θ 0 = varthetaRevI2 θ 0 ↔ θ = 8 / 15) ∧
    (varthetaSV98Tier0 (8 / 15) 0 = 17 / 30 ∧ varthetaRevI2 (8 / 15) 0 = 17 / 30) ∧
    (∀ θ : ℚ, 8 / 15 < θ → varthetaSV98Tier0 θ 0 < varthetaRevI2 θ 0) ∧
    (∀ θ η : ℚ, 8 / 15 ≤ θ → 0 < η → varthetaSV98Tier0 θ η < varthetaRevI2 θ η) ∧
    (∀ v η u_max dp mp : ℚ, u_max < varthetaRevI2 v η →
      let d_lo := u_max + v - 1 + η
      let d_hi := 4 - 5 * u_max - 2 * v - 5 * η
      let d_cut := (d_lo + d_hi) / 2
      d_lo < d_hi ∧
      (dp ≤ d_cut → mp ≤ u_max - d_cut →
        (dp + mp) + v - 1 + η < dp ∧ dp < 4 - 5 * (dp + mp) - 2 * v - 5 * η)) := by
  refine ⟨?_, by norm_num [varthetaSV98Tier0, varthetaRevI2], ?_, ?_, ?_⟩
  · intro θ
    unfold varthetaSV98Tier0 varthetaRevI2
    constructor <;> intro h <;> linarith
  · intro θ hθ
    unfold varthetaSV98Tier0 varthetaRevI2
    linarith
  · intro θ η hθ hη
    unfold varthetaSV98Tier0 varthetaRevI2
    linarith
  · intro v η u_max dp mp hu d_lo d_hi d_cut
    unfold varthetaRevI2 at hu
    have hlt : d_lo < d_hi := by dsimp [d_lo, d_hi]; linarith
    refine ⟨hlt, fun hdp hmp => ⟨?_, ?_⟩⟩
    · dsimp [d_cut, d_lo, d_hi] at *; linarith
    · dsimp [d_cut, d_lo, d_hi] at *; linarith

/-- Theorem O2-B(1) (Exact Tier I-Strict unbroken curve patch `SV-102` `I_H2` vs Reversed-Poisson
`SV-91` `I_H2`, strict positive overlap width `η / 4 > 0`, and fixed-`m` `I_H2` sub-box monotonicity):
- Overlap width `(233/384 - (5/3) η) - (233/384 - (23/12) η) = η / 4` (`> 0` for all `η > 0`);
- On `θ ≤ 233/384 - (5/3) η`, the unbroken line `233/192 - θ - (13/3) η` lies `≤ 233/128 - 2 θ - 6 η`
  (`SV-102` `I_H2`); on `233/384 - (23/12) η ≤ θ`, it satisfies `(233/192 - θ - (13/3) η) + η/2 ≤ θ`
  and `≤ 233/192 - θ - (3/2) η` (Reversed-Poisson `SV-91` `I_H2`);
- At `η = 0`, strictly beats `SV-102`'s downward kink `233/128 - 2 θ` for EVERY `θ > 233/384`;
- Exact `SV-91` `I_H2` open-interval non-emptiness and sub-box monotonicity across every dyadic
  box `dp ≤ d_cut`, `mp ≤ u_max - d_cut`. -/
theorem tier1_reversed_poisson_overlap_and_subbox :
    (∀ η : ℚ, (233 / 384 - (5 / 3) * η) - (233 / 384 - (23 / 12) * η) = η / 4) ∧
    (∀ η : ℚ, 0 < η → (233 / 384 - (23 / 12) * η : ℚ) < 233 / 384 - (5 / 3) * η) ∧
    (∀ θ η : ℚ, θ ≤ 233 / 384 - (5 / 3) * η →
      233 / 192 - θ - (13 / 3) * η ≤ 233 / 128 - 2 * θ - 6 * η) ∧
    (∀ θ η : ℚ, 0 ≤ η → 233 / 384 - (23 / 12) * η ≤ θ →
      (233 / 192 - θ - (13 / 3) * η) + η / 2 ≤ θ ∧
      233 / 192 - θ - (13 / 3) * η ≤ 233 / 192 - θ - (3 / 2) * η) ∧
    (∀ θ : ℚ, 233 / 384 < θ → 233 / 128 - 2 * θ < 233 / 192 - θ) ∧
    (∀ v η u_max dp mp : ℚ, 0 ≤ η → u_max < 233 / 192 - v - (3 / 2) * η →
      let d_lo := u_max + v - 1 + η
      let d_hi := min ((2 - u_max - v - 7 / 64 - 3 * η) / 3)
                      (7 / 8 - (u_max + v + 7 / 64) / 2 - (5 / 4) * η)
      let d_cut := (d_lo + d_hi) / 2
      d_lo < d_hi ∧
      (dp ≤ d_cut → mp ≤ u_max - d_cut →
        (dp + mp) + v - 1 + η < dp ∧
        dp < min ((2 - (dp + mp) - v - 7 / 64 - 3 * η) / 3)
                 (7 / 8 - ((dp + mp) + v + 7 / 64) / 2 - (5 / 4) * η))) := by
  refine ⟨fun η => by ring, fun η hη => by linarith, fun θ η h => by linarith,
    fun θ η hη hθ => ⟨by linarith, by linarith⟩, fun θ hθ => by linarith, ?_⟩
  intro v η u_max dp mp hη hu d_lo d_hi d_cut
  have hlt : d_lo < d_hi := by
    dsimp [d_lo, d_hi]
    rw [lt_min_iff]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hlt, fun hdp hmp => ⟨?_, ?_⟩⟩
  · dsimp [d_cut, d_lo] at *; linarith
  · rw [lt_min_iff]
    have h1 : d_hi ≤ (2 - u_max - v - 7 / 64 - 3 * η) / 3 := min_le_left _ _
    have h2 : d_hi ≤ 7 / 8 - (u_max + v + 7 / 64) / 2 - (5 / 4) * η := min_le_right _ _
    dsimp [d_cut, d_lo] at *
    exact ⟨by linarith, by linarith⟩

/-- Theorem O2-B(2) (Unconditional real-analytic certification of the NEW Tier I-Strict cofactor
record `a_GL2^{O2} = (137 exp(-1/4) - 41) / 192` and EXACT `1/3` Kim–Sarnak gap closure identity):
Using `Real.exp_bound` at `-1/4` and `Real.sqrt` rational brackets for `73/699`, proves
unconditionally in `ℝ` with ZERO external hypotheses:
- `3421651 / 10⁷ < a_GL2^{O2} < 3421652 / 10⁷` (hence `P^+(N - p) > N^{0.6578348}`);
- Strictly beats `SV-102` (`> 3434406 / 10⁷`) by `> 1275 / 10⁶`;
- Strictly above conditional Selberg `θ = 0` (`a_Selb = (3 exp(-1/4) - 1) / 4`);
- **EXACT `1/3` Kim–Sarnak gap closure identity** (independent of `e^{-1/4}`!):
  `a_SV98 - a_GL2^{O2} = (1/3) * (a_SV98 - a_Selb)` and `(a_SV98 - a_GL2^{O2}) / (a_SV98 - a_Selb) = 1/3`. -/
theorem cofactor_record_a_GL2_O2_and_exact_one_third_gap :
    let a_O2 : ℝ := (137 * Real.exp (-1 / 4) - 41) / 192
    let a_SV98 : ℝ := (89 * Real.exp (-1 / 4) - 25) / 128
    let a_SV102 : ℝ := (274 * Real.sqrt (73 / 699) * Real.exp (-1 / 4) - 25) / 128
    let a_Selb : ℝ := (3 * Real.exp (-1 / 4) - 1) / 4
    (3421651 / 10000000 : ℝ) < a_O2 ∧
    a_O2 < (3421652 / 10000000 : ℝ) ∧
    (6578348 / 10000000 : ℝ) < 1 - a_O2 ∧
    (3434406 / 10000000 : ℝ) < a_SV102 ∧
    (1275 / 1000000 : ℝ) < a_SV102 - a_O2 ∧
    a_Selb < a_O2 ∧
    a_SV98 - a_O2 = (7 / 384) * (1 - Real.exp (-1 / 4)) ∧
    a_SV98 - a_Selb = (7 / 128) * (1 - Real.exp (-1 / 4)) ∧
    a_SV98 - a_O2 = (1 / 3) * (a_SV98 - a_Selb) ∧
    (a_SV98 - a_O2) / (a_SV98 - a_Selb) = 1 / 3 := by
  intro a_O2 a_SV98 a_SV102 a_Selb
  have he_lo : (77880078307 / 100000000000 : ℝ) < Real.exp (-1 / 4) := by
    apply lt_exp_of_taylor (n := 10) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]
  have he_hi : Real.exp (-1 / 4) < (77880078308 / 100000000000 : ℝ) := by
    apply exp_lt_of_taylor (n := 10) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]
  have hr_lo : (3231639011 / 10000000000 : ℝ) < Real.sqrt (73 / 699) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hprod_lo :
      (3231639011 / 10000000000 : ℝ) * (77880078307 / 100000000000) <
        Real.sqrt (73 / 699) * Real.exp (-1 / 4) :=
    mul_lt_mul'' hr_lo he_lo (by norm_num) (by norm_num)
  have ho2_lo : (3421651 / 10000000 : ℝ) < a_O2 := by dsimp [a_O2]; linarith only [he_lo]
  have ho2_hi : a_O2 < (3421652 / 10000000 : ℝ) := by dsimp [a_O2]; linarith only [he_hi]
  have h102_lo : (3434406 / 10000000 : ℝ) < a_SV102 := by dsimp [a_SV102]; linarith only [hprod_lo]
  have hid1 : a_SV98 - a_O2 = (7 / 384) * (1 - Real.exp (-1 / 4)) := by
    dsimp [a_SV98, a_O2]; ring
  have hid2 : a_SV98 - a_Selb = (7 / 128) * (1 - Real.exp (-1 / 4)) := by
    dsimp [a_SV98, a_Selb]; ring
  have hid3 : a_SV98 - a_O2 = (1 / 3) * (a_SV98 - a_Selb) := by
    dsimp [a_SV98, a_O2, a_Selb]; ring
  have hden_pos : (0 : ℝ) < a_SV98 - a_Selb := by rw [hid2]; linarith only [he_hi]
  have hrat : (a_SV98 - a_O2) / (a_SV98 - a_Selb) = 1 / 3 := by
    rw [div_eq_iff hden_pos.ne']
    linarith only [hid3]
  refine ⟨ho2_lo, ho2_hi, by linarith only [ho2_hi], h102_lo, by linarith only [ho2_hi, h102_lo],
    by dsimp [a_Selb, a_O2]; linarith only [he_hi], hid1, hid2, hid3, hrat⟩

/-- Theorem O2-A(2) (Unconditional real-analytic certification of the NEW Tier 0 cofactor record
`a_Tier0^{O2} = (17 exp(-1/8) (75/68)^(2/7) - 10) / 15`):
Using `Real.exp_bound` at `-1/8`, exact 7th-power rational brackets for `(75/68)^(2/7 : ℝ)`, and
`Real.log (5/4) = (Real.log 2 - Real.log (128/125)) / 3`, proves unconditionally in `ℝ` with ZERO
external hypotheses:
- `88249690258 / 10¹¹ < Real.exp (-1/8) < 88249690259 / 10¹¹`;
- `31406 / 30539 < (75 / 68 : ℝ) ^ (2 / 7 : ℝ) < 13113 / 12751`;
- `3618910 / 10⁷ < a_Tier0^{O2} < 3618911 / 10⁷` (hence `P^+(N - p) > N^{0.6381089}`);
- Strictly beats `SV-98` Tier 0 (`17/56 + (2/7) log(5/4) > 3673267/10⁷`) by `> 5435 / 10⁶`! -/
theorem cofactor_record_a_Tier0_O2_unconditional :
    let a_T0_O2 : ℝ := (17 * Real.exp (-1 / 8) * (75 / 68 : ℝ) ^ (2 / 7 : ℝ) - 10) / 15
    let a_T0_SV98 : ℝ := 17 / 56 + (2 / 7) * Real.log (5 / 4)
    (88249690258 / 100000000000 : ℝ) < Real.exp (-1 / 8) ∧
    Real.exp (-1 / 8) < (88249690259 / 100000000000 : ℝ) ∧
    (31406 / 30539 : ℝ) < (75 / 68 : ℝ) ^ (2 / 7 : ℝ) ∧
    (75 / 68 : ℝ) ^ (2 / 7 : ℝ) < (13113 / 12751 : ℝ) ∧
    (3618910 / 10000000 : ℝ) < a_T0_O2 ∧
    a_T0_O2 < (3618911 / 10000000 : ℝ) ∧
    (6381089 / 10000000 : ℝ) < 1 - a_T0_O2 ∧
    (3673267 / 10000000 : ℝ) < a_T0_SV98 ∧
    (5435 / 1000000 : ℝ) < a_T0_SV98 - a_T0_O2 := by
  intro a_T0_O2 a_T0_SV98
  have he_lo : (88249690258 / 100000000000 : ℝ) < Real.exp (-1 / 8) := by
    apply lt_exp_of_taylor (n := 9) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]
  have he_hi : Real.exp (-1 / 8) < (88249690259 / 100000000000 : ℝ) := by
    apply exp_lt_of_taylor (n := 9) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]
  set p := (75 / 68 : ℝ) ^ (2 / 7 : ℝ)
  have hp_pos : (0 : ℝ) < p := Real.rpow_pos_of_pos (by norm_num) _
  have hp7 : p ^ (7 : ℕ) = (75 / 68 : ℝ) ^ (2 : ℕ) := by
    dsimp [p]
    rw [← Real.rpow_natCast ((75 / 68 : ℝ) ^ (2 / 7 : ℝ)) 7, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hp_lo : (31406 / 30539 : ℝ) < p := by
    rw [← pow_lt_pow_iff_left₀ (by norm_num) hp_pos.le (by norm_num : 7 ≠ 0), hp7]
    norm_num
  have hp_hi : p < (13113 / 12751 : ℝ) := by
    rw [← pow_lt_pow_iff_left₀ hp_pos.le (by norm_num) (by norm_num : 7 ≠ 0), hp7]
    norm_num
  have hprod_lo :
      (88249690258 / 100000000000 : ℝ) * (31406 / 30539) < Real.exp (-1 / 8) * p :=
    mul_lt_mul'' he_lo hp_lo (by norm_num) (by norm_num)
  have hprod_hi :
      Real.exp (-1 / 8) * p < (88249690259 / 100000000000 : ℝ) * (13113 / 12751) :=
    mul_lt_mul'' he_hi hp_hi (Real.exp_pos _).le hp_pos.le
  have ht0_lo : (3618910 / 10000000 : ℝ) < a_T0_O2 := by dsimp [a_T0_O2]; linarith only [hprod_lo]
  have ht0_hi : a_T0_O2 < (3618911 / 10000000 : ℝ) := by dsimp [a_T0_O2]; linarith only [hprod_hi]
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h128_hi : Real.log (128 / 125 : ℝ) < (237165267 / 10000000000 : ℝ) :=
    log_small_ratios_bounds.2.1.2
  have hlog54_eq : Real.log (5 / 4 : ℝ) = (Real.log 2 - Real.log (128 / 125)) / 3 :=
    log_small_primes_identities.2.2.2.2.2.2
  have hold_lo : (3673267 / 10000000 : ℝ) < a_T0_SV98 := by
    dsimp [a_T0_SV98]
    rw [hlog54_eq]
    linarith only [hl2_lo, h128_hi]
  exact ⟨he_lo, he_hi, hp_lo, hp_hi, ht0_lo, ht0_hi, by linarith only [ht0_hi], hold_lo,
    by linarith only [ht0_hi, hold_lo]⟩

/-- Theorem O2-C (Honest structural barriers: prime-`q` Heath-Brown cap `12/11 < 233/192` and
exact Buchstab lock algebra at BV level `ϑ₀ = 1/2`):
1. Exact prime-`q` Heath-Brown cap `12/11 < 233/192` with positive gap `233/192 - 12/11 = 259/2112`;
2. Exact sifted Chebyshev–Hooley Buchstab lock algebra for all `γ ∈ (0, 1/4)`:
   `γ < 1/2 - γ`, `(1/2 - γ)/γ = 1/(2 γ) - 1`, and for `F(t) = 2 E / t`, `f(s) = 2 E log(s - 1) / s`
   (explicit on `γ ∈ [1/8, 1/4)`), `γ · (2 E log(1/(2 γ) - 1)) = (1/2) · f(1/(2 γ))` identically! -/
theorem prime_q_hb_cap_and_buchstab_lock_algebra :
    ((12 / 11 : ℚ) < 233 / 192 ∧ (233 / 192 : ℚ) - 12 / 11 = 259 / 2112 ∧
      (0 : ℚ) < 259 / 2112) ∧
    (∀ γ E : ℝ, 0 < γ → γ < 1 / 4 →
      γ < 1 / 2 - γ ∧
      (1 / 2 - γ) / γ = 1 / (2 * γ) - 1 ∧
      2 < 1 / (2 * γ) ∧
      γ * (2 * E * Real.log (1 / (2 * γ) - 1)) =
        (1 / 2) * (2 * E * Real.log (1 / (2 * γ) - 1) / (1 / (2 * γ)))) := by
  refine ⟨by norm_num, ?_⟩
  intro γ E hγ0 hγ4
  have h2γ : (0 : ℝ) < 2 * γ := by linarith
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · field_simp [hγ0.ne']
  · rw [lt_div_iff₀ h2γ]
    linarith
  · field_simp [hγ0.ne']

/-! ## 3. Objective O3: Smoothed Selberg Exact `C_4 = 3/4` & Top-Shell Countermodel Algebra -/

/-- Theorem O3-A(2) (Exact algebraic Laurent-series proof of `C₄((1 - t)_+) = 3/4` and 5-pole
`z₄`-residue identities):
1. Exact polynomial identity `(1 + 2 x) - (1 + x)^3 (1 - x) = 2 x^3 + x^4`, proving that in the
   Laurent expansion of `(1 + 2 x) / ((1 + x)^3 (1 - x)) = 1 + 0 x + 0 x^2 + 2 x^3 + …`, the
   coefficients of `x¹` and `x²` vanish identically;
2. Exact 4-variable residue algebra: `C₂ = 1`, `C₃ = 3/4`, `I_A = -(3/16)(2³/6) = -1/4`,
   `I_B = (3/16)(2³/6) + (-1/4)(1) = 0`, hence `C₄ = 1 + I_A + 2 I_B = 3/4` and `4 C₄ = 3`;
3. Exact symbolic 5-pole `z₄`-residue simplifications at `z₄ = 0`, `z₄ = -(z₁ + z₂ + z₃)`,
   and `z₄ = -z₁`. -/
theorem selberg_C4_laurent_identity_and_residues :
    (∀ x : ℚ, (1 + 2 * x) - (1 + x) ^ 3 * (1 - x) = 2 * x ^ 3 + x ^ 4) ∧
    (∀ x : ℚ, x ≠ -1 → x ≠ 1 →
      (1 + 2 * x) / ((1 + x) ^ 3 * (1 - x)) =
        1 + (2 * x ^ 3 + x ^ 4) / ((1 + x) ^ 3 * (1 - x))) ∧
    (let I_A : ℚ := -(3 / 16) * (2 ^ 3 / 6)
     let I_B : ℚ := (3 / 16) * (2 ^ 3 / 6) + (-1 / 4) * 1
     let C_2 : ℚ := 1
     let C_3 : ℚ := 1 - (1 / 2) * (1 / 2)
     let C_4 : ℚ := 1 + I_A + 2 * I_B
     I_A = -1 / 4 ∧ I_B = 0 ∧ C_2 = 1 ∧ C_3 = 3 / 4 ∧ C_4 = 3 / 4 ∧ 4 * C_4 = 3) ∧
    (∀ z₁ z₂ z₃ : ℚ,
      z₁ ≠ 0 → z₂ ≠ 0 → z₃ ≠ 0 →
      z₁ + z₂ ≠ 0 → z₁ + z₃ ≠ 0 → z₂ + z₃ ≠ 0 → z₁ + z₂ + z₃ ≠ 0 →
      z₂ - z₁ ≠ 0 → z₃ - z₁ ≠ 0 →
      -- Residue at z4 = 0:
      ((z₁ + z₂ + z₃) * (z₁ + z₂) * (z₁ + z₃) * (z₂ + z₃)) /
        (z₁ * z₂ * z₃ * (z₁ + z₂) * (z₁ + z₃) * (z₂ + z₃) * z₁ * z₂ * z₃ * (z₁ + z₂ + z₃)) =
        1 / (z₁ ^ 2 * z₂ ^ 2 * z₃ ^ 2) ∧
      -- Residue at z4 = -(z1 + z2 + z3):
      ((z₁ + z₂ + z₃) * (-z₃) * (-z₂) * (-z₁)) /
        (z₁ * z₂ * z₃ * (-(z₁ + z₂ + z₃)) * (z₁ + z₂) * (z₁ + z₃) * (z₂ + z₃) *
          (-(z₂ + z₃)) * (-(z₁ + z₃)) * (-(z₁ + z₂))) =
        -1 / ((z₁ + z₂) ^ 2 * (z₁ + z₃) ^ 2 * (z₂ + z₃) ^ 2) ∧
      -- Residue at z4 = -z1:
      ((z₁ + z₂ + z₃) * z₂ * z₃ * (z₂ + z₃ - z₁)) /
        (z₁ * z₂ * z₃ * (-z₁) * (z₁ + z₂) * (z₁ + z₃) * (z₂ + z₃) *
          (z₂ - z₁) * (z₃ - z₁) * (z₂ + z₃)) =
        -((z₁ + z₂ + z₃) * (z₂ + z₃ - z₁)) /
          (z₁ ^ 2 * (z₁ + z₂) * (z₁ + z₃) * (z₂ - z₁) * (z₃ - z₁) * (z₂ + z₃) ^ 2)) := by
  refine ⟨fun x => by ring, ?_, by norm_num, ?_⟩
  · intro x hx1 hx2
    have h1 : 1 + x ≠ 0 := by intro h; exact hx1 (by linarith)
    have h2 : 1 - x ≠ 0 := by intro h; exact hx2 (by linarith)
    field_simp [h1, h2]
    ring
  · intro z₁ z₂ z₃ hz1 hz2 hz3 h12 h13 h23 h123 h21 h31
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hz1, hz2, hz3, h12, h13, h23, h123]
    · field_simp [hz1, hz2, hz3, h12, h13, h23, h123]
    · field_simp [hz1, hz2, hz3, h12, h13, h23, h123, h21, h31]

/-- Theorem O3-A(1–2) (Exact 4-variable Selberg Euler factor identity `H_p(0, 0, 0, 0) = 1` and
exact 2-variable singular-series local Euler identities):
1. For ALL `p ≠ 0` and ALL `x₁, x₂, x₃, x₄ : ℚ`:
   `1 + (∑_{∅ ≠ I ⊆ {1,2,3,4}} (-1)^|I| ∏_{i ∈ I} xᵢ) / p = 1 - 1/p + ((1 - x₁)(1 - x₂)(1 - x₃)(1 - x₄)) / p`;
2. At `x₁ = x₂ = x₃ = x₄ = 1` (`s = 0`), `E_p(0, 0, 0, 0) = 1 - 1/p`, and since the alternating
   inclusion-exclusion exponent is `4 - 6 + 4 - 1 = 1`, `H_p(0, 0, 0, 0) = E_p(0, 0, 0, 0) / (1 - 1/p) = 1`
   identically for all `p ≠ 0, 1`;
3. Exact 2-variable singular-series local Euler factor identities (`[O3.1b]`):
   - for `p ∤ N`: `(1 - 1/(p - 1)) / (1 - 1/p) = 1 - 1/(p - 1)²`;
   - for odd `p ∣ N`: `p / (p - 1) = (1 - 1/(p - 1)²) * ((p - 1) / (p - 2))`. -/
theorem selberg_four_var_and_singular_series_euler_factors :
    (∀ p x₁ x₂ x₃ x₄ : ℚ, p ≠ 0 →
      1 + (-x₁ - x₂ - x₃ - x₄ +
          x₁ * x₂ + x₁ * x₃ + x₁ * x₄ + x₂ * x₃ + x₂ * x₄ + x₃ * x₄ -
          x₁ * x₂ * x₃ - x₁ * x₂ * x₄ - x₁ * x₃ * x₄ - x₂ * x₃ * x₄ +
          x₁ * x₂ * x₃ * x₄) / p =
        1 - 1 / p + (1 - x₁) * (1 - x₂) * (1 - x₃) * (1 - x₄) / p) ∧
    (∀ p : ℚ, p ≠ 0 → p ≠ 1 →
      (1 - 1 / p + (1 - 1) * (1 - 1) * (1 - 1) * (1 - 1) / p) / (1 - 1 / p) = 1 ∧
      ((4 : ℤ) - 6 + 4 - 1 = 1)) ∧
    (∀ p : ℚ, p ≠ 0 → p ≠ 1 →
      (1 - 1 / (p - 1)) / (1 - 1 / p) = 1 - 1 / (p - 1) ^ 2) ∧
    (∀ p : ℚ, p ≠ 1 → p ≠ 2 →
      p / (p - 1) = (1 - 1 / (p - 1) ^ 2) * ((p - 1) / (p - 2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p x₁ x₂ x₃ x₄ hp
    field_simp [hp]
    ring
  · intro p hp0 hp1
    have h1p : 1 - 1 / p ≠ 0 := by
      intro h
      have : p = 1 := by
        have h2 : (1 : ℚ) / p = 1 := by linarith
        have := (div_eq_one_iff_eq hp0).mp h2
        exact this.symm
      exact hp1 this
    refine ⟨?_, by norm_num⟩
    simp only [sub_self, zero_mul, zero_div, add_zero]
    exact div_self h1p
  · intro p hp0 hp1
    have hpm1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
    have h1p : 1 - 1 / p ≠ 0 := by
      have : 1 - 1 / p = (p - 1) / p := by field_simp [hp0]
      rw [this]
      exact div_ne_zero hpm1 hp0
    field_simp [hp0, hpm1, h1p]
    ring
  · intro p hp1 hp2
    have hpm1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
    have hpm2 : p - 2 ≠ 0 := sub_ne_zero.mpr hp2
    field_simp [hpm1, hpm2]
    ring

private lemma aux_cancel_scaled {x a b c : ℝ} (hx : x ≠ 0) (hb : b ≠ 0) :
    x⁻¹ * (a * (c / b) * (x * b)) = a * c := by
  field_simp

private lemma aux_cancel_unit {x b c : ℝ} (hx : x ≠ 0) (hb : b ≠ 0) :
    x⁻¹ * (c / b * (x * b)) = c := by
  field_simp

private lemma aux_cancel_flat {x s c : ℝ} (hx : x ≠ 0) (hs : s ≠ 0) :
    x⁻¹ * (s * (c * x / s)) = c := by
  field_simp

private lemma aux_cancel_div {x s c : ℝ} (hx : x ≠ 0) (hs : s ≠ 0) :
    c * x / s / x = c / s := by
  field_simp

/-- Theorem O3-B (Exact finite-group top-shell parity countermodels & flat-amplitude super-GRH
obstruction for `Lock η_2`):
For ANY finite character group `X`, ANY nonempty top shell `S_top ⊆ X`, ANY sign map
`eps : ι → ℝ` with `eps χ ^ 2 = 1` on `S_top`, ANY spectral profile `g_hat : ι → ℂ` with top-shell
energy `E_g = |X|⁻¹ ∑_{χ ∈ S_top} ‖g_hat χ‖² > 0`, ANY `E_f > 0`, `U_0 > 0`, and
`ρ := U_0 / √(E_f E_g) ≤ 1`:
1. **Scaled countermodel `f_scaled`:** supported strictly on `S_top` (`0` on all sub-top
   conductors), Parseval energy `= ρ² E_f ≤ E_f`, pointwise amplitude `= ρ √(E_f/E_g) ‖g_hat χ‖ ≤ √(E_f/E_g) ‖g_hat χ‖`,
   and exact complete annihilation `U₁ = -U₀` (`-U₁ = U₀`);
2. **Phase-tilted exact-energy countermodel `f_tilt` (`(-ρ + i √(1 - ρ²))`):** supported strictly
   on `S_top`, EXACT Parseval energy `= E_f`, exact pointwise amplitude `= √(E_f/E_g) ‖g_hat χ‖`,
   and exact real-part annihilation `(-U₁).re = U₀`;
3. **Flat-amplitude super-GRH countermodel `(f_flat, g_flat)`:** supported strictly on `S_top`,
   EXACT Parseval energies `E_f` and `E_g`, flat amplitude `‖f_flat χ‖ = √(E_f |X| / |S_top|)`
   (normalized `‖f_flat χ‖ / √|X| = √(E_f / |S_top|)`), and exact Cauchy–Schwarz annihilation
   `U₁ = -√(E_f E_g)` (`-U₁ = √(E_f E_g) ≥ U₀`). -/
theorem top_shell_countermodel_annihilation_and_flat_super_grh {ι : Type*} [DecidableEq ι]
    (X S_top : Finset ι) (hSX : S_top ⊆ X) (hS : S_top.Nonempty)
    (eps : ι → ℝ) (heps : ∀ χ ∈ S_top, eps χ ^ 2 = 1)
    (g_hat : ι → ℂ) {E_f E_g U_0 : ℝ}
    (hEf : 0 < E_f) (hEg : 0 < E_g) (hU0 : 0 < U_0)
    (hEg_eq : E_g = (X.card : ℝ)⁻¹ * ∑ χ ∈ S_top, ‖g_hat χ‖ ^ 2)
    (hρ1 : U_0 / Real.sqrt (E_f * E_g) ≤ 1) :
    let ρ : ℝ := U_0 / Real.sqrt (E_f * E_g)
    let κ : ℝ := Real.sqrt (E_f / E_g)
    let f_scaled : ι → ℂ := fun χ =>
      if χ ∈ S_top then (-(ρ * κ * eps χ) : ℝ) * star (g_hat χ) else 0
    let f_tilt : ι → ℂ := fun χ =>
      if χ ∈ S_top then
        (⟨-ρ, Real.sqrt (1 - ρ ^ 2)⟩ : ℂ) * ((κ * eps χ : ℝ) : ℂ) * star (g_hat χ)
      else 0
    let f_flat : ι → ℂ := fun χ =>
      if χ ∈ S_top then (-(eps χ * Real.sqrt (E_f * (X.card : ℝ) / (S_top.card : ℝ))) : ℝ) else 0
    let g_flat : ι → ℂ := fun χ =>
      if χ ∈ S_top then (Real.sqrt (E_g * (X.card : ℝ) / (S_top.card : ℝ)) : ℝ) else 0
    -- 1. Scaled countermodel
    ((∀ χ, χ ∉ S_top → f_scaled χ = 0) ∧
      (X.card : ℝ)⁻¹ * ∑ χ ∈ X, ‖f_scaled χ‖ ^ 2 = ρ ^ 2 * E_f ∧
      (X.card : ℝ)⁻¹ * ∑ χ ∈ X, ‖f_scaled χ‖ ^ 2 ≤ E_f ∧
      (∀ χ ∈ S_top, ‖f_scaled χ‖ ≤ κ * ‖g_hat χ‖) ∧
      (X.card : ℂ)⁻¹ * ∑ χ ∈ X, (eps χ : ℂ) * f_scaled χ * g_hat χ = -(U_0 : ℂ)) ∧
    -- 2. Phase-tilted exact-energy countermodel
    ((∀ χ, χ ∉ S_top → f_tilt χ = 0) ∧
      (X.card : ℝ)⁻¹ * ∑ χ ∈ X, ‖f_tilt χ‖ ^ 2 = E_f ∧
      (∀ χ ∈ S_top, ‖f_tilt χ‖ = κ * ‖g_hat χ‖) ∧
      (-((X.card : ℂ)⁻¹ * ∑ χ ∈ X, (eps χ : ℂ) * f_tilt χ * g_hat χ)).re = U_0) ∧
    -- 3. Flat-amplitude super-GRH countermodel
    ((∀ χ, χ ∉ S_top → f_flat χ = 0 ∧ g_flat χ = 0) ∧
      (X.card : ℝ)⁻¹ * ∑ χ ∈ X, ‖f_flat χ‖ ^ 2 = E_f ∧
      (X.card : ℝ)⁻¹ * ∑ χ ∈ X, ‖g_flat χ‖ ^ 2 = E_g ∧
      (∀ χ ∈ S_top,
        ‖f_flat χ‖ = Real.sqrt (E_f * (X.card : ℝ) / (S_top.card : ℝ)) ∧
        ‖f_flat χ‖ / Real.sqrt (X.card : ℝ) = Real.sqrt (E_f / (S_top.card : ℝ))) ∧
      (X.card : ℂ)⁻¹ * ∑ χ ∈ X, (eps χ : ℂ) * f_flat χ * g_flat χ =
        -(Real.sqrt (E_f * E_g) : ℂ)) := by
  intro ρ κ f_scaled f_tilt f_flat g_flat
  have hS_pos : (0 : ℝ) < (S_top.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hX_pos_nat : 0 < X.card := lt_of_lt_of_le hS.card_pos (Finset.card_le_card hSX)
  have hX_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hX_pos_nat
  have hEfEg_pos : (0 : ℝ) < E_f * E_g := mul_pos hEf hEg
  have hrt_pos : (0 : ℝ) < Real.sqrt (E_f * E_g) := Real.sqrt_pos.mpr hEfEg_pos
  have hρ_pos : (0 : ℝ) < ρ := div_pos hU0 hrt_pos
  have hκ_pos : (0 : ℝ) < κ := Real.sqrt_pos.mpr (div_pos hEf hEg)
  have hκ_sq : κ ^ 2 = E_f / E_g := Real.sq_sqrt (div_pos hEf hEg).le
  have hρ_sq_le : ρ ^ 2 ≤ 1 := by nlinarith only [hρ_pos, hρ1]
  have hκEg : κ * E_g = Real.sqrt (E_f * E_g) := by
    dsimp [κ]
    rw [Real.sqrt_div hEf.le, Real.sqrt_mul hEf.le]
    have hrtEg : 0 < Real.sqrt E_g := Real.sqrt_pos.mpr hEg
    have hsq : Real.sqrt E_g ^ 2 = E_g := Real.sq_sqrt hEg.le
    field_simp [hrtEg.ne']
    rw [hsq]
  have hρκEg : ρ * κ * E_g = U_0 := by
    have : ρ * κ * E_g = ρ * (κ * E_g) := by ring
    rw [this, hκEg]
    dsimp [ρ]
    field_simp [hrt_pos.ne']
  have hsum_g : ∑ χ ∈ S_top, ‖g_hat χ‖ ^ 2 = (X.card : ℝ) * E_g := by
    rw [hEg_eq]
    field_simp [hX_pos.ne']
  have hstar_mul : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have habs_eps : ∀ χ ∈ S_top, |eps χ| = 1 := by
    intro χ hχ
    have h := heps χ hχ
    have hsq : |eps χ| ^ 2 = 1 := by rw [sq_abs]; exact h
    have hnn := abs_nonneg (eps χ)
    nlinarith only [hsq, hnn]
  -- Part 1: Scaled countermodel
  have h1_sub : ∀ χ, χ ∉ S_top → f_scaled χ = 0 := by
    intro χ hχ; simp [f_scaled, hχ]
  have h1_norm : ∀ χ ∈ S_top, ‖f_scaled χ‖ = ρ * κ * ‖g_hat χ‖ := by
    intro χ hχ
    simp only [f_scaled, hχ, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_neg, norm_star]
    rw [abs_mul, abs_mul, abs_of_pos hρ_pos, abs_of_pos hκ_pos, habs_eps χ hχ, mul_one]
  have h1_en : (X.card : ℝ)⁻¹ * ∑ χ ∈ X, ‖f_scaled χ‖ ^ 2 = ρ ^ 2 * E_f := by
    have hsum : ∑ χ ∈ X, ‖f_scaled χ‖ ^ 2 = ∑ χ ∈ S_top, ‖f_scaled χ‖ ^ 2 := by
      refine (Finset.sum_subset hSX ?_).symm
      intro χ _ hχ
      rw [h1_sub χ hχ, norm_zero, zero_pow (by norm_num)]
    rw [hsum]
    have hcongr : ∑ χ ∈ S_top, ‖f_scaled χ‖ ^ 2 = (ρ ^ 2 * κ ^ 2) * ∑ χ ∈ S_top, ‖g_hat χ‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ hχ => ?_
      rw [h1_norm χ hχ]; ring
    rw [hcongr, hsum_g, hκ_sq]
    exact aux_cancel_scaled hX_pos.ne' hEg.ne'
  have h1_ann : (X.card : ℂ)⁻¹ * ∑ χ ∈ X, (eps χ : ℂ) * f_scaled χ * g_hat χ = -(U_0 : ℂ) := by
    have hsum : ∑ χ ∈ X, (eps χ : ℂ) * f_scaled χ * g_hat χ =
        ∑ χ ∈ S_top, (eps χ : ℂ) * f_scaled χ * g_hat χ := by
      refine (Finset.sum_subset hSX ?_).symm
      intro χ _ hχ
      rw [h1_sub χ hχ]; ring
    rw [hsum]
    have hcongr : ∑ χ ∈ S_top, (eps χ : ℂ) * f_scaled χ * g_hat χ =
        (-(ρ * κ) : ℂ) * ∑ χ ∈ S_top, ((‖g_hat χ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ hχ => ?_
      simp only [f_scaled, hχ, ↓reduceIte]
      have he2 : (eps χ : ℂ) * (eps χ : ℂ) = 1 := by
        exact_mod_cast (by rw [← sq]; exact heps χ hχ : eps χ * eps χ = 1)
      calc
        (eps χ : ℂ) * ((-(ρ * κ * eps χ) : ℝ) * star (g_hat χ)) * g_hat χ
            = -(ρ * κ : ℂ) * ((eps χ : ℂ) * (eps χ : ℂ)) * (star (g_hat χ) * g_hat χ) := by
                push_cast; ring
        _ = -(ρ * κ : ℂ) * ((‖g_hat χ‖ ^ 2 : ℝ) : ℂ) := by rw [he2, hstar_mul]; ring
    rw [hcongr, ← Complex.ofReal_sum, hsum_g]
    have hXc : (X.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hX_pos_nat.ne'
    have hfinal : (X.card : ℂ)⁻¹ * (-(ρ * κ : ℂ) * ((X.card : ℝ) * E_g : ℝ)) =
        -((ρ * κ * E_g : ℝ) : ℂ) := by
      push_cast
      field_simp [hXc]
    rw [hfinal, hρκEg]
  -- Part 2: Phase-tilted exact-energy countermodel
  set u_z : ℂ := ⟨-ρ, Real.sqrt (1 - ρ ^ 2)⟩
  have hu_norm : ‖u_z‖ = 1 := by
    have hns : Complex.normSq u_z = 1 := by
      simp only [Complex.normSq_apply, u_z]
      have hsq : Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - ρ ^ 2) = 1 - ρ ^ 2 :=
        Real.mul_self_sqrt (by linarith only [hρ_sq_le])
      nlinarith only [hsq]
    have h1 : ‖u_z‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hns]
    have hnn := norm_nonneg u_z
    nlinarith only [h1, hnn]
  have h2_sub : ∀ χ, χ ∉ S_top → f_tilt χ = 0 := by
    intro χ hχ; simp [f_tilt, hχ]
  have h2_norm : ∀ χ ∈ S_top, ‖f_tilt χ‖ = κ * ‖g_hat χ‖ := by
    intro χ hχ
    simp only [f_tilt, hχ, ↓reduceIte]
    change ‖u_z * ((κ * eps χ : ℝ) : ℂ) * star (g_hat χ)‖ = κ * ‖g_hat χ‖
    rw [norm_mul, norm_mul, hu_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos hκ_pos, habs_eps χ hχ, mul_one, norm_star]
  have h2_en : (X.card : ℝ)⁻¹ * ∑ χ ∈ X, ‖f_tilt χ‖ ^ 2 = E_f := by
    have hsum : ∑ χ ∈ X, ‖f_tilt χ‖ ^ 2 = ∑ χ ∈ S_top, ‖f_tilt χ‖ ^ 2 := by
      refine (Finset.sum_subset hSX ?_).symm
      intro χ _ hχ
      rw [h2_sub χ hχ, norm_zero, zero_pow (by norm_num)]
    rw [hsum]
    have hcongr : ∑ χ ∈ S_top, ‖f_tilt χ‖ ^ 2 = κ ^ 2 * ∑ χ ∈ S_top, ‖g_hat χ‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ hχ => ?_
      rw [h2_norm χ hχ]; ring
    rw [hcongr, hsum_g, hκ_sq]
    exact aux_cancel_unit hX_pos.ne' hEg.ne'
  have h2_ann_re : (-((X.card : ℂ)⁻¹ * ∑ χ ∈ X, (eps χ : ℂ) * f_tilt χ * g_hat χ)).re = U_0 := by
    have hsum : ∑ χ ∈ X, (eps χ : ℂ) * f_tilt χ * g_hat χ =
        ∑ χ ∈ S_top, (eps χ : ℂ) * f_tilt χ * g_hat χ := by
      refine (Finset.sum_subset hSX ?_).symm
      intro χ _ hχ
      rw [h2_sub χ hχ]; ring
    rw [hsum]
    have hcongr : ∑ χ ∈ S_top, (eps χ : ℂ) * f_tilt χ * g_hat χ =
        (u_z * (κ : ℂ)) * ∑ χ ∈ S_top, ((‖g_hat χ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ hχ => ?_
      simp only [f_tilt, hχ, ↓reduceIte]
      have he2 : (eps χ : ℂ) * (eps χ : ℂ) = 1 := by
        exact_mod_cast (by rw [← sq]; exact heps χ hχ : eps χ * eps χ = 1)
      calc
        (eps χ : ℂ) * (u_z * ((κ * eps χ : ℝ) : ℂ) * star (g_hat χ)) * g_hat χ
            = (u_z * (κ : ℂ)) * ((eps χ : ℂ) * (eps χ : ℂ)) * (star (g_hat χ) * g_hat χ) := by
                push_cast; ring
        _ = (u_z * (κ : ℂ)) * ((‖g_hat χ‖ ^ 2 : ℝ) : ℂ) := by rw [he2, hstar_mul]; ring
    rw [hcongr, ← Complex.ofReal_sum, hsum_g]
    have hXc : (X.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hX_pos_nat.ne'
    have hval : (X.card : ℂ)⁻¹ * ((u_z * (κ : ℂ)) * ((X.card : ℝ) * E_g : ℝ)) =
        u_z * ((κ * E_g : ℝ) : ℂ) := by
      push_cast
      field_simp [hXc]
    rw [hval, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    simp only [u_z]
    linarith [hρκEg]
  -- Part 3: Flat-amplitude super-GRH countermodel
  set af := Real.sqrt (E_f * (X.card : ℝ) / (S_top.card : ℝ))
  set ag := Real.sqrt (E_g * (X.card : ℝ) / (S_top.card : ℝ))
  have haf_pos : 0 < af := Real.sqrt_pos.mpr (div_pos (mul_pos hEf hX_pos) hS_pos)
  have hag_pos : 0 < ag := Real.sqrt_pos.mpr (div_pos (mul_pos hEg hX_pos) hS_pos)
  have haf_sq : af ^ 2 = E_f * (X.card : ℝ) / (S_top.card : ℝ) :=
    Real.sq_sqrt (div_pos (mul_pos hEf hX_pos) hS_pos).le
  have hag_sq : ag ^ 2 = E_g * (X.card : ℝ) / (S_top.card : ℝ) :=
    Real.sq_sqrt (div_pos (mul_pos hEg hX_pos) hS_pos).le
  have h3_sub : ∀ χ, χ ∉ S_top → f_flat χ = 0 ∧ g_flat χ = 0 := by
    intro χ hχ; simp [f_flat, g_flat, hχ]
  have h3_nf : ∀ χ ∈ S_top, ‖f_flat χ‖ = af := by
    intro χ hχ
    simp only [f_flat, hχ, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul,
      habs_eps χ hχ, one_mul]
    exact abs_of_pos haf_pos
  have h3_ng : ∀ χ ∈ S_top, ‖g_flat χ‖ = ag := by
    intro χ hχ
    simp only [g_flat, hχ, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos hag_pos
  have h3_enf : (X.card : ℝ)⁻¹ * ∑ χ ∈ X, ‖f_flat χ‖ ^ 2 = E_f := by
    have hsum : ∑ χ ∈ X, ‖f_flat χ‖ ^ 2 = ∑ χ ∈ S_top, ‖f_flat χ‖ ^ 2 := by
      refine (Finset.sum_subset hSX ?_).symm
      intro χ _ hχ
      rw [(h3_sub χ hχ).1, norm_zero, zero_pow (by norm_num)]
    rw [hsum]
    have hcongr : ∑ χ ∈ S_top, ‖f_flat χ‖ ^ 2 = (S_top.card : ℝ) * af ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun χ hχ => by rw [h3_nf χ hχ]
    rw [hcongr, haf_sq]
    exact aux_cancel_flat hX_pos.ne' hS_pos.ne'
  have h3_eng : (X.card : ℝ)⁻¹ * ∑ χ ∈ X, ‖g_flat χ‖ ^ 2 = E_g := by
    have hsum : ∑ χ ∈ X, ‖g_flat χ‖ ^ 2 = ∑ χ ∈ S_top, ‖g_flat χ‖ ^ 2 := by
      refine (Finset.sum_subset hSX ?_).symm
      intro χ _ hχ
      rw [(h3_sub χ hχ).2, norm_zero, zero_pow (by norm_num)]
    rw [hsum]
    have hcongr : ∑ χ ∈ S_top, ‖g_flat χ‖ ^ 2 = (S_top.card : ℝ) * ag ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun χ hχ => by rw [h3_ng χ hχ]
    rw [hcongr, hag_sq]
    exact aux_cancel_flat hX_pos.ne' hS_pos.ne'
  have h3_norm_div : ∀ χ ∈ S_top,
      ‖f_flat χ‖ = af ∧ ‖f_flat χ‖ / Real.sqrt (X.card : ℝ) = Real.sqrt (E_f / (S_top.card : ℝ)) := by
    intro χ hχ
    refine ⟨h3_nf χ hχ, ?_⟩
    rw [h3_nf χ hχ]
    dsimp [af]
    rw [← Real.sqrt_div (div_pos (mul_pos hEf hX_pos) hS_pos).le]
    congr 1
    exact aux_cancel_div hX_pos.ne' hS_pos.ne'
  have h3_ann : (X.card : ℂ)⁻¹ * ∑ χ ∈ X, (eps χ : ℂ) * f_flat χ * g_flat χ =
      -(Real.sqrt (E_f * E_g) : ℂ) := by
    have hsum : ∑ χ ∈ X, (eps χ : ℂ) * f_flat χ * g_flat χ =
        ∑ χ ∈ S_top, (eps χ : ℂ) * f_flat χ * g_flat χ := by
      refine (Finset.sum_subset hSX ?_).symm
      intro χ _ hχ
      rw [(h3_sub χ hχ).1]; ring
    rw [hsum]
    have hcongr : ∑ χ ∈ S_top, (eps χ : ℂ) * f_flat χ * g_flat χ =
        (S_top.card : ℂ) * (-(af * ag : ℝ) : ℂ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun χ hχ => ?_
      simp only [f_flat, g_flat, hχ, ↓reduceIte]
      have he2 : (eps χ : ℂ) * (eps χ : ℂ) = 1 := by
        exact_mod_cast (by rw [← sq]; exact heps χ hχ : eps χ * eps χ = 1)
      calc
        (eps χ : ℂ) * ((-(eps χ * af) : ℝ) : ℂ) * (ag : ℂ)
            = -((eps χ : ℂ) * (eps χ : ℂ)) * ((af : ℂ) * (ag : ℂ)) := by push_cast; ring
        _ = (-(af * ag : ℝ) : ℂ) := by rw [he2]; push_cast; ring
    rw [hcongr]
    have hprod_ag : af * ag = Real.sqrt (E_f * E_g) * ((X.card : ℝ) / (S_top.card : ℝ)) := by
      dsimp [af, ag]
      rw [← Real.sqrt_mul (div_pos (mul_pos hEf hX_pos) hS_pos).le]
      have harg :
          E_f * (X.card : ℝ) / (S_top.card : ℝ) * (E_g * (X.card : ℝ) / (S_top.card : ℝ)) =
            (E_f * E_g) * ((X.card : ℝ) / (S_top.card : ℝ)) ^ 2 := by ring
      rw [harg, Real.sqrt_mul hEfEg_pos.le, Real.sqrt_sq (div_pos hX_pos hS_pos).le]
    have hXc : (X.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hX_pos_nat.ne'
    have hSc : (S_top.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
    rw [hprod_ag]
    push_cast
    field_simp [hXc, hSc]
  refine ⟨⟨h1_sub, h1_en, ?_, ?_, h1_ann⟩,
    ⟨h2_sub, h2_en, h2_norm, h2_ann_re⟩,
    ⟨h3_sub, h3_enf, h3_eng, h3_norm_div, h3_ann⟩⟩
  · rw [h1_en]; nlinarith only [hρ_sq_le, hEf]
  · intro χ hχ
    rw [h1_norm χ hχ]
    have hnn : 0 ≤ κ * ‖g_hat χ‖ := mul_nonneg hκ_pos.le (norm_nonneg _)
    nlinarith only [hρ1, hnn]

end IntegerParity.Rough.SV110SplitYAndCofactor
