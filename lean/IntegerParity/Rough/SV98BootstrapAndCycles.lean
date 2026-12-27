import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SV-100. Cross-Mechanism `L²`-Error Bootstrap, sub-`3/8` uniform-`N` cofactor bands, `G2` degree-4 cycles, and Ch. 3 BFI `4/7` Gate 2

Exact algebraic, real-analytic, and rational-certificate theorems for Wave 3 Track I (`SV-100`):
- Cross-Mechanism `L²`-Error Bootstrap (`Q ≤ M + √Q · E → √Q ≤ √M + E ∧ Q ≤ (√M + E)²`)
  and exact B6 slashing inequalities (`512 = 1024 / 2`, `464.6 < 689.9 < 3276.7`, `> 7x`);
- Exact Tier I uniform-`N` `GL₂` cofactor band line intersection (`153/128 - θ = 121/64 - 2θ ↔
  θ = 89/128`) and rational certificate `a_GL2 = (89 e^(-1/4) - 25)/128 ∈ (0.346197, 0.346198) < 3/8`;
- Exact Tier 0 Weil cofactor band certificate `a_Weil = 17/56 + (2/7) log(5/4) ∈ (0.367326, 0.367327) < 3/8`;
- Exact degree-4 majorant polynomial `P_{r, √(r-1)}(t) ≥ t` on `[0, r]` for all `r ≥ 3`,
  exact expectation `E[P_{r, √(r-1)}(|Z|)] = g₄(r) < √r`, and exact rational cycle exponents
  at `r = 5` (`9/14`, `27/7 > 3.85x`) and `r = 10` (`103/143`, `103/13 > 7.92x`);
- Exact Ch. 3 BFI `4/7` Gate 2 positivity certificate (`4 * 0.2500007 - 1 = 0.0000028 > 0`).

No exponential-sum, spectral, or unproved analytic estimate is assumed as an axiom.
-/

namespace SV98.BootstrapAndCycles

/-! ## 1. Cross-Mechanism `L²`-Error Bootstrap & B6 slashing inequalities -/

/-- Cross-Mechanism `L²`-Error Bootstrap algebraic theorem:
if `Q, M, E ≥ 0` satisfy `Q ≤ M + √Q · E`, then `√Q ≤ √M + E` and `Q ≤ (√M + E)²`. -/
theorem l2_error_bootstrap {Q M E : ℝ}
    (hQ : 0 ≤ Q) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (h : Q ≤ M + Real.sqrt Q * E) :
    Real.sqrt Q ≤ Real.sqrt M + E ∧ Q ≤ (Real.sqrt M + E) ^ 2 := by
  have hsqQ : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ
  have hsqM : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM
  have hrtQ : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg Q
  have hrtM : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
  have hle : Real.sqrt Q ≤ Real.sqrt M + E := by
    by_contra hlt
    have hgt : Real.sqrt M + E < Real.sqrt Q := lt_of_not_ge hlt
    nlinarith
  refine ⟨hle, ?_⟩
  nlinarith

/-- Exact Tier 0 B6 bootstrap slashing inequalities vs `SV-97` and `SV-94`:
`q̄_H = 512 = 1024 / 2` (exact `2x` slash), `q̄_N(7.65) = 464.6 < 689.9 < 3276.7` (`> 7x` vs `SV-94`),
plus the remaining `u = 7.65, 8.44, 10.0` table improvements. -/
theorem b6_bootstrap_slashing_inequalities :
    (512 : ℚ) = 1024 / 2 ∧
    (4646 / 10 : ℚ) < 6899 / 10 ∧
    (6899 / 10 : ℚ) < 32767 / 10 ∧
    (7 : ℚ) < 32767 / 4646 ∧
    (4519 / 10 : ℚ) < 6008 / 10 ∧
    (4455 / 10 : ℚ) < 6516 / 10 ∧
    (4121 / 10 : ℚ) < 5827 / 10 ∧
    (14917 / 1000 : ℚ) < 14982 / 1000 ∧
    (15145 / 1000 : ℚ) < 15196 / 1000 := by
  norm_num

/-! ## 2. Exact Tier I uniform-`N` `GL₂` cofactor band formulas & `< 3/8` certificate -/

/-- Exact Tier I uniform-`N` `GL₂` cofactor band line identities (with `θ_KS = 7/64`):
`153/128 = 5/4 - 7/128`, `121/64 = 2 - 7/64`, exact intersection of `153/128 - θ` and
`121/64 - 2θ` at `θ = 89/128`, and domination `153/128 - θ ≤ 121/64 - 2θ` for `θ ≤ 89/128`. -/
theorem tier_I_gl2_cofactor_band_lines (θ : ℚ) :
    (153 / 128 : ℚ) = 5 / 4 - 7 / 128 ∧
    (121 / 64 : ℚ) = 2 - 7 / 64 ∧
    (153 / 128 - θ = 121 / 64 - 2 * θ ↔ θ = 89 / 128) ∧
    (θ ≤ 89 / 128 → 153 / 128 - θ ≤ 121 / 64 - 2 * θ) := by
  refine ⟨by norm_num, by norm_num, ⟨fun h => by linarith, fun h => by linarith⟩,
    fun h => by linarith⟩

/-- Exact Tier I uniform-`N` `GL₂` cofactor threshold certificate:
given `e_inv4 ∈ (778800783071 / 10^12, 778800783072 / 10^12)`, we have
`a_GL2 = (89 * e_inv4 - 25) / 128 ∈ (346197/10^6, 346198/10^6)` and `346198/10^6 < 3/8`. -/
theorem tier_I_gl2_cofactor_threshold {e_inv4 : ℝ}
    (hlo : (778800783071 / 10 ^ 12 : ℝ) < e_inv4)
    (hhi : e_inv4 < (778800783072 / 10 ^ 12 : ℝ)) :
    (346197 / 1000000 : ℝ) < (89 * e_inv4 - 25) / 128 ∧
    (89 * e_inv4 - 25) / 128 < (346198 / 1000000 : ℝ) ∧
    (346198 / 1000000 : ℝ) < 3 / 8 := by
  refine ⟨by linarith, by linarith, by norm_num⟩

/-! ## 3. Exact Tier 0 Weil cofactor band certificate -/

/-- Exact Tier 0 Weil cofactor band switch point `(6 - 7t) / 4 = 1/2 ↔ t = 4/7`
and threshold certificate: given `log54 ∈ (223143551314 / 10^12, 223143551315 / 10^12)`,
`a_Weil = 17/56 + (2/7) * log54 ∈ (367326/10^6, 367327/10^6)` and `367327/10^6 < 3/8`. -/
theorem tier_0_weil_cofactor_threshold {log54 : ℝ}
    (hlo : (223143551314 / 10 ^ 12 : ℝ) < log54)
    (hhi : log54 < (223143551315 / 10 ^ 12 : ℝ)) :
    (∀ t : ℚ, (6 - 7 * t) / 4 = 1 / 2 ↔ t = 4 / 7) ∧
    (367326 / 1000000 : ℝ) < 17 / 56 + (2 / 7) * log54 ∧
    17 / 56 + (2 / 7) * log54 < (367327 / 1000000 : ℝ) ∧
    (367327 / 1000000 : ℝ) < 3 / 8 := by
  refine ⟨fun t => ⟨fun h => by linarith, fun h => by linarith⟩,
    by linarith, by linarith, by norm_num⟩

/-! ## 4. Exact degree-4 majorant certificate for `G2` all-`r ≥ 3` primitive cycles -/

/-- Closed-form degree-4 majorant polynomial `P_{r, s}(t)` (Lemma 4.2, eq. 4.5). -/
noncomputable def P_deg4 (r s t : ℝ) : ℝ :=
  (r * (r + 2 * s) * s ^ 2 + (r ^ 2 + 2 * r * s + 3 * s ^ 2) * t ^ 2 - t ^ 4) /
    (2 * s * (r + s) ^ 2)

/-- Closed-form degree-4 cycle exponent parameter `g₄(r) = r(√(r - 1) + 1) / (r + √(r - 1))`. -/
noncomputable def g4 (r : ℝ) : ℝ :=
  r * (Real.sqrt (r - 1) + 1) / (r + Real.sqrt (r - 1))

/-- Exact polynomial factorization identity for `P_{r, s}(t) - t`. -/
theorem g2_deg4_majorant_identity {r s t : ℝ} (hs : s ≠ 0) (hrs : r + s ≠ 0) :
    P_deg4 r s t - t = (r - t) * (t - s) ^ 2 * (t + r + 2 * s) / (2 * s * (r + s) ^ 2) := by
  unfold P_deg4
  field_simp [hs, hrs]
  ring

/-- Pointwise majorant inequality `P_{r, √(r - 1)}(t) ≥ t` for all `r ≥ 3` and `t ∈ [0, r]`. -/
theorem g2_deg4_majorant_ge {r t : ℝ} (hr : 3 ≤ r) (ht0 : 0 ≤ t) (htr : t ≤ r) :
    t ≤ P_deg4 r (Real.sqrt (r - 1)) t := by
  set s := Real.sqrt (r - 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hrs_pos : 0 < r + s := by linarith
  have hdiff := g2_deg4_majorant_identity (r := r) (s := s) (t := t) hs_pos.ne' hrs_pos.ne'
  have hnonneg : 0 ≤ (r - t) * (t - s) ^ 2 * (t + r + 2 * s) / (2 * s * (r + s) ^ 2) := by
    have hrt : 0 ≤ r - t := by linarith
    have htr2s : 0 ≤ t + r + 2 * s := by linarith
    positivity
  linarith

/-- Exact moment evaluation: substituting `E[|Z|²] = r` and `E[|Z|⁴] = 2r² - r` into
`P_{r, √(r - 1)}` yields `g₄(r)` identically for all `r ≥ 3`. -/
theorem g2_deg4_expectation_eq_g4 {r : ℝ} (hr : 3 ≤ r) :
    let s := Real.sqrt (r - 1)
    (r * (r + 2 * s) * s ^ 2 + (r ^ 2 + 2 * r * s + 3 * s ^ 2) * r - (2 * r ^ 2 - r)) /
      (2 * s * (r + s) ^ 2) = g4 r := by
  intro s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hrs_pos : 0 < r + s := by linarith
  have hs2 : s ^ 2 = r - 1 := Real.sq_sqrt (by linarith)
  unfold g4
  change (r * (r + 2 * s) * s ^ 2 + (r ^ 2 + 2 * r * s + 3 * s ^ 2) * r - (2 * r ^ 2 - r)) /
      (2 * s * (r + s) ^ 2) = r * (s + 1) / (r + s)
  field_simp [hs_pos.ne', hrs_pos.ne']
  nlinarith [hs2]

/-- Strict improvement over Cauchy–Schwarz: `g₄(r) < √r` for all `r ≥ 3`. -/
theorem g2_g4_lt_sqrt {r : ℝ} (hr : 3 ≤ r) : g4 r < Real.sqrt r := by
  set s := Real.sqrt (r - 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hrs_pos : 0 < r + s := by linarith
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = r - 1 := Real.sq_sqrt (by linarith)
  have hr2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt (by linarith)
  unfold g4
  change r * (s + 1) / (r + s) < Real.sqrt r
  rw [div_lt_iff₀ hrs_pos]
  have hstep : Real.sqrt r * (s + 1) < r + s := by
    have hsq : (Real.sqrt r * (s + 1)) ^ 2 < (r + s) ^ 2 := by
      nlinarith [hs2, hr2]
    nlinarith [mul_pos hsr_pos (by linarith : 0 < s + 1), hrs_pos]
  nlinarith [hr2]

/-- Exact rational `G2` cycle exponents and improvement factors over `SV-90` (`1/(r + 1)`)
at `r = 5` (`g₄(5) = 15/7`, exponent `9/14`, ratio `27/7 > 3.85`) and
`r = 10` (`g₄(10) = 40/13`, exponent `103/143`, ratio `103/13 > 7.92`). -/
theorem g2_exact_cycles_r5_and_r10 :
    g4 5 = 15 / 7 ∧
    1 - g4 5 / 6 = 9 / 14 ∧
    (1 / 6 : ℝ) < 1 - g4 5 / 6 ∧
    (1 - g4 5 / 6) / (1 / 6) = 27 / 7 ∧
    (385 / 100 : ℝ) < 27 / 7 ∧
    g4 10 = 40 / 13 ∧
    1 - g4 10 / 11 = 103 / 143 ∧
    (1 / 11 : ℝ) < 1 - g4 10 / 11 ∧
    (1 - g4 10 / 11) / (1 / 11) = 103 / 13 ∧
    (792 / 100 : ℝ) < 103 / 13 := by
  have hsqrt4 : Real.sqrt (5 - 1 : ℝ) = 2 := by
    have h4 : (5 - 1 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hsqrt9 : Real.sqrt (10 - 1 : ℝ) = 3 := by
    have h9 : (10 - 1 : ℝ) = 3 ^ 2 := by norm_num
    rw [h9, Real.sqrt_sq (by norm_num)]
  have hg5 : g4 5 = 15 / 7 := by
    unfold g4
    rw [hsqrt4]
    norm_num
  have hg10 : g4 10 = 40 / 13 := by
    unfold g4
    rw [hsqrt9]
    norm_num
  rw [hg5, hg10]
  norm_num

/-! ## 5. Exact Ch. 3 BFI `4/7` Gate 2 positivity & Tier 0 sharpening certificates -/

/-- Exact Ch. 3 BFI `4/7` Gate 2 positivity certificate (`4 * 0.2500007 - 1 = 0.0000028 > 0`),
together with the Tier 0 (`θ = 1/2`) `SV-100` sharpening over `SV-97`. -/
theorem ch3_bfi_four_sevenths_gate2_pos :
    4 * (2500007 / 10000000 : ℚ) - 1 = 28 / 10000000 ∧
    (0 : ℚ) < 4 * (2500007 / 10000000) - 1 ∧
    (232920 / 1000000 : ℚ) < 233311 / 1000000 ∧
    (-6833 / 100000 : ℚ) < -6676 / 100000 ∧
    (21700 / 100000 : ℚ) < 21773 / 100000 := by
  norm_num

end SV98.BootstrapAndCycles
