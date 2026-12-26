import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Directed endpoint bounds for the six-mark Chen calculations

The inequalities below use the upper ends for twoK, J and costs, and the
lower ends for L and S6. They do not establish the analytic sieve inputs.
The old rational examples in the companion package have different endpoints.
-/

namespace SV70

private theorem cost_floor {k K L l j J d : ℝ}
    (hk : 0 ≤ k) (hK : k ≤ K) (hL : l ≤ L) (hJ : J ≤ j) (hj : 0 ≤ j)
    (hd : d < l - K * j) : d < L - k * J :=
  hd.trans_le (sub_le_sub hL ((mul_le_mul_of_nonneg_left hJ hk).trans
    (mul_le_mul_of_nonneg_right hK hj)))

private theorem pair_floor {k K L l j J b t d δ : ℝ}
    (hk : 0 ≤ k) (hK : k ≤ K) (hL : l ≤ L) (hJ : J ≤ j)
    (hj : 0 ≤ j) (hb : 0 < 1 / b) (ht : 0 ≤ t)
    (hseries : 1 / b < ∑ i ∈ Finset.range 8, t ^ i / (Nat.factorial i : ℝ))
    (hd : d < l - K * j) (hδ : δ < l - K * (j + t)) :
    d < L - k * J ∧ δ < L - k * (J + Real.log (1 / b)) := by
  have hv : Real.log (1 / b) < t :=
    (Real.log_lt_iff_lt_exp hb).mpr (hseries.trans_le (Real.sum_le_exp_of_nonneg ht 8))
  exact ⟨cost_floor hk hK hL hJ hj hd,
    cost_floor hk hK hL (add_le_add hJ hv.le) (add_nonneg hj ht) hδ⟩

/-- SV-70. The WZS pair is fixed. The independent lower and upper endpoints
for L and J may be replaced by any stronger bounds. -/
theorem chen_2H_outward {twoK L J : ℝ} (hk : 0 ≤ twoK)
    (hK : twoK ≤ 675734042 / 100000000)
    (hL : 520572725 / 100000000 ≤ L) (hJ : J ≤ 473468914618 / 1000000000000) :
    let Lw : ℝ := 520025515 / 100000000
    let Jw : ℝ := 396966088350619 / 838252800000000
    (2000224 / 1000000 < Lw - twoK * Jw ∧
      6 / 10000000 < Lw - twoK * (Jw + Real.log (1 / (743782 / 1000000)))) ∧
    (20063366 / 10000000 < L - twoK * J ∧
      6 / 1000000 < L - twoK * (J + Real.log (1 / (743110 / 1000000)))) := by
  dsimp only
  constructor
  · refine pair_floor (t := 2960075 / 10000000) hk hK le_rfl le_rfl ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine pair_floor (t := 29691121 / 100000000) hk hK hL hJ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem log_price :
    12014431 / 100000000 < Real.log (53 / 47) ∧
    Real.log (53 / 47) < 12014432 / 100000000 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 53 / 47)]
    refine lt_of_le_of_lt (Real.exp_bound' (n := 8) (by norm_num) (by norm_num)
      (by decide)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 53 / 47)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The old display 0.811856 fails at the allowed upper endpoint.
The lower comparison concerns that endpoint, not every smaller price. -/
theorem balanced_box_outward {twoK : ℝ} (hK : twoK ≤ 675734042 / 100000000) :
    811856 / 1000000 < (675734042 / 100000000) * Real.log (53 / 47) ∧
    twoK * Real.log (53 / 47) < 811857 / 1000000 ∧
    (66999738 / 10000000) * Real.log (53 / 47) < 804964 / 1000000 ∧
    (65653412 / 10000000) * Real.log (53 / 47) < 788789 / 1000000 ∧
    (64974841 / 10000000) * Real.log (53 / 47) < 780636 / 1000000 := by
  obtain ⟨hl, hu⟩ := log_price
  have hp : 0 ≤ Real.log (53 / 47) := by linarith only [hl]
  have h := mul_le_mul_of_nonneg_right hK hp
  exact ⟨by linarith only [hl], by linarith only [hu, h], by linarith only [hu],
    by linarith only [hu], by linarith only [hu]⟩

/-- The intermediate price is a hypothesis here. The two central comparisons
use the historical displayed components as rational inputs. -/
theorem historical_price_comparison {twoK L J : ℝ} (hk : 0 ≤ twoK)
    (hK : twoK ≤ 66999738 / 10000000)
    (hL : 520572725 / 100000000 ≤ L) (hJ : J ≤ 473468915 / 1000000000) :
    (20334979 / 10000000 < L - twoK * J ∧
      2 / 1000000 < L - twoK * (J + Real.log (1 / (738224 / 1000000)))) ∧
    (915535 / 1000000 < (3168736 / 1000000 : ℝ) - 871598 / 1000000 -
      (337867021 / 100000000) * (408919 / 1000000)) ∧
    927264 / 1000000 < 3168736 / 1000000 - 871598 / 1000000 -
      twoK / 2 * (408919 / 1000000) := by
  refine ⟨?_, by norm_num, by linarith only [hK]⟩
  refine pair_floor (t := 30350799 / 100000000) hk hK hL hJ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial]

/-- SV-83. The first bound uses the fixed SV-70 lower endpoint.
The second uses the independent 8/13 input and its own unbalanced threshold. -/
theorem eight_thirteenths_outward {twoK L J : ℝ} (hk : 0 ≤ twoK)
    (hK : twoK ≤ 65653412 / 10000000)
    (hL : 533903290 / 100000000 ≤ L) (hJ : J ≤ 473468915 / 1000000000) :
    let L₀ : ℝ := 520572725 / 100000000
    (2097242 / 1000000 < L₀ - twoK * J ∧
      2 / 1000000 < L₀ - twoK * (J + Real.log (1 / (726555 / 1000000)))) ∧
    (22305479 / 10000000 < L - twoK * J ∧
      7 / 1000000 < L - twoK * (J + Real.log (1 / (711952 / 1000000)))) := by
  dsimp only
  constructor
  · refine pair_floor (t := 31944111 / 100000000) hk hK le_rfl hJ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine pair_floor (t := 33974480 / 100000000) hk hK hL hJ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num [Finset.sum_range_succ, Nat.factorial]

/-- SV-82. A twin-sieve endpoint calculation, conditional on the stated inputs. -/
theorem twin_outward {twoK L J : ℝ} (hk : 0 ≤ twoK)
    (hK : twoK ≤ 64974841 / 10000000)
    (hL : 549149505 / 100000000 ≤ L) (hJ : J ≤ 473468915 / 1000000000) :
    2129370 / 1000000 < 520572725 / 100000000 - twoK * J ∧
    2415138 / 1000000 < L - twoK * J ∧
    3 / 1000000 < L - twoK * (J + Real.log (1 / (689559 / 1000000))) := by
  constructor
  · exact cost_floor hk hK le_rfl hJ (by norm_num) (by norm_num)
  · refine pair_floor (t := 37170303 / 100000000) hk hK hL hJ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Central sixth-root comparisons, with the full eight-decimal input required
for the 8/13 bound. No assertion about an optimum over continuous kernels. -/
theorem central_prices_outward {k₀ k₈ kₜ S₈ B₈ E₈ Sₜ Bₜ Eₜ : ℝ}
    (h₀ : 0 ≤ k₀) (hc₀ : k₀ ≤ 337867021 / 100000000)
    (h₈ : 0 ≤ k₈) (hc₈ : k₈ ≤ 32826706 / 10000000)
    (hₜ : 0 ≤ kₜ) (hcₜ : kₜ ≤ 32487421 / 10000000)
    (hs₈ : 318971256 / 100000000 ≤ S₈) (hb₈ : B₈ ≤ 102772243 / 100000000)
    (he₈ : E₈ ≤ 34772950 / 100000000)
    (hsₜ : 3196258 / 1000000 ≤ Sₜ) (hbₜ : Bₜ ≤ 1111720 / 1000000)
    (heₜ : Eₜ ≤ 318892 / 1000000) :
    (987126 / 1000000 < S₈ - B₈ - k₀ * E₈ ∧
      1020508 / 1000000 < S₈ - B₈ - k₈ * E₈) ∧
    (1007107 / 1000000 < Sₜ - Bₜ - k₀ * Eₜ ∧
      1048540 / 1000000 < Sₜ - Bₜ - kₜ * Eₜ) := by
  have hl₈ := sub_le_sub hs₈ hb₈
  have hlₜ := sub_le_sub hsₜ hbₜ
  exact ⟨⟨cost_floor h₀ hc₀ hl₈ he₈ (by norm_num) (by norm_num),
    cost_floor h₈ hc₈ hl₈ he₈ (by norm_num) (by norm_num)⟩,
    ⟨cost_floor h₀ hc₀ hlₜ heₜ (by norm_num) (by norm_num),
    cost_floor hₜ hcₜ hlₜ heₜ (by norm_num) (by norm_num)⟩⟩

end SV70
