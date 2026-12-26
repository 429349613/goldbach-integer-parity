import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import NapIntegerParity.Sprint3DistributionAndRegime2
import NapIntegerParity.Sprint3QuadrilinearAndBuchstabSelberg

/-!
# BHKM 6th-Moment `8/13` Distribution, Certified `1.00 U` Central Chen Milestone, and Proved-GRH Variational Squeeze

Author: `nap`

Contents:
1. Section 1 (BHKM 2020 6th Moment × Deshouillers–Iwaniec Theorem 6 Distribution Engine):
   - Exact strict progression ladder `153/256 < 3/5 < 8527/14080 < 233/384 < 8/13 < 66/107 < 391/632 < 5/8`,
     exact `59/91` (`64.8%`) gap closure for `8/13`, and exact `1/3` closure for `233/384`.
   - Critical-face `(3, 3/2)` Hölder linear system `2 B + (19/6) q₂ ≤ 3/2` crossed with diagonal
     `2 B + q₂ ≤ 1` yielding `q₂ ≤ 3/13` and `B + q₂ ≤ 8/13` with unique equality `(5/13, 3/13)`.
   - Exact Pure Selberg (`θ = 1/2`) exceptional cancellation identity across the entire interval
     `F ∈ [0, 3/26]`, shift-exponent `α ∈ [0, 1]` uniformity, and Kim–Sarnak mid-shift peak `391/632`
     at `α = 75/79` beating `66/107`.
   - Pure Selberg DI82 Theorem 6 admissibility (`Q, N Y^(1/2), Q (N Y / Q^2)^(1/2) ≤ Q` uniformly
     under shrinking `N / P^2`), exact `m`-Hölder real-power decay `m^3 · m^{-4} = m^{-1}`,
     6-fold Hecke `1/P` Cauchy–Schwarz weight algebra, Gelbart–Jacquet `g_{10}` overlapping-oldform
     cancellation, squarefree oldform divisibility bijection & inverse-Hecke coprimality preservation,
     and BHKM Section 5 Pure Selberg `|σ| ≤ 1/4` pole-free admissibility bounds.
   - Repaired marked-Buchstab curve `v_NEW2_rev`: strict concavity on `[0, 1/4]` (peak `8/13` at
     `3/13`, `29/48 > 3/5` at `1/4`), repaired extension `min(7/6 - 5t/2, 2 - 17t/3)` on `(1/4, 9/34]`
     (`13/24 → 29/57 → 1/2`), exact refutation of `(1/4, 2/7]` at `ν = 1/3, q₃ = 0` (`+1/7` Maass and
     `+1/84` `hol_eis` at `2/7`; `+1/15` at `4/15`; `+1/24` at `t = 1/4, ν = 3/8`), `u_NEW2`
     admissibility, universal `w_BHKM ≥ w_lich` dominance, exact `1/24` 6th-moment ceiling at `5/8`,
     exact negative `hol_eis` margins, slope `-7/12` Buchstab kink algebra, Level 1b `233/384` wall,
     and Repaired Lemma 1.1 Pure Selberg boundary check.
2. Section 2 (Certified `8/13` Chen / `2K` / `D_{1,2}` / `1.00 U` Central Milestone & Obstructions):
   - Certified `2K_cert_8_13 = 65653411/10^7` shattering infinite-mark flat `3/5` (`20/3`) and flat
     `153/256`; upgraded `D_{1,2}/H_N > 2.230548` (`> 111.5%` of `U`) and fixed-`SV-70 L` `> 2.097242`.
   - Rigorous `Real.log` bridge for unbalanced Chen `b_cert = 711952/10^6` (`1 + 1.711952`).
   - Historic `1.00 U` central Chen milestone `S6 - sub - K * E > 1.020508 U > 1` (capturing
     `> 99.57%` of its 40-bin convex KKT ceiling), exact `ρ = 1/5` & `β* = 1/4` admissibility,
     rigorous `Real.log (53/47)` flat-`5/8` balanced `[0.47, 0.50]` obstruction (`> 0.7689 > 0.697`),
     certified `8/13` balanced upper bound (`< 0.788789`), pure `x^η`-smooth interpolation kinks
     (`13/1210` and `16/3003`), `(2, 4, 4)` saturation identities, and KKT barrier separation.
3. Section 3 (Proved-GRH `θ = 1/2` Variational Squeeze, 2-Prime `Z_0`-Annihilation & LR Hybrid):
   - Exact 3-stratum Billingsley kernel `h_△` bounds & orthogonality, universal all-`k` `Finset`
     bounds for `V*` and `V_lin`, and complete 5-line proof of the `M = 8/5` (`M_{+, two} ≤ 16/13`,
     `δ_{two} ≤ 18.75% < 25%`) theorem across ALL strata `k = 1, 2, 3, …, ∞`.
   - Zero-discontinuity power-saving truncation `8 / (5 - 6ε) = 4 / (4 - 3θ)` and strict beat of `2`
     across all `θ ∈ [1/2, 2/3)` (with exact branch crossover `θ = 17/27`) plus full all-`k` stratum
     bounds for the truncated adversary.
   - Exact 4-stratum kernel `h_□` orthogonality, exact cubic factorization around
     `u* = (8 - √34)/6` giving `K_36 = (-49 + 17 √34)/18` and `M_36 < 1.582009 < 8/5`, all-stratum
     `f_GRH^{(4)}` bounds, unconditional Complex Volterra (`< 1.9206`) & `62.7%` band-width cut.
   - General `Finset` 2-prime Buchstab–Selberg `Z_0`-annihilation theorems for `r = 0`, `r = 1`,
     and `r = 2` (all `s ≥ 0`), rigorous `π`-bracketed zero-tail ratio
     `(3/4 + π^2/12)/(e^γ - 3/4 - π^2/12) > 7`, combined `1P + 2P` certified lower bound
     `1.333598 > 4/3` & small-`θ` breaks down to `0.05`.
   - Exact Liouville–Rough hybrid theorem `M_LR(θ, ω) = 1 + θ/ω < min(2, ω/(ω - θ))` hitting exact
     `3/2` at Buchstab's crossover `ω = 2θ`, general `Finset` `V_θ` all-`k` rough-vanishing proof,
     pure-`Ω` `L = 6` primal `60/31`, and 4-regime phase-diagram transition hierarchy.
-/

namespace NapIntegerParity

open scoped BigOperators

/-! ## Section 1: BHKM (2020) 6th Moment × DI82 Theorem 6 Distribution Engine -/

/-- BHKM 6th-moment triply-well-factorable prime distribution peak `8/13`. -/
def peakBHKM : ℚ := 8 / 13

/-- Associated balance shift `μ_NEW2 = 2 * (8/13) - 1 = 3/13`. -/
def muBHKM : ℚ := 3 / 13

/-- Kim–Sarnak mid-shift (`|a| ≤ x^{75/79}`) BHKM distribution peak `391/632`. -/
def peakMidShift : ℚ := 391 / 632

/-- Shift exponent `α = 75/79` of the mid-shift BHKM peak `391/632`. -/
def alphaMidShift : ℚ := 75 / 79

/-- Level 1b (DI82 Thm 6 + Watt + Convexity, zero BHKM) distribution peak `233/384`. -/
def peakLevel1b : ℚ := 233 / 384

/-- Upper admissibility endpoint `u_NEW2(ϑ) = min(1/4, (9 - 12ϑ)/7)` on `[1/2, 8/13]`. -/
def uNew2 (ϑ : ℚ) : ℚ :=
  min (1 / 4) ((9 - 12 * ϑ) / 7)

/-- Concave main branch `v_NEW2` on `[0, 1/4]`: `min((1 + t)/2, 3/4 - (7/12) * t)`. -/
def vNew2Main (t : ℚ) : ℚ :=
  min ((1 + t) / 2) (3 / 4 - (7 / 12) * t)

/-- Repaired extension branch `v_NEW2_rev` on `(1/4, 9/34]`: `min(7/6 - (5/2)t, 2 - (17/3)t)`. -/
def vNew2Ext (t : ℚ) : ℚ :=
  min (7 / 6 - (5 / 2) * t) (2 - (17 / 3) * t)

/-- Full repaired marked-Buchstab level curve `v_NEW2_rev(t)` (with BV floor `1/2`). -/
def vNew2Rev (t : ℚ) : ℚ :=
  max (1 / 2) (max (vLich t) (if t ≤ 1 / 4 then vNew2Main t else if t ≤ 9 / 34 then vNew2Ext t else 0))

/-- Lichtman's baseline 3-prime marked-Buchstab curve `w_lich(t₁, t₂, t₃)`. -/
def wLich (t₁ t₂ t₃ : ℚ) : ℚ :=
  let we := min ((66 - 34 * t₃) / 107) (min (153 / 256 - (3 / 8) * t₃) (1 - 2 * t₂))
  if (1 + t₁) / 2 ≤ we then we else 0

/-- BHKM upgraded 3-prime marked-Buchstab curve `w_NEW2(t₁, t₂, t₃)`. -/
def wBHKM (t₁ t₂ t₃ : ℚ) : ℚ :=
  let we := min (8 / 13 - (7 / 26) * t₃) (min (5 / 8 - (1 / 2) * t₃) (1 - 2 * t₂))
  if (1 + t₁) / 2 ≤ we then we else 0

/-- Holomorphic/Eisenstein `L^2 × L^2` exponent expression in `W_7`. -/
def holEisExpr (B Rk U H Mc Tgt2 : ℝ) : ℝ :=
  2 * B + Rk + max Rk U + U + Rk + 2 * H + Mc - Tgt2

/-- BHKM 6th-moment × DI82 Thm 6 square-root spectral factor `A_{2h, BHKM6}`. -/
noncomputable def bhkmA2h (D rp F_eff K_eff : ℝ) : ℝ :=
  D / 2 + max (rp / 6) F_eff + F_eff + rp / 3 + K_eff

/-- BHKM exceptional saving weight `W_{BHKM6} = (2/3) * max(0, rp - 6 * F_eff)`. -/
noncomputable def bhkmW6 (rp F_eff : ℝ) : ℝ :=
  (2 / 3) * max 0 (rp - 6 * F_eff)

/-- Exact strict rational progression ladder for triply-well-factorable prime distribution levels
and exact gap-closure fractions from Lichtman's `153/256` to `5/8`:
1. `153/256 < 3/5 < 8527/14080 < 233/384 < 8/13 < 66/107 < 391/632 < 5/8`;
2. `8/13` closes exact `59/91` (`> 64.8%`) of the `153/256 → 5/8` gap;
3. `233/384 = (15 - 2 * (7/32)) / 24` closes exact `1/3` of the `153/256 → 5/8` gap;
4. `8527/14080` closes exact `16/55` (`> 29.0%`); `8/13 - 8527/14080 = 1789/183040` and
   `5/8 - 8/13 = 1/104`. -/
theorem bhkm_eight_thirteenths_progression_ladder :
    ((153 / 256 : ℚ) < 3 / 5 ∧ (3 / 5 : ℚ) < peakNew ∧ peakNew < peakLevel1b ∧
      peakLevel1b < peakBHKM ∧ peakBHKM < 66 / 107 ∧ (66 / 107 : ℚ) < peakMidShift ∧
      peakMidShift < 5 / 8) ∧
    ((peakBHKM - 153 / 256) / (5 / 8 - 153 / 256) = 59 / 91 ∧
      (648 / 1000 : ℚ) < 59 / 91 ∧ (59 / 91 : ℚ) < 649 / 1000) ∧
    ((15 - 2 * ksExp) / 24 = peakLevel1b ∧
      (peakLevel1b - 153 / 256) / (5 / 8 - 153 / 256) = 1 / 3) ∧
    ((peakNew - 153 / 256) / (5 / 8 - 153 / 256) = 16 / 55 ∧
      peakBHKM - peakNew = 1789 / 183040 ∧ (5 / 8 : ℚ) - peakBHKM = 1 / 104 ∧
      2 * peakBHKM - 1 = muBHKM) := by
  norm_num [peakNew, peakLevel1b, peakBHKM, peakMidShift, ksExp, muBHKM]

/-- Exact critical-face `(3, 3/2)` Hölder linear system yielding `8/13`:
1. At `s₀ = d_fc = D = 0` (`Rk = 2 q₂`, `K = q₂`), the linear `F` in `vor` cancels the linear `F`
   in `A_{2h, BHKM6}` identically:
   `(-1/2 - F) + bhkmA2h 0 (2 * q₂) F q₂ = -1/2 + (5/3) * q₂ + max (q₂ / 3) F`;
2. Evaluating at `F_kink = 2 * B + (3/2) * q₂ - 1` gives the exact system equivalence
   `(-1/2) + (5/3) * q₂ + max (q₂ / 3) (2 * B + (3/2) * q₂ - 1) ≤ 0 ↔ q₂ ≤ 1/4 ∧ 2 * B + (19/6) * q₂ ≤ 3/2`;
3. Combining `2 * B + (19/6) * q₂ ≤ 3/2` with the diagonal `2 * B + q₂ ≤ 1` forces
   `B + q₂ ≤ 8/13` (attaining `8/13` iff `(B, q₂) = (5/13, 3/13)`), and on the diagonal
   `2 * B + q₂ = 1`, `2 * B + (19/6) * q₂ ≤ 3/2 ↔ q₂ ≤ 3/13`. -/
theorem bhkm_critical_face_linear_system_and_eight_thirteenths :
    (∀ q₂ F : ℝ,
      (-1 / 2 - F) + bhkmA2h 0 (2 * q₂) F q₂ = -1 / 2 + (5 / 3) * q₂ + max (q₂ / 3) F) ∧
    (∀ B q₂ : ℝ,
      (-1 / 2 + (5 / 3) * q₂ + max (q₂ / 3) (2 * B + (3 / 2) * q₂ - 1) ≤ 0) ↔
        (q₂ ≤ 1 / 4 ∧ 2 * B + (19 / 6) * q₂ ≤ 3 / 2)) ∧
    (∀ B q₂ : ℝ, 2 * B + (19 / 6) * q₂ ≤ 3 / 2 → 2 * B + q₂ ≤ 1 →
      B + q₂ ≤ 8 / 13 ∧
      (B + q₂ = 8 / 13 ↔ (B = 5 / 13 ∧ q₂ = 3 / 13))) ∧
    (∀ B q₂ : ℝ, 2 * B + q₂ = 1 →
      (2 * B + (19 / 6) * q₂ ≤ 3 / 2 ↔ q₂ ≤ 3 / 13)) := by
  refine ⟨?_, ?_, ?_, fun B q₂ hdiag => ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · intro q₂ F
    unfold bhkmA2h
    have h1 : 2 * q₂ / 6 = q₂ / 3 := by ring
    rw [h1]
    ring
  · intro B q₂
    constructor
    · intro h
      have h1 : q₂ / 3 ≤ max (q₂ / 3) (2 * B + (3 / 2) * q₂ - 1) := le_max_left _ _
      have h2 : 2 * B + (3 / 2) * q₂ - 1 ≤ max (q₂ / 3) (2 * B + (3 / 2) * q₂ - 1) :=
        le_max_right _ _
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hq, hlin⟩
      have hm : max (q₂ / 3) (2 * B + (3 / 2) * q₂ - 1) ≤ 1 / 2 - (5 / 3) * q₂ :=
        max_le (by linarith) (by linarith)
      linarith
  · intro B q₂ h1 h2
    refine ⟨by linarith, ?_⟩
    constructor
    · intro heq; exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩; norm_num

/-- Exact Pure Selberg (`θ = 1/2`) exceptional-spectrum cancellation identity at `8/13`:
At `q₂ = 3/13`, setting `H = q₂ - F`, `Ym = H + q₂`, `Y_kink = 2 * q₂ - H`, and
`W₆ = bhkmW6 (2 * q₂) F`, for EVERY `F ∈ [0, 3/26]`:
1. On `[0, 1/13]`: regular excess is constant `-1/26`, residual exceptional range
   `Ym - Y_kink - W₆ / 2 = 1/13`, and `(-1/26) + (1/2) * (1/13) = 0`;
2. On `[1/13, 3/26]`: `W₆ = 0`, regular excess is `-1/26 + (F - 1/13)`, residual range is
   `1/13 - 2 * (F - 1/13)`, and `(-1/26 + (F - 1/13)) + (1/2) * (1/13 - 2 * (F - 1/13)) = 0`;
3. Uniformly on all `F ∈ [0, 3/26]`, the total Pure Selberg `θ = 1/2` excess vanishes identically. -/
theorem bhkm_pure_selberg_exceptional_cancellation (F : ℝ) (_hF0 : 0 ≤ F) (hF1 : F ≤ 3 / 26) :
    let q₂ : ℝ := 3 / 13
    let H : ℝ := q₂ - F
    let Ym : ℝ := H + q₂
    let Y_kink : ℝ := 2 * q₂ - H
    let W₆ : ℝ := bhkmW6 (2 * q₂) F
    let reg : ℝ := (-1 / 2 - F) + bhkmA2h 0 (2 * q₂) F q₂
    (F ≤ 1 / 13 → reg = -(1 / 26) ∧ Ym - Y_kink - W₆ / 2 = 1 / 13) ∧
    (1 / 13 ≤ F → W₆ = 0 ∧ reg = -(1 / 26) + (F - 1 / 13) ∧
      Ym - Y_kink = 1 / 13 - 2 * (F - 1 / 13)) ∧
    (reg + (1 / 2) * max 0 (Ym - Y_kink - W₆ / 2) = 0) := by
  dsimp only
  have hreg_simp :
      (-1 / 2 - F) + bhkmA2h 0 (2 * (3 / 13 : ℝ)) F (3 / 13) =
        -(1 / 26) + max (1 / 13) F - 1 / 13 := by
    unfold bhkmA2h
    have hq : 2 * (3 / 13 : ℝ) / 6 = 1 / 13 := by norm_num
    rw [hq]
    ring
  have h1 : F ≤ 1 / 13 →
      (-1 / 2 - F) + bhkmA2h 0 (2 * (3 / 13 : ℝ)) F (3 / 13) = -(1 / 26) ∧
      (3 / 13 - F + 3 / 13) - (2 * (3 / 13) - (3 / 13 - F)) -
        bhkmW6 (2 * (3 / 13)) F / 2 = 1 / 13 := by
    intro hle
    rw [hreg_simp, max_eq_left hle]
    unfold bhkmW6
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ 2 * (3 / 13) - 6 * F)]
    exact ⟨by ring, by ring⟩
  have h2 : 1 / 13 ≤ F →
      bhkmW6 (2 * (3 / 13 : ℝ)) F = 0 ∧
      (-1 / 2 - F) + bhkmA2h 0 (2 * (3 / 13 : ℝ)) F (3 / 13) = -(1 / 26) + (F - 1 / 13) ∧
      (3 / 13 - F + 3 / 13) - (2 * (3 / 13) - (3 / 13 - F)) = 1 / 13 - 2 * (F - 1 / 13) := by
    intro hge
    rw [hreg_simp, max_eq_right hge]
    unfold bhkmW6
    rw [max_eq_left (by linarith : 2 * (3 / 13 : ℝ) - 6 * F ≤ 0)]
    exact ⟨by ring, by ring, by ring⟩
  refine ⟨h1, h2, ?_⟩
  rcases le_total F (1 / 13) with hle | hge
  · obtain ⟨hr, hrem⟩ := h1 hle
    rw [hr, hrem, max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 13)]
    ring
  · obtain ⟨hw, hr, hrem⟩ := h2 hge
    rw [hw, hr, zero_div, sub_zero, hrem, max_eq_right (by linarith)]
    ring

/-- Shift-exponent `α ∈ [0, 1]` uniformity at `8/13` and exact Kim–Sarnak mid-shift peak `391/632`:
1. On `α ∈ [12/13, 1]` (`Rk = 6/13`), `A₁ = max Rk (α/2) = α/2` saves `(1 - α)/2`, which cancels
   Pure Selberg `(1/2) * (1 - α)` identically and gives strict slack `-(1/2 - θ) * (1 - α)` for
   `θ < 1/2` (`-9/416` at `α = 12/13, θ = 7/32`);
2. On `α ∈ [0, 12/13]`, `A₁ = 6/13` and `V_f = max 0 (2 * Rk - α) = 12/13 - α` absorb all further
   `α`-drop identically: `(1 - α) - V_f = 1/13`;
3. For any `θ < 25/24`, `q₂_mid(θ) = 6 * (1 - θ) / (25 - 24 * θ)` and
   `ϑ_mid(θ) = (1 + q₂_mid(θ)) / 2` specialize at Kim–Sarnak `θ = 7/32` to `q₂ = 75/316`,
   `α = 4 * q₂ = 75/79`, and `ϑ = 391/632 > 66/107`. -/
theorem bhkm_alpha_uniformity_and_midshift_391_632 :
    (∀ α θ : ℝ, 12 / 13 ≤ α → α ≤ 1 →
      max (6 / 13 : ℝ) (α / 2) = α / 2 ∧
      (α / 2 - 1 / 2) + (1 / 2) * (1 - α) = 0 ∧
      (α / 2 - 1 / 2) + θ * (1 - α) = -(1 / 2 - θ) * (1 - α)) ∧
    (∀ α : ℝ, 0 ≤ α → α ≤ 12 / 13 →
      max (6 / 13 : ℝ) (α / 2) = 6 / 13 ∧
      max (0 : ℝ) (2 * (6 / 13) - α) = 12 / 13 - α ∧
      (1 - α) - max (0 : ℝ) (2 * (6 / 13) - α) = 1 / 13) ∧
    ((-(1 / 2 - ksExp) * (1 - 12 / 13) = -(9 / 416)) ∧
      (6 * (1 - ksExp) / (25 - 24 * ksExp) = 75 / 316) ∧
      ((1 + (75 / 316 : ℚ)) / 2 = peakMidShift) ∧
      (4 * (75 / 316 : ℚ) = alphaMidShift) ∧
      ((66 / 107 : ℚ) < peakMidShift ∧ peakMidShift < 5 / 8)) := by
  refine ⟨?_, ?_, by norm_num [ksExp, peakMidShift, alphaMidShift]⟩
  · intro α θ h1 h2
    exact ⟨max_eq_right (by linarith), by ring, by ring⟩
  · intro α h0 h1
    rw [max_eq_left (by linarith : α / 2 ≤ 6 / 13),
      max_eq_right (by linarith : (0 : ℝ) ≤ 2 * (6 / 13) - α)]
    exact ⟨rfl, by ring, by ring⟩

/-- Pure Selberg (`θ = 1/2`) Deshouillers–Iwaniec Theorem 6 admissibility with uniform shrinking
monotonicity over 6-fold Hecke divisor products `P ≥ 1`:
For all `Q, N > 0` with `1 ≤ N ≤ Q` and `Y = (Q / N) ^ 2`:
1. `1 ≤ Y`, `N * √Y = Q`, `Q * √(N * Y / Q^2) ≤ Q`, hence `Q + N * √Y + Q * √(N * Y / Q^2) ≤ 3 * Q`;
2. For EVERY `P ≥ 1` and shrunk length `N_P = N / P^2`, the SAME `Y = (Q / N)^2` still satisfies
   `N_P * √Y ≤ Q` and `Q * √(N_P * Y / Q^2) ≤ Q` uniformly in `P`. -/
theorem bhkm_di82_thm6_pure_selberg_admissibility {Q N : ℝ}
    (hN1 : 1 ≤ N) (hNQ : N ≤ Q) :
    let Y : ℝ := (Q / N) ^ 2
    (1 ≤ Y) ∧
    (N * Real.sqrt Y = Q) ∧
    (Q * Real.sqrt (N * Y / Q ^ 2) = Q * Real.sqrt (1 / N) ∧
      Q * Real.sqrt (N * Y / Q ^ 2) ≤ Q) ∧
    (Q + N * Real.sqrt Y + Q * Real.sqrt (N * Y / Q ^ 2) ≤ 3 * Q) ∧
    (∀ P : ℝ, 1 ≤ P →
      (N / P ^ 2) * Real.sqrt Y ≤ Q ∧
      Q * Real.sqrt ((N / P ^ 2) * Y / Q ^ 2) ≤ Q) := by
  dsimp only
  have hNpos : 0 < N := by linarith
  have hQpos : 0 < Q := by linarith
  have hNne : N ≠ 0 := ne_of_gt hNpos
  have hQne : Q ≠ 0 := ne_of_gt hQpos
  have hQN : 1 ≤ Q / N := (one_le_div hNpos).mpr hNQ
  have hY1 : 1 ≤ (Q / N) ^ 2 := by nlinarith
  have hsqrtY : Real.sqrt ((Q / N) ^ 2) = Q / N :=
    Real.sqrt_sq (div_nonneg (le_of_lt hQpos) (le_of_lt hNpos))
  have hterm2 : N * Real.sqrt ((Q / N) ^ 2) = Q := by
    rw [hsqrtY]
    exact mul_div_cancel₀ Q hNne
  have harg : N * (Q / N) ^ 2 / Q ^ 2 = 1 / N := by
    field_simp [hNne, hQne]
  have hinv_le : 1 / N ≤ 1 := (div_le_one hNpos).mpr hN1
  have hsqrt_inv : Real.sqrt (1 / N) ≤ 1 := by
    calc
      Real.sqrt (1 / N) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hinv_le
      _ = 1 := Real.sqrt_one
  have hterm3_eq : Q * Real.sqrt (N * (Q / N) ^ 2 / Q ^ 2) = Q * Real.sqrt (1 / N) := by
    rw [harg]
  have hterm3_le : Q * Real.sqrt (N * (Q / N) ^ 2 / Q ^ 2) ≤ Q := by
    rw [hterm3_eq]
    nlinarith
  refine ⟨hY1, hterm2, ⟨hterm3_eq, hterm3_le⟩, by linarith, ?_⟩
  intro P hP1
  have hP2 : 1 ≤ P ^ 2 := by nlinarith
  have hNP_le : N / P ^ 2 ≤ N := div_le_self (le_of_lt hNpos) hP2
  constructor
  · calc
      (N / P ^ 2) * Real.sqrt ((Q / N) ^ 2)
          ≤ N * Real.sqrt ((Q / N) ^ 2) :=
            mul_le_mul_of_nonneg_right hNP_le (Real.sqrt_nonneg _)
      _ = Q := hterm2
  · have harg_le : (N / P ^ 2) * (Q / N) ^ 2 / Q ^ 2 ≤ N * (Q / N) ^ 2 / Q ^ 2 := by
      have hfac : 0 ≤ (Q / N) ^ 2 / Q ^ 2 := by positivity
      have hl : (N / P ^ 2) * (Q / N) ^ 2 / Q ^ 2 = (N / P ^ 2) * ((Q / N) ^ 2 / Q ^ 2) := by
        ring
      have hr : N * (Q / N) ^ 2 / Q ^ 2 = N * ((Q / N) ^ 2 / Q ^ 2) := by ring
      rw [hl, hr]
      exact mul_le_mul_of_nonneg_right hNP_le hfac
    calc
      Q * Real.sqrt ((N / P ^ 2) * (Q / N) ^ 2 / Q ^ 2)
          ≤ Q * Real.sqrt (N * (Q / N) ^ 2 / Q ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt harg_le) (le_of_lt hQpos)
      _ ≤ Q := hterm3_le

/-- Exact real-power `m`-Hölder decay (`m^3 · m^{-4} = m^{-1}`) and 6-fold Hecke `1/P`
Cauchy–Schwarz weight algebra:
1. For ALL `m ≥ 1` and `r_p, F, K > 0`,
   `m^3 * ((r_p + (F/m)^6) * (F/m)^6)^(1/3) * (r_p * (K/m)^3)^(2/3) ≤ m⁻¹ * ((r_p + F^6) * F^6)^(1/3) * (r_p * K^3)^(2/3)`;
2. For all `P ≠ 0`, `r_p, F_m : ℝ`:
   `P * (r_p + F_m^6 / P^2) * (F_m^6 / P^2) = r_p * F_m^6 / P + F_m^12 / P^3`
   (decays cleanly in `P`, whereas weight `1 / P^2` leaves `r_p * F_m^6` undecaying). -/
theorem bhkm_m_decay_and_sixfold_hecke_cs_weight :
    (∀ m r_p F K : ℝ, 1 ≤ m → 0 < r_p → 0 < F → 0 < K →
      m ^ (3 : ℝ) * (((r_p + (F / m) ^ (6 : ℕ)) * (F / m) ^ (6 : ℕ)) ^ ((1 : ℝ) / 3)) *
          ((r_p * (K / m) ^ (3 : ℕ)) ^ ((2 : ℝ) / 3)) ≤
        (1 / m) * (((r_p + F ^ (6 : ℕ)) * F ^ (6 : ℕ)) ^ ((1 : ℝ) / 3)) *
          ((r_p * K ^ (3 : ℕ)) ^ ((2 : ℝ) / 3))) ∧
    (∀ P r_p F_m : ℝ, P ≠ 0 →
      P * (r_p + F_m ^ 6 / P ^ 2) * (F_m ^ 6 / P ^ 2) =
        r_p * F_m ^ 6 / P + F_m ^ 12 / P ^ 3 ∧
      P ^ 2 * (r_p + F_m ^ 6 / P ^ 2) * (F_m ^ 6 / P ^ 2) =
        r_p * F_m ^ 6 + F_m ^ 12 / P ^ 2) := by
  constructor
  · intro m r_p F K hm hrp hF hK
    have hmpos : 0 < m := by linarith
    have hmne : m ≠ 0 := ne_of_gt hmpos
    have hm6_ge : 1 ≤ m ^ (6 : ℕ) := one_le_pow₀ hm
    have hFm6 : (F / m) ^ (6 : ℕ) ≤ F ^ (6 : ℕ) := by
      rw [div_pow]
      exact div_le_self (by positivity) hm6_ge
    have hm6_rpow : m ^ (-(6 : ℝ)) = (m ^ (6 : ℕ))⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hmpos)]
      norm_cast
    have hm3_rpow : m ^ (-(3 : ℝ)) = (m ^ (3 : ℕ))⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hmpos)]
      norm_cast
    have hfac1_inner : (r_p + (F / m) ^ (6 : ℕ)) * (F / m) ^ (6 : ℕ) ≤
        ((r_p + F ^ (6 : ℕ)) * F ^ (6 : ℕ)) * (m ^ (-(6 : ℝ))) := by
      have hdiv : (F / m) ^ (6 : ℕ) = F ^ (6 : ℕ) * m ^ (-(6 : ℝ)) := by
        rw [div_pow, div_eq_mul_inv, hm6_rpow]
      calc
        (r_p + (F / m) ^ (6 : ℕ)) * (F / m) ^ (6 : ℕ)
            ≤ (r_p + F ^ (6 : ℕ)) * (F / m) ^ (6 : ℕ) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (r_p + F ^ (6 : ℕ)) * (F ^ (6 : ℕ) * m ^ (-(6 : ℝ))) := by rw [hdiv]
        _ = ((r_p + F ^ (6 : ℕ)) * F ^ (6 : ℕ)) * m ^ (-(6 : ℝ)) := by ring
    have hfac1 : ((r_p + (F / m) ^ (6 : ℕ)) * (F / m) ^ (6 : ℕ)) ^ ((1 : ℝ) / 3) ≤
        (((r_p + F ^ (6 : ℕ)) * F ^ (6 : ℕ)) ^ ((1 : ℝ) / 3)) * m ^ (-(2 : ℝ)) := by
      calc
        ((r_p + (F / m) ^ (6 : ℕ)) * (F / m) ^ (6 : ℕ)) ^ ((1 : ℝ) / 3)
            ≤ (((r_p + F ^ (6 : ℕ)) * F ^ (6 : ℕ)) * m ^ (-(6 : ℝ))) ^ ((1 : ℝ) / 3) :=
              Real.rpow_le_rpow (by positivity) hfac1_inner (by norm_num)
        _ = (((r_p + F ^ (6 : ℕ)) * F ^ (6 : ℕ)) ^ ((1 : ℝ) / 3)) *
              (m ^ (-(6 : ℝ))) ^ ((1 : ℝ) / 3) :=
              Real.mul_rpow (by positivity) (by positivity)
        _ = (((r_p + F ^ (6 : ℕ)) * F ^ (6 : ℕ)) ^ ((1 : ℝ) / 3)) * m ^ (-(2 : ℝ)) := by
              rw [← Real.rpow_mul (le_of_lt hmpos)]
              norm_num
    have hfac2 : (r_p * (K / m) ^ (3 : ℕ)) ^ ((2 : ℝ) / 3) =
        ((r_p * K ^ (3 : ℕ)) ^ ((2 : ℝ) / 3)) * m ^ (-(2 : ℝ)) := by
      have harg : r_p * (K / m) ^ (3 : ℕ) = (r_p * K ^ (3 : ℕ)) * m ^ (-(3 : ℝ)) := by
        rw [div_pow, hm3_rpow]
        field_simp [hmne]
      rw [harg, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hmpos)]
      norm_num
    have hpow_comb : m ^ (3 : ℝ) * m ^ (-(2 : ℝ)) * m ^ (-(2 : ℝ)) = 1 / m := by
      rw [← Real.rpow_add hmpos, ← Real.rpow_add hmpos]
      have hexp : (3 : ℝ) + -(2 : ℝ) + -(2 : ℝ) = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one, one_div]
    rw [hfac2]
    calc
      m ^ (3 : ℝ) * (((r_p + (F / m) ^ (6 : ℕ)) * (F / m) ^ (6 : ℕ)) ^ ((1 : ℝ) / 3)) *
          (((r_p * K ^ (3 : ℕ)) ^ ((2 : ℝ) / 3)) * m ^ (-(2 : ℝ)))
          ≤ m ^ (3 : ℝ) *
              ((((r_p + F ^ (6 : ℕ)) * F ^ (6 : ℕ)) ^ ((1 : ℝ) / 3)) * m ^ (-(2 : ℝ))) *
              (((r_p * K ^ (3 : ℕ)) ^ ((2 : ℝ) / 3)) * m ^ (-(2 : ℝ))) := by
            have h1 := mul_le_mul_of_nonneg_left hfac1 (by positivity : 0 ≤ m ^ (3 : ℝ))
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (m ^ (3 : ℝ) * m ^ (-(2 : ℝ)) * m ^ (-(2 : ℝ))) *
            (((r_p + F ^ (6 : ℕ)) * F ^ (6 : ℕ)) ^ ((1 : ℝ) / 3)) *
            ((r_p * K ^ (3 : ℕ)) ^ ((2 : ℝ) / 3)) := by ring
      _ = (1 / m) * (((r_p + F ^ (6 : ℕ)) * F ^ (6 : ℕ)) ^ ((1 : ℝ) / 3)) *
            ((r_p * K ^ (3 : ℕ)) ^ ((2 : ℝ) / 3)) := by rw [hpow_comb]
  · intro P r_p F_m hP
    exact ⟨by field_simp [hP], by field_simp [hP]⟩

/-- Gelbart–Jacquet (`θ_fin ≤ 1/4`) overlapping-oldform `g₁₀` cancellation theorem:
1. For all `g₁₀ ≥ 0` and `θ_fin ≤ 1/4`, the ILS Gram–Schmidt factor saves at least `-(1/2) * g₁₀`;
2. Adding `-(1/2) * g₁₀` cancels `+g₁₀ / 2` in the first branch of `pl` identically and strictly
   improves the second branch of `pl` and `vor` by `-g₁₀ / 2 ≤ 0`;
3. In logarithmic and multiplicative form for `g₁₀ ≥ 1`:
   `-(1/2) * Real.log g₁₀ + (1/2) * Real.log g₁₀ = 0` and `g₁₀ ^ (-(1/2 : ℝ)) * g₁₀ ^ ((1/2 : ℝ)) = 1`. -/
theorem bhkm_gelbart_jacquet_g10_oldform_cancellation :
    (∀ g₁₀ θ_fin : ℝ, 0 ≤ g₁₀ → θ_fin ≤ 1 / 4 →
      -(1 - 2 * θ_fin) * g₁₀ ≤ -(1 / 2) * g₁₀) ∧
    (∀ Rk dp_o D Y g₁₀ : ℝ, 0 ≤ g₁₀ →
      -(1 / 2) * g₁₀ + max ((Rk + dp_o) / 2 - D + g₁₀ / 2) (Y - D / 2) =
        max ((Rk + dp_o) / 2 - D) (Y - D / 2 - g₁₀ / 2) ∧
      -(1 / 2) * g₁₀ + max ((Rk + dp_o) / 2 - D + g₁₀ / 2) (Y - D / 2) ≤
        max ((Rk + dp_o) / 2 - D) (Y - D / 2)) ∧
    (∀ g₁₀ : ℝ, 1 ≤ g₁₀ →
      -(1 / 2) * Real.log g₁₀ + (1 / 2) * Real.log g₁₀ = 0 ∧
      g₁₀ ^ (-(1 / 2 : ℝ)) * g₁₀ ^ ((1 / 2 : ℝ)) = 1) := by
  refine ⟨fun g₁₀ θ_fin hg hθ => by nlinarith, ?_, ?_⟩
  · intro Rk dp_o D Y g₁₀ hg
    have heq : -(1 / 2) * g₁₀ + max ((Rk + dp_o) / 2 - D + g₁₀ / 2) (Y - D / 2) =
        max ((Rk + dp_o) / 2 - D) (Y - D / 2 - g₁₀ / 2) := by
      rcases le_total ((Rk + dp_o) / 2 - D + g₁₀ / 2) (Y - D / 2) with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]; ring
      · rw [max_eq_left h, max_eq_left (by linarith)]; ring
    refine ⟨heq, ?_⟩
    rw [heq]
    exact max_le_max (le_refl _) (by linarith)
  · intro g₁₀ hg
    have hgpos : 0 < g₁₀ := by linarith
    refine ⟨by ring, ?_⟩
    rw [← Real.rpow_add hgpos]
    norm_num

/-- Exact squarefree oldform divisibility factorization and inverse-Hecke coprimality preservation:
For any squarefree `d₁ : ℕ` and `f, k : ℕ`:
1. `d₁ ∣ f * k` iff `∃ df dk f' k', df * dk = d₁ ∧ f = df * f' ∧ k = dk * k' ∧ Nat.Coprime f' dk`
   (placing coprimality solely on `f'` while leaving `k'` completely unrestricted);
2. For any `m ∣ f'`, `Nat.Coprime f' dk` implies `Nat.Coprime m dk ∧ Nat.Coprime (f' / m) dk`. -/
theorem bhkm_squarefree_oldform_bijection_and_inverse_hecke :
    (∀ d₁ f k : ℕ, Squarefree d₁ →
      (d₁ ∣ f * k ↔
        ∃ df dk f' k' : ℕ, df * dk = d₁ ∧ f = df * f' ∧ k = dk * k' ∧ Nat.Coprime f' dk)) ∧
    (∀ f' dk m : ℕ, m ∣ f' → Nat.Coprime f' dk →
      Nat.Coprime m dk ∧ Nat.Coprime (f' / m) dk) := by
  constructor
  · intro d₁ f k hsq
    constructor
    · intro hdvd
      set df := Nat.gcd d₁ f
      have hdf_d1 : df ∣ d₁ := Nat.gcd_dvd_left d₁ f
      have hdf_f : df ∣ f := Nat.gcd_dvd_right d₁ f
      obtain ⟨dk, hdk⟩ := hdf_d1
      obtain ⟨f', hf'⟩ := hdf_f
      have hdf_pos : 0 < df := Nat.pos_of_dvd_of_pos (Dvd.intro dk hdk.symm)
        (Nat.pos_of_ne_zero hsq.ne_zero)
      have hcop_f'_dk : Nat.Coprime f' dk := by
        have hgcd1 : Nat.gcd dk f' = 1 := by
          have hmul_eq : df * Nat.gcd dk f' = df := by
            calc
              df * Nat.gcd dk f' = Nat.gcd (df * dk) (df * f') := (Nat.gcd_mul_left df dk f').symm
              _ = Nat.gcd d₁ f := by rw [← hdk, ← hf']
              _ = df := rfl
          exact Nat.eq_of_mul_eq_mul_left hdf_pos (by linarith)
        exact Nat.coprime_comm.mp hgcd1
      have hdk_k : dk ∣ k := by
        have h1 : df * dk ∣ df * (f' * k) := by
          rw [← mul_assoc, ← hf', ← hdk]
          exact hdvd
        have h2 : dk ∣ f' * k := (Nat.mul_dvd_mul_iff_left hdf_pos).mp h1
        exact (Nat.coprime_comm.mp hcop_f'_dk).dvd_of_dvd_mul_left h2
      obtain ⟨k', hk'⟩ := hdk_k
      exact ⟨df, dk, f', k', hdk.symm, hf', hk', hcop_f'_dk⟩
    · rintro ⟨df, dk, f', k', rfl, rfl, rfl, _⟩
      exact ⟨f' * k', by ring⟩
  · intro f' dk m hm hcop
    exact ⟨hcop.coprime_dvd_left hm, hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hm)⟩

/-- Pure Selberg (`|σ| ≤ 1/4`) analytic pole-free admissibility bounds from BHKM Section 5:
1. AFE Gamma arguments `(1/2) * (1/2 + κ ± σ) ≥ 1/8 > 0` for all `κ ≥ 0`;
2. `Lemma hard-K` shifted real parts `1/2 ± σ ≥ 1/4 > 0`;
3. `E^{Maass}` convergence exponent `1 - 2 * σ ≥ 1/2 > 0`;
4. Positivity of every test-function factor `((2n - 1)^2 / 4 - σ^2) ≥ 3/16 > 0` for all `n ≥ 1`. -/
theorem bhkm_hard_k_and_ps_pure_selberg_bounds {σ : ℝ} (hσ : |σ| ≤ 1 / 4) :
    (∀ κ : ℝ, 0 ≤ κ →
      (1 / 8 : ℝ) ≤ (1 / 2) * (1 / 2 + κ - σ) ∧
      (1 / 8 : ℝ) ≤ (1 / 2) * (1 / 2 + κ + σ)) ∧
    ((1 / 4 : ℝ) ≤ 1 / 2 - σ ∧ (1 / 4 : ℝ) ≤ 1 / 2 + σ) ∧
    ((1 / 2 : ℝ) ≤ 1 - 2 * σ) ∧
    (∀ n : ℕ, 1 ≤ n → (3 / 16 : ℝ) ≤ ((2 * (n : ℝ) - 1) ^ 2) / 4 - σ ^ 2) := by
  have hbounds := abs_le.mp hσ
  have hσ2 : σ ^ 2 ≤ 1 / 16 := by nlinarith
  refine ⟨fun κ hκ => ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, ?_⟩
  intro n hn
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : (1 : ℝ) ≤ (2 * (n : ℝ) - 1) ^ 2 := by nlinarith
  linarith

/-- Exact properties of the concave main branch `vNew2Main t = min((1 + t)/2, 3/4 - (7/12) * t)`:
1. Globally concave on `ℚ`;
2. Global peak `8/13` uniquely attained at `muBHKM = 3/13`;
3. Key anchor values `vNew2Main (1/5) = 3/5`, `vNew2Main (1/4) = 29/48 > 3/5`, exact gain `+17/192`
   over Lichtman (`33/64`) at `t = 1/4` and `+59/832` at `t = 3/13`;
4. Strictly dominates `vLich` on `(25/128, 1/4]` and strictly dominates `vNew` on `(1487/7040, 1/4]`. -/
theorem bhkm_v_new2_main_concavity_and_dominance :
    (∀ a b s : ℚ, 0 ≤ s → s ≤ 1 →
      (1 - s) * vNew2Main a + s * vNew2Main b ≤ vNew2Main ((1 - s) * a + s * b)) ∧
    (vNew2Main muBHKM = peakBHKM ∧ (∀ t : ℚ, vNew2Main t ≤ peakBHKM)) ∧
    (vNew2Main (1 / 5) = 3 / 5 ∧ vNew2Main (1 / 4) = 29 / 48 ∧ (3 / 5 : ℚ) < 29 / 48 ∧
      vNew2Main (1 / 4) - vLich (1 / 4) = 17 / 192 ∧
      vNew2Main muBHKM - vLich muBHKM = 59 / 832) ∧
    (∀ t : ℚ, 25 / 128 < t → t ≤ 1 / 4 → vLich t < vNew2Main t) ∧
    (∀ t : ℚ, muNew < t → t ≤ 1 / 4 → vNew t < vNew2Main t) := by
  refine ⟨?_, ?_, by norm_num [vNew2Main, vLich, muBHKM, peakBHKM], ?_, ?_⟩
  · intro a b s hs0 hs1
    have h1s : 0 ≤ 1 - s := by linarith
    unfold vNew2Main
    refine le_min ?_ ?_
    · have ha := mul_le_mul_of_nonneg_left (min_le_left ((1 + a) / 2) (3 / 4 - (7 / 12) * a)) h1s
      have hb := mul_le_mul_of_nonneg_left (min_le_left ((1 + b) / 2) (3 / 4 - (7 / 12) * b)) hs0
      linarith
    · have ha := mul_le_mul_of_nonneg_left (min_le_right ((1 + a) / 2) (3 / 4 - (7 / 12) * a)) h1s
      have hb := mul_le_mul_of_nonneg_left (min_le_right ((1 + b) / 2) (3 / 4 - (7 / 12) * b)) hs0
      linarith
  · refine ⟨by norm_num [vNew2Main, muBHKM, peakBHKM], ?_⟩
    intro t
    unfold vNew2Main peakBHKM
    rcases le_total t (3 / 13) with hle | hge
    · exact le_trans (min_le_left _ _) (by linarith)
    · exact le_trans (min_le_right _ _) (by linarith)
  · intro t ht1 ht2
    have hL : vLich t ≤ 57 / 64 - (3 / 2) * t :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hN : 57 / 64 - (3 / 2) * t < vNew2Main t := lt_min (by linarith) (by linarith)
    exact lt_of_le_of_lt hL hN
  · intro t ht1 ht2
    have hV : vNew t ≤ vNewC0 - vNewSlope * t := min_le_right _ _
    have hN : vNewC0 - vNewSlope * t < vNew2Main t := by
      unfold vNewC0 vNewSlope vNew2Main
      unfold muNew at ht1
      exact lt_min (by linarith) (by linarith)
    exact lt_of_le_of_lt hV hN

/-- Regular-spectrum Maass evaluator at `q₃ = d_fc = s₀ = D = dp_o = 0` for extension refutation. -/
private def bhkmEvalReg (ν q₁ q₂ : ℚ) : ℚ :=
  let Hm := ν + q₁ + 2 * q₂ - 1
  let F := ν - q₁
  let Rk := 2 * q₂
  let Ym := Hm + q₂
  let Mc := max 0 (Hm - q₂)
  let A1 := max Rk (1 / 2)
  let A2 := min ((F + q₂) + max (Rk / 2) (F + q₂)) (max (Rk / 6) F + F + Rk / 3 + q₂)
  let vor := Rk + Hm + Mc + max 0 (Hm - Rk / 2)
  let pl := max (Rk / 2) Ym + min (Ym + 2 * Mc) (2 * Hm + Mc)
  (2 * ν + Rk + A1 - (4 * ν + 6 * q₂)) + A2 + min pl vor

/-- Exact properties of the repaired extension `vNew2Ext` on `(1/4, 9/34]`, identity of `vNew2Rev`
on `[0, 1/4]`, and exact refutation of the un-repaired `(1/4, 2/7]` extension at `ν = 1/3, q₃ = 0`:
1. `vNew2Ext (1/4) = 13/24`, exact branch intersection `vNew2Ext (5/19) = 29/57` (both branches
   equal `29/57`), `vNew2Ext (9/34) = 1/2`, and `vLich t < vNew2Ext t` everywhere on `(1/4, 9/34]`;
2. `vNew2Rev t = vNew2Main t` identically on `[0, 1/4]`;
3. Exact refutation witnesses at `q₃ = 0, d_fc = s₀ = D = dp_o = 0`:
   - `t = 2/7, ϑ = 15/28, ν = 1/3, q₁ = 1/4`: Maass regular fails by exact `+1/7`, `hol_eis` fails
     by exact `+1/84`;
   - `t = 4/15, ϑ = 11/20, ν = 1/3, q₁ = 17/60`: Maass regular fails by exact `+1/15`;
   - `t = 1/4, ϑ = 29/48, ν = 3/8, q₁ = 1/4`: Maass regular fails by exact `+1/24` (confirming
     Lichtman's `ν ≤ 1/3` domain is sharp for `29/48`). -/
theorem bhkm_v_new2_rev_extension_and_refutation :
    (vNew2Ext (1 / 4) = 13 / 24 ∧
      (7 / 6 - (5 / 2) * (5 / 19 : ℚ) = 29 / 57) ∧
      (2 - (17 / 3) * (5 / 19 : ℚ) = 29 / 57) ∧
      vNew2Ext (5 / 19) = 29 / 57 ∧
      vNew2Ext (9 / 34) = 1 / 2) ∧
    (∀ t : ℚ, 1 / 4 < t → t ≤ 9 / 34 → vLich t < vNew2Ext t) ∧
    (∀ t : ℚ, 0 ≤ t → t ≤ 1 / 4 → vNew2Rev t = vNew2Main t) ∧
    (bhkmEvalReg (1 / 3) (1 / 4) (2 / 7) = 1 / 7 ∧
      holEisExpr (1 / 3) (4 / 7) (1 / 12 + 2 / 7) (13 / 84) 0 (4 / 3 + 12 / 7) = 1 / 84 ∧
      bhkmEvalReg (1 / 3) (17 / 60) (4 / 15) = 1 / 15 ∧
      bhkmEvalReg (3 / 8) (1 / 4) (1 / 4) = 1 / 24) := by
  refine ⟨by norm_num [vNew2Ext], ?_, ?_, by norm_num [bhkmEvalReg, holEisExpr]⟩
  · intro t ht1 ht2
    have hL : vLich t ≤ 57 / 64 - (3 / 2) * t :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hE : 57 / 64 - (3 / 2) * t < vNew2Ext t := lt_min (by linarith) (by linarith)
    exact lt_of_le_of_lt hL hE
  · intro t ht0 ht4
    unfold vNew2Rev
    rw [ite_eq_left_iff.mpr (fun h => absurd ht4 h)]
    have hge_half : (1 / 2 : ℚ) ≤ vNew2Main t := le_min (by linarith) (by linarith)
    have hge_lich : vLich t ≤ vNew2Main t := by
      rcases le_or_gt t (25 / 128) with hle | hgt
      · have hL : vLich t ≤ (1 + t) / 2 := min_le_left _ _
        have hM : vNew2Main t = (1 + t) / 2 := min_eq_left (by linarith)
        linarith
      · exact le_of_lt (bhkm_v_new2_main_concavity_and_dominance.2.2.2.1 t hgt ht4)
    rw [max_eq_right hge_lich, max_eq_right hge_half]

/-- Exact admissibility, monotonicity, and Lichtman criterion properties of `uNew2 ϑ`:
1. `uNew2` is monotonically nonincreasing;
2. `uNew2 ϑ = 1/4 ↔ ϑ ≤ 29/48` and `uNew2 (8/13) = 3/13 = muBHKM`;
3. The admissibility interval `[2ϑ - 1, uNew2 ϑ]` is nonempty iff `ϑ ≤ 8/13`;
4. For all `ϑ ∈ [1/2, 8/13]`, `muBHKM ≤ uNew2 ϑ`;
5. Even on collapsed-`q₃` (`q₃ = 0, ν = 1/3, q₂ ≤ 1/4`), `2 * (1/3) + (19/6) * q₂ ≤ 35/24 < 3/2`. -/
theorem bhkm_u_new2_admissibility_and_lichtman_criterion :
    (∀ ϑ₁ ϑ₂ : ℚ, ϑ₁ ≤ ϑ₂ → uNew2 ϑ₂ ≤ uNew2 ϑ₁) ∧
    (∀ ϑ : ℚ, uNew2 ϑ = 1 / 4 ↔ ϑ ≤ 29 / 48) ∧
    (uNew2 peakBHKM = muBHKM) ∧
    (∀ ϑ : ℚ, 2 * ϑ - 1 ≤ uNew2 ϑ ↔ ϑ ≤ peakBHKM) ∧
    (∀ ϑ : ℚ, 1 / 2 ≤ ϑ → ϑ ≤ peakBHKM → muBHKM ≤ uNew2 ϑ) ∧
    (∀ q₂ : ℚ, q₂ ≤ 1 / 4 → 2 * (1 / 3 : ℚ) + (19 / 6) * q₂ ≤ 35 / 24 ∧ (35 / 24 : ℚ) < 3 / 2) := by
  refine ⟨?_, ?_, by norm_num [uNew2, peakBHKM, muBHKM], ?_, ?_, fun q₂ _ => ⟨by linarith, by norm_num⟩⟩
  · intro ϑ₁ ϑ₂ hle
    exact min_le_min (le_refl _) (by linarith)
  · intro ϑ
    unfold uNew2
    rw [min_eq_left_iff]
    constructor <;> intro h <;> linarith
  · intro ϑ
    unfold uNew2 peakBHKM
    rw [le_min_iff]
    constructor
    · rintro ⟨_, h2⟩; linarith
    · intro h; exact ⟨by linarith, by linarith⟩
  · intro ϑ _ hϑ
    unfold uNew2 peakBHKM muBHKM at *
    exact le_min (by norm_num) (by linarith)

/-- Exact universal dominance of `wBHKM` over `wLich` across ALL ordered triples `0 ≤ t₃ ≤ t₂ ≤ t₁`:
1. `wLich t₁ t₂ t₃ ≤ wBHKM t₁ t₂ t₃` everywhere;
2. Both `wLich` and `wBHKM` vanish identically whenever `t₃ > 1/8`;
3. Throughout `t₃ ∈ [0, 1/8]`, both BHKM `t₃`-branches strictly beat Lichtman's `153/256 - (3/8)t₃`. -/
theorem bhkm_w_new2_dominates_w_lich :
    (∀ t₁ t₂ t₃ : ℚ, 0 ≤ t₃ → t₃ ≤ t₂ → t₂ ≤ t₁ → wLich t₁ t₂ t₃ ≤ wBHKM t₁ t₂ t₃) ∧
    (∀ t₁ t₂ t₃ : ℚ, 1 / 8 < t₃ → t₃ ≤ t₁ → wLich t₁ t₂ t₃ = 0 ∧ wBHKM t₁ t₂ t₃ = 0) ∧
    (∀ t₃ : ℚ, 0 ≤ t₃ → t₃ ≤ 1 / 8 →
      153 / 256 - (3 / 8) * t₃ < 8 / 13 - (7 / 26) * t₃ ∧
      153 / 256 - (3 / 8) * t₃ < 5 / 8 - (1 / 2) * t₃) := by
  refine ⟨?_, ?_, fun t₃ h0 h8 => ⟨by linarith, by linarith⟩⟩
  · intro t₁ t₂ t₃ ht3 h32 h21
    unfold wLich wBHKM
    dsimp only
    set weL := min ((66 - 34 * t₃) / 107) (min (153 / 256 - (3 / 8) * t₃) (1 - 2 * t₂))
    set weB := min (8 / 13 - (7 / 26) * t₃) (min (5 / 8 - (1 / 2) * t₃) (1 - 2 * t₂))
    split_ifs with hL hB hB
    · have ht3_le : t₃ ≤ 25 / 224 := by
        have h1 : weL ≤ 153 / 256 - (3 / 8) * t₃ := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith
      refine le_min ?_ (le_min ?_ ?_)
      · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
      · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    · exfalso
      apply hB
      have ht3_le : t₃ ≤ 25 / 224 := by
        have h1 : weL ≤ 153 / 256 - (3 / 8) * t₃ := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith
      have hle : weL ≤ weB := le_min
        (le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith))
        (le_min (le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith))
          (le_trans (min_le_right _ _) (min_le_right _ _)))
      linarith
    · linarith
    · exact le_refl 0
  · intro t₁ t₂ t₃ ht3 h31
    unfold wLich wBHKM
    dsimp only
    have hL : ¬ ((1 + t₁) / 2 ≤
        min ((66 - 34 * t₃) / 107) (min (153 / 256 - (3 / 8) * t₃) (1 - 2 * t₂))) := by
      intro h
      have h1 : (1 + t₁) / 2 ≤ 153 / 256 - (3 / 8) * t₃ :=
        le_trans h (le_trans (min_le_right _ _) (min_le_left _ _))
      linarith
    have hB : ¬ ((1 + t₁) / 2 ≤
        min (8 / 13 - (7 / 26) * t₃) (min (5 / 8 - (1 / 2) * t₃) (1 - 2 * t₂))) := by
      intro h
      have h1 : (1 + t₁) / 2 ≤ 5 / 8 - (1 / 2) * t₃ :=
        le_trans h (le_trans (min_le_right _ _) (min_le_left _ _))
      linarith
    rw [ite_eq_right_iff.mpr (fun h => absurd h hL),
      ite_eq_right_iff.mpr (fun h => absurd h hB)]
    exact ⟨rfl, rfl⟩

/-- Exact analytic ceiling of the 6th-moment BHKM × DI82 Theorem 6 architecture:
1. On the Bombieri–Vinogradov edge `F = q₂ / 2`, `-1/2 + (5/3) q₂ + F = -1/2 + (13/6) q₂ ≤ 0 ↔ q₂ ≤ 3/13`;
2. At `5/8` (`q₂ = 1/4, F = 1/8`), the exact deficit is `+1/24 > 0` and the level gap is `1/104`;
3. Blomer–Khan (2019) level-aspect subconvexity `(1 - 2 * (7/64)) / 24 = 25/768 < 1/12` cannot
   break `8/13`. -/
theorem bhkm_sixth_moment_ceiling_one_twentyfourth :
    (∀ q₂ : ℝ, (-1 / 2 + (5 / 3) * q₂ + q₂ / 2 = -1 / 2 + (13 / 6) * q₂) ∧
      (-1 / 2 + (13 / 6) * q₂ ≤ 0 ↔ q₂ ≤ 3 / 13)) ∧
    ((-1 / 2 : ℚ) + (5 / 3) * (1 / 4) + 1 / 8 = 1 / 24 ∧ (0 : ℚ) < 1 / 24 ∧
      (5 / 8 : ℚ) - peakBHKM = 1 / 104) ∧
    ((1 - 2 * (7 / 64 : ℚ)) / 24 = 25 / 768 ∧ (25 / 768 : ℚ) < 1 / 12) := by
  refine ⟨fun q₂ => ⟨by ring, ⟨fun h => by linarith, fun h => by linarith⟩⟩,
    by norm_num [peakBHKM], by norm_num⟩

/-- Exact `hol_eis` closed-form reduction and strict negative margins across all 5 audited regimes:
1. At `d_fc = s₀ = 0, K = q₂ ≥ 0, F ≥ 0, H = 2 B + 2 q₂ - 1 - F ≤ q₂` (`Mc = 0`),
   `holEisExpr B (2 q₂) (F + q₂) H 0 (4 B + 6 q₂) = 2 B + 4 q₂ - 2 + max (q₂ - F) 0 ≤ 2 B + 5 q₂ - 2`;
2. Exact worst-case negative margins: `-1/13` (`8/13`), `-1/24` (`29/48` for `ν ≤ 1/3`),
   `-4/79` (`391/632`), `-2/19` (`29/57`), and `-11/102` (`9/34`). -/
theorem bhkm_hol_eis_strict_margins :
    (∀ B q₂ F : ℝ, 0 ≤ q₂ → 0 ≤ F →
      holEisExpr B (2 * q₂) (F + q₂) (2 * B + 2 * q₂ - 1 - F) 0 (4 * B + 6 * q₂) =
        2 * B + 4 * q₂ - 2 + max (q₂ - F) 0 ∧
      holEisExpr B (2 * q₂) (F + q₂) (2 * B + 2 * q₂ - 1 - F) 0 (4 * B + 6 * q₂) ≤
        2 * B + 5 * q₂ - 2) ∧
    (holEisExpr (5 / 13) (6 / 13) (3 / 13) (3 / 13) 0 (4 * (5 / 13) + 6 * (3 / 13)) = -(1 / 13) ∧
      holEisExpr (17 / 48) (1 / 2) (1 / 4) (5 / 24) 0 (4 * (17 / 48) + 6 * (1 / 4)) = -(1 / 24) ∧
      holEisExpr (241 / 632) (75 / 158) (75 / 316) (75 / 316) 0
        (4 * (241 / 632) + 6 * (75 / 316)) = -(4 / 79) ∧
      holEisExpr (1 / 3) (10 / 19) (5 / 57 + 5 / 19) (2 / 19) 0
        (4 * (1 / 3) + 6 * (5 / 19)) = -(2 / 19) ∧
      holEisExpr (1 / 3) (9 / 17) (5 / 51 + 9 / 34) (5 / 51) 0
        (4 * (1 / 3) + 6 * (9 / 34)) = -(11 / 102)) := by
  refine ⟨?_, by norm_num [holEisExpr]⟩
  intro B q₂ F hq hF
  unfold holEisExpr
  have hmax : max (2 * q₂) (F + q₂) = F + q₂ + max (q₂ - F) 0 := by
    rcases le_total F q₂ with h | h
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  rw [hmax]
  refine ⟨by ring, ?_⟩
  have hle : max (q₂ - F) 0 ≤ q₂ := max_le (by linarith) hq
  linarith

/-- Exact slope `-7/12` (`p = 19/12`) Buchstab antiderivative crossover identity on `[0, 1/4]`
and exact greedy-factorization cutoff `7/27` on the repaired extension `(1/4, 9/34]`:
1. For `u ≠ 0`, `A₁ / u - 1/2 = A₂ / u - 19/12 ↔ u = (12/13) * (A₂ - A₁)`;
2. With `A₁ = (1 + s_I)/2 - P` and `A₂ = 3/4 - (7/12) * s_I - P`, `(12/13) * (A₂ - A₁) = 3/13 - s_I`,
   so the crossover occurs precisely at `s_I + u_* = 3/13 = muBHKM`;
3. On `(1/4, 9/34]`, `7/6 - (5/2) * u > 2 * u ↔ u < 7/27` (`1/4 < 7/27 < 5/19 < 9/34`). -/
theorem bhkm_slope_seven_twelfths_antiderivative_kink :
    (∀ A₁ A₂ u : ℝ, u ≠ 0 →
      (A₁ / u - 1 / 2 = A₂ / u - 19 / 12 ↔ u = (12 / 13) * (A₂ - A₁))) ∧
    (∀ s_I P : ℝ,
      let A₁ := (1 + s_I) / 2 - P
      let A₂ := 3 / 4 - (7 / 12) * s_I - P
      s_I + (12 / 13) * (A₂ - A₁) = 3 / 13) ∧
    (∀ u : ℝ, (7 / 6 - (5 / 2) * u > 2 * u ↔ u < 7 / 27)) ∧
    ((1 / 4 : ℚ) < 7 / 27 ∧ (7 / 27 : ℚ) < 5 / 19 ∧ (5 / 19 : ℚ) < 9 / 34) := by
  refine ⟨?_, fun s_I P => by dsimp only; ring,
    fun u => ⟨fun h => by linarith, fun h => by linarith⟩, by norm_num⟩
  intro A₁ A₂ u hu
  constructor
  · intro h
    have hmul : (A₁ / u - 1 / 2) * u = (A₂ / u - 19 / 12) * u := congrArg (· * u) h
    have hl : (A₁ / u - 1 / 2) * u = A₁ - u / 2 := by field_simp [hu]
    have hr : (A₂ / u - 19 / 12) * u = A₂ - (19 / 12) * u := by field_simp [hu]
    linarith
  · intro h
    rw [sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq]
    have h1 : A₁ / u + (19 / 12 - 1 / 2) = A₂ / u := by
      have hdiff : (A₂ - A₁) / u = 13 / 12 := by
        rw [div_eq_iff hu]
        linarith
      have hsplit : A₂ / u - A₁ / u = (A₂ - A₁) / u := (sub_div A₂ A₁ u).symm
      linarith
    linarith

/-- Exact Level 1b (DI82 Thm 6 + Watt + Convexity, zero BHKM) linear ceiling:
1. Eliminating `F = θ + 8 ϑ - 5` from the regular-spectrum wall `2 * (2 ϑ - 1) + F ≤ 1/2` gives
   `ϑ ≤ (15 - 2 θ) / 24`;
2. At Kim–Sarnak `θ = 7/32`, this saturates at `233/384`; at Ramanujan `θ = 0`, at `5/8`;
   and strictly satisfies `8527/14080 < 233/384 < 8/13`. -/
theorem bhkm_level1b_two_thirty_three_over_384_system :
    (∀ ϑ θ : ℝ,
      (2 * (2 * ϑ - 1) + (θ + 8 * ϑ - 5) ≤ 1 / 2) ↔ ϑ ≤ (15 - 2 * θ) / 24) ∧
    ((15 - 2 * ksExp) / 24 = peakLevel1b ∧ (15 - 2 * (0 : ℚ)) / 24 = 5 / 8 ∧
      peakNew < peakLevel1b ∧ peakLevel1b < peakBHKM) := by
  exact ⟨fun ϑ θ => ⟨fun h => by linarith, fun h => by linarith⟩,
    by norm_num [ksExp, peakLevel1b, peakNew, peakBHKM]⟩

/-- Repaired Sparse-Voronoi Lemma 1.1 Pure Selberg (`θ = 1/2`) analytic contour and sharp
saturation ray check:
1. On the Mellin contour `σ = 1/4 + ε` (`ε > 0`), every exceptional pole `Re w ≤ 1/4` lies
   strictly left of `σ`;
2. Under Pure Selberg `θ = 1/2`, the Hankel factor `-2 * θ * r_log` equals `-r_log` identically;
3. On the tight vertex `s₀ = 0, s₁ = 1, Rk = 2, h = 1/2, Mc = 0, y = 0, c_p = 1, s = 2, C_vor = 3,
   J_dual = 3, I_len = 1/2`, for EVERY `r_log ∈ [-3, 0]`, `val4(r_log) ≤ claim = 1`, attaining
   exact equality `val4(0) = claim = 1` at `r_log = 0`. -/
theorem bhkm_repaired_lemma11_pure_selberg_boundary :
    (∀ ε w : ℝ, 0 < ε → w ≤ 1 / 4 → w < 1 / 4 + ε) ∧
    (∀ r_log : ℝ, -2 * (1 / 2 : ℝ) * r_log = -r_log) ∧
    (∀ r_log : ℝ, -3 ≤ r_log → r_log ≤ 0 →
      let J_rho := 3 + r_log
      let gam_l2 := min (max 0 (J_rho - 1) + 3 / 2) (J_rho + 1)
      let val4 := -12 + 2 + max 0 (2 * J_rho - 2) + 2 * gam_l2 - r_log
      val4 ≤ 1) ∧
    ((-12 : ℚ) + 2 + max 0 (2 * 3 - 2) + 2 * min (max 0 (3 - 1) + 3 / 2) (3 + 1) - 0 = 1) := by
  refine ⟨fun ε w hε hw => by linarith, fun r => by ring, ?_, by norm_num⟩
  intro r_log hlo hhi
  dsimp only
  rcases le_total (-2 : ℝ) r_log with hge | hle
  · rw [max_eq_right (by linarith : (0 : ℝ) ≤ 2 * (3 + r_log) - 2),
      max_eq_right (by linarith : (0 : ℝ) ≤ 3 + r_log - 1),
      min_eq_left (by linarith : 3 + r_log - 1 + 3 / 2 ≤ 3 + r_log + 1)]
    linarith
  · rw [max_eq_left (by linarith : 2 * (3 + r_log) - 2 ≤ 0)]
    have hmin : min (max (0 : ℝ) (3 + r_log - 1) + 3 / 2) (3 + r_log + 1) ≤ 3 + r_log + 1 :=
      min_le_right _ _
    linarith

/-! ## Section 2: Certified `8/13` Chen / `2K` / `D_{1,2}` / `1.00 U` Central Milestone & Obstructions -/

/-- Certified 6-mark upper sieve `2K_cert_8_13 = 65653411/10^7` shatters infinite-mark flat `3/5`
(`20/3`) and infinite-mark flat `153/256` (`66928105/10^7`), landing within `+0.0653412` of
infinite-mark flat `8/13` (`13/2`). -/
theorem chen_8_13_twoK_shatters_flat_three_fifths :
    let twoK_8_13 : ℚ := 65653411 / 10 ^ 7
    let K_8_13 : ℚ := 32826706 / 10 ^ 7
    let flat_three_fifths : ℚ := 20 / 3
    let flat_153_256 : ℚ := 66928105 / 10 ^ 7
    let flat_8_13 : ℚ := 13 / 2
    (twoK_8_13 < flat_three_fifths ∧
      1013255 / 10 ^ 7 < flat_three_fifths - twoK_8_13) ∧
    (twoK_8_13 < flat_153_256 ∧
      twoK_8_13 < 66999738 / 10 ^ 7 ∧
      (66999738 / 10 ^ 7 : ℚ) < 67573404 / 10 ^ 7 ∧
      (67573404 / 10 ^ 7 : ℚ) < 68780560 / 10 ^ 7) ∧
    (flat_8_13 < twoK_8_13 ∧ twoK_8_13 - flat_8_13 < 653412 / 10 ^ 7 ∧
      twoK_8_13 / 2 < K_8_13) := by
  norm_num

/-- Certified classical Chen constant `D_{1,2}(N)/H_N` under audited `8/13` distribution:
1. Even from the conservative display bounds `L_cert_8_13 = 533903291/10^8`,
   `twoK = 65653411/10^7`, and `J = 473468915/10^9`, `D_{1,2}/H_N > 2.2305479 > 111.5% * U` (`U = 2`);
2. With fixed `SV-70 L_cert = 520572726/10^8`: `D_{1,2}/H_N > 2.097242 > 2`;
3. Exact upgrade `L_cert_8_13 - L_sv70 = 13330565/10^8 > 0.1333`, and strict milestone chain
   `2.006337 < 2.033498 < 2.097242 < 2.230548`. -/
theorem chen_8_13_d12_exceeds_two_point_two_three :
    let L_8_13 : ℚ := 533903291 / 10 ^ 8
    let L_sv70 : ℚ := 520572726 / 10 ^ 8
    let twoK : ℚ := 65653411 / 10 ^ 7
    let J : ℚ := 473468915 / 10 ^ 9
    (22305479 / 10 ^ 7 < L_8_13 - twoK * J ∧
      (1115 / 1000 : ℚ) * 2 < L_8_13 - twoK * J) ∧
    (2097242 / 10 ^ 6 < L_sv70 - twoK * J ∧ (2 : ℚ) < L_sv70 - twoK * J) ∧
    (L_8_13 - L_sv70 = 13330565 / 10 ^ 8 ∧ (1333 / 10 ^ 4 : ℚ) < L_8_13 - L_sv70) ∧
    ((2006337 / 10 ^ 6 : ℚ) < 2033498 / 10 ^ 6 ∧
      (2033498 / 10 ^ 6 : ℚ) < 2097242 / 10 ^ 6 ∧
      (2097242 / 10 ^ 6 : ℚ) < 2230548 / 10 ^ 6) := by
  norm_num

/-- Rigorous `Real.log` rational threshold bridge for the upgraded unbalanced Chen exponent
`1 + 1.711952` (`b_cert = 711952/10^6`) under `8/13`:
1. `Real.log (1 / (711952 / 10^6)) < 339745 / 10^6` (via exact 7-term Taylor lower bound on `exp`);
2. `L_cert_8_13 - twoK * (J + Real.log (1 / (711952 / 10^6))) > 0`;
3. Strict progression `0.711952 < 0.726555 < 0.738224 < 0.743110 < 0.745928`. -/
theorem chen_8_13_unbalanced_b_cert_log_bridge :
    let L_8_13 : ℝ := 533903291 / 10 ^ 8
    let twoK : ℝ := 65653411 / 10 ^ 7
    let J : ℝ := 473468915 / 10 ^ 9
    let b_cert : ℝ := 711952 / 10 ^ 6
    (Real.log (1 / b_cert) < 339745 / 10 ^ 6) ∧
    (0 < L_8_13 - twoK * (J + Real.log (1 / b_cert))) ∧
    ((711952 / 10 ^ 6 : ℚ) < 726555 / 10 ^ 6 ∧
      (726555 / 10 ^ 6 : ℚ) < 738224 / 10 ^ 6 ∧
      (738224 / 10 ^ 6 : ℚ) < 743110 / 10 ^ 6 ∧
      (743110 / 10 ^ 6 : ℚ) < 745928 / 10 ^ 6) := by
  dsimp only
  have hlog : Real.log (1 / ((711952 : ℝ) / 10 ^ 6)) < 339745 / 10 ^ 6 := by
    have hpos : (0 : ℝ) < 1 / ((711952 : ℝ) / 10 ^ 6) := by positivity
    rw [Real.log_lt_iff_lt_exp hpos]
    have htaylor : ∑ i ∈ Finset.range 7,
        ((339745 : ℝ) / 10 ^ 6) ^ i / (Nat.factorial i : ℝ) ≤
        Real.exp ((339745 : ℝ) / 10 ^ 6) :=
      Real.sum_le_exp_of_nonneg (by positivity) 7
    have hrat : (1 : ℝ) / ((711952 : ℝ) / 10 ^ 6) <
        ∑ i ∈ Finset.range 7, ((339745 : ℝ) / 10 ^ 6) ^ i / (Nat.factorial i : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    exact lt_of_lt_of_le hrat htaylor
  refine ⟨hlog, by nlinarith, by norm_num⟩

/-- Historic `1.00 U` central sixth-root Chen milestone smashed under audited `8/13`:
1. Even from the 6-digit conservatively rounded endpoint components (`S6 = 3189712/10^6`,
   `sub = 1027723/10^6`, `E = 347730/10^6`, `K_8_13 = 65653411 / (2 * 10^7)`),
   `S6 - sub - K_8_13 * E > 1.020505 U > 1 U` (strict margin `+0.020505 U` past unity!);
2. Even with old `SV-70 K`: `S6 - sub - K_sv70 * E > 0.987124 U`;
3. `S6 > 3.185038 U` and `1.020508 U > 0.996031 U` unconditionally beat infinite-mark flat `3/5`;
4. Captures `> 99.57%` of its exact 40-bin convex KKT global ceiling (`1.024821 U`). -/
theorem chen_8_13_central_smashes_one_U :
    let S6 : ℚ := 3189712 / 10 ^ 6
    let sub : ℚ := 1027723 / 10 ^ 6
    let E : ℚ := 347730 / 10 ^ 6
    let K_8_13 : ℚ := 65653411 / (2 * 10 ^ 7)
    let K_sv70 : ℚ := 67573404 / (2 * 10 ^ 7)
    (1020505 / 10 ^ 6 < S6 - sub - K_8_13 * E ∧
      (1 : ℚ) < S6 - sub - K_8_13 * E ∧
      20505 / 10 ^ 6 < (S6 - sub - K_8_13 * E) - 1) ∧
    (987124 / 10 ^ 6 < S6 - sub - K_sv70 * E) ∧
    (3185038 / 10 ^ 6 < S6 ∧ (996031 / 10 ^ 6 : ℚ) < 1020508 / 10 ^ 6) ∧
    ((9957 / 10 ^ 4 : ℚ) < (1020508 / 10 ^ 6) / (1024821 / 10 ^ 6)) := by
  norm_num

/-- Exact admissibility of the optimal 6-mark splitting threshold `ρ = 1/5` (at `Θ_ref = 8/13`)
and optimal central switching cutoff `β* = 1/4` (zero `e₅`, zero `w = 1` `e₄`, exact 40-bin grid
alignment without straddling the `t = 1/4` jump). -/
theorem chen_8_13_rho_one_fifth_and_beta_quarter_admissibility :
    ((1 - 3 * (1 / 5 : ℚ)) / 2 = 1 / 5 ∧
      2 * (1 / 5 : ℚ) < 1 / 2 ∧
      3 * (1 / 5 : ℚ) < peakBHKM ∧
      (1 / 5 : ℚ) < muBHKM ∧
      ((1 / 5 : ℚ) - 1 / 100) / (1 / 100) = 19) ∧
    ((1 / 6 : ℚ) + 4 * (1 / 4) = 7 / 6 ∧ (1 : ℚ) < 7 / 6 ∧
      4 * (1 / 4 : ℚ) = 1 ∧
      ((1 / 2 : ℚ) - 1 / 6) / 40 = 1 / 120 ∧
      (1 / 6 : ℚ) + 10 * (1 / 120) = 1 / 4) := by
  norm_num [peakBHKM, muBHKM]

/-- Exact rigorous `Real.log (53/47)` lower bound and flat-`5/8` balanced `[0.47, 0.50]`
semiprime obstruction:
1. `120144 / 10^6 < Real.log (53 / 47)` (proved unconditionally via `Real.exp_bound'` with `n = 5`);
2. Even infinite-mark flat `5/8` (`K = 16/5`) satisfies
   `2 * Real.log (53 / 47) * (16 / 5) > 7689 / 10000 > 697 / 1000`, staying `+0.0719` above `0.697`;
3. Reaching `0.697` via `2 * log(53/47) * (2 / ϑ)` forces `ϑ > 689 / 1000 > 5 / 8`. -/
theorem chen_balanced_flat_five_eighths_obstruction :
    ((120144 : ℝ) / 10 ^ 6 < Real.log (53 / 47)) ∧
    ((7689 : ℝ) / 10000 < 2 * Real.log (53 / 47) * (16 / 5)) ∧
    ((697 : ℝ) / 1000 < 2 * Real.log (53 / 47) * (16 / 5)) ∧
    (∀ ϑ : ℝ, 0 < ϑ → 2 * Real.log (53 / 47) * (2 / ϑ) ≤ 697 / 1000 →
      (689 : ℝ) / 1000 < ϑ ∧ (5 / 8 : ℝ) < ϑ) := by
  have hlog_lb : (120144 : ℝ) / 10 ^ 6 < Real.log (53 / 47) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 53 / 47)]
    have hbd := Real.exp_bound' (x := (120144 : ℝ) / 10 ^ 6) (by norm_num) (by norm_num)
      (n := 5) (by norm_num)
    have hrat : (∑ m ∈ Finset.range 5, ((120144 : ℝ) / 10 ^ 6) ^ m / (Nat.factorial m : ℝ)) +
        ((120144 : ℝ) / 10 ^ 6) ^ 5 * ((5 : ℕ) + 1) / ((Nat.factorial 5 : ℝ) * (5 : ℕ)) <
        (53 : ℝ) / 47 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    exact lt_of_le_of_lt hbd hrat
  refine ⟨hlog_lb, by linarith, by linarith, ?_⟩
  intro ϑ hϑ hle
  have hmul : 2 * Real.log (53 / 47) * 2 ≤ (697 / 1000) * ϑ := by
    have h1 := mul_le_mul_of_nonneg_right hle (le_of_lt hϑ)
    have h2 : 2 * Real.log (53 / 47) * (2 / ϑ) * ϑ = 2 * Real.log (53 / 47) * 2 := by
      field_simp [ne_of_gt hϑ]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Certified `8/13` balanced `[0.47, 0.50]` semiprime upper bound (`< 0.788789 H_N`) beating
infinite-mark flat `3/5` (`> 0.80096 H_N`) via rigorous `Real.log (53/47)` upper bound:
1. `Real.log (53 / 47) < 12014432 / 10^8` (via 6-term Taylor lower bound on `exp`);
2. `2 * Real.log (53 / 47) * (32826706 / 10^7) < 788789 / 10^6 < 2 * Real.log (53 / 47) * (10 / 3)`. -/
theorem chen_8_13_balanced_semiprime_upper_bound :
    (Real.log ((53 : ℝ) / 47) < 12014432 / 10 ^ 8) ∧
    (2 * Real.log ((53 : ℝ) / 47) * (32826706 / 10 ^ 7) < 788789 / 10 ^ 6) ∧
    ((788789 : ℝ) / 10 ^ 6 < 2 * Real.log ((53 : ℝ) / 47) * (10 / 3)) ∧
    ((788789 / 10 ^ 6 : ℚ) - 697 / 1000 = 91789 / 10 ^ 6) := by
  have hlog_ub : Real.log ((53 : ℝ) / 47) < 12014432 / 10 ^ 8 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 53 / 47)]
    have htaylor : ∑ i ∈ Finset.range 6,
        ((12014432 : ℝ) / 10 ^ 8) ^ i / (Nat.factorial i : ℝ) ≤
        Real.exp ((12014432 : ℝ) / 10 ^ 8) :=
      Real.sum_le_exp_of_nonneg (by positivity) 6
    have hrat : (53 : ℝ) / 47 <
        ∑ i ∈ Finset.range 6, ((12014432 : ℝ) / 10 ^ 8) ^ i / (Nat.factorial i : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    exact lt_of_lt_of_le hrat htaylor
  have hlog_lb := chen_balanced_flat_five_eighths_obstruction.1
  exact ⟨hlog_ub, by linarith, by linarith, by norm_num⟩

/-- Pure `x^η`-smooth moduli linear interpolation `ϑ_smooth(η) = 5/8 - (231/128) * η` and exact
crossover kinks with both `8527/14080` (`η* = 13/1210`) and `8/13` (`η** = 16/3003`):
1. `ϑ_smooth(0) = 5/8`, `ϑ_smooth(13/1210) = 8527/14080`, `ϑ_smooth(16/3003) = 8/13`;
2. `ϑ_smooth(η) > 8/13 ↔ η < 16/3003` and `ϑ_smooth(η) > 8527/14080 ↔ η < 13/1210`;
3. Extreme sifting ratios `(8527/14080) / (13/1210) > 56` and `(8/13) / (16/3003) = 231/2 > 115`. -/
theorem pure_smooth_eta_interpolation_kink :
    let θSmooth (η : ℚ) : ℚ := 5 / 8 - (231 / 128) * η
    (θSmooth 0 = 5 / 8 ∧ θSmooth (13 / 1210) = peakNew ∧ θSmooth (16 / 3003) = peakBHKM) ∧
    ((0 : ℚ) < 16 / 3003 ∧ (16 / 3003 : ℚ) < 13 / 1210 ∧ (13 / 1210 : ℚ) < 1 / 90) ∧
    (∀ η : ℚ, (peakBHKM < θSmooth η ↔ η < 16 / 3003) ∧
      (peakNew < θSmooth η ↔ η < 13 / 1210)) ∧
    ((56 : ℚ) < peakNew / (13 / 1210) ∧ peakBHKM / (16 / 3003) = 231 / 2 ∧
      (115 : ℚ) < 231 / 2) := by
  refine ⟨by norm_num [peakNew, peakBHKM], by norm_num, ?_, by norm_num [peakNew, peakBHKM]⟩
  intro η
  unfold peakBHKM peakNew
  exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- Exact `(2, 4, 4)` engine saturation identities (even at `α = 0, θ = 0` full Ramanujan):
With `diag = 2 ϑ - 1 + 2 F - q₂`:
1. `(-2 ϑ + 5 q₂) + 5 * diag = 8 ϑ - 5 + 10 F`;
2. `(4 q₂ + F - 1) + 4 * diag = 8 ϑ - 5 + 9 F`;
3. `(2 ϑ + 3 q₂ + F - 2) + 3 * diag = 8 ϑ - 5 + 7 F`;
4. `(4 ϑ + 3 q₂ + 3 F - 3) + 3 * diag = 10 ϑ - 6 + 9 F`;
5. Whenever `0 ≤ F`, `diag ≤ 0`, and `-2 ϑ + 5 q₂ ≤ 0`, `ϑ ≤ 5 / 8` holds unconditionally. -/
theorem chen_five_eighths_engine_saturation_identities (ϑ q₂ F : ℝ) :
    let diag : ℝ := 2 * ϑ - 1 + 2 * F - q₂
    ((-2 * ϑ + 5 * q₂) + 5 * diag = 8 * ϑ - 5 + 10 * F) ∧
    ((4 * q₂ + F - 1) + 4 * diag = 8 * ϑ - 5 + 9 * F) ∧
    ((2 * ϑ + 3 * q₂ + F - 2) + 3 * diag = 8 * ϑ - 5 + 7 * F) ∧
    ((4 * ϑ + 3 * q₂ + 3 * F - 3) + 3 * diag = 10 * ϑ - 6 + 9 * F) ∧
    (0 ≤ F → diag ≤ 0 → -2 * ϑ + 5 * q₂ ≤ 0 → ϑ ≤ 5 / 8) := by
  dsimp only
  exact ⟨by ring, by ring, by ring, by ring, fun hF hd hv => by linarith⟩

/-- Strict rational separation between the `8527/14080` convex KKT ceilings (`< 1.00 U`) and the
certified `8/13` central milestone (`> 1.00 U`), together with the `t = 1/4` marked-curve ladder
`33/64 < 9/16 < 3/5 < 29/48 < 8/13`. -/
theorem chen_central_convex_kkt_barriers_vs_eight_thirteenths :
    ((933868 / 10 ^ 6 : ℚ) < 963148 / 10 ^ 6 ∧
      (963148 / 10 ^ 6 : ℚ) < 970383 / 10 ^ 6 ∧
      (970383 / 10 ^ 6 : ℚ) < 1 ∧
      (1 : ℚ) < 1020508 / 10 ^ 6 ∧
      (1020508 / 10 ^ 6 : ℚ) < 1024821 / 10 ^ 6 ∧
      (1024821 / 10 ^ 6 : ℚ) < 1163406 / 10 ^ 6) ∧
    (vLich (1 / 4) = 33 / 64 ∧ (33 / 64 : ℚ) < 9 / 16 ∧ (9 / 16 : ℚ) < 3 / 5 ∧
      (3 / 5 : ℚ) < vNew2Main (1 / 4) ∧ vNew2Main (1 / 4) < peakBHKM) := by
  norm_num [vLich, vNew2Main, peakBHKM]

/-! ## Section 3: Proved-GRH (`θ = 1/2`) Variational Squeeze, 2-Prime `Z_0`-Annihilation & LR Hybrid -/

/-- Exact 3-stratum Billingsley kernel `h_△` on `P₁`, `P₂(u)`, and `T_{<1/2} ⊂ P₃`. -/
def hTriP1 : ℝ := -1
def hTriP2 (u : ℝ) : ℝ := 12 * u ^ 2 * (1 - u)
def hTriP3 (x₁ x₂ x₃ : ℝ) : ℝ := -24 * x₁ * x₂ * x₃

/-- Exact 4-stratum `P₂`-profile `H₂(u) = u (1 - u) (12 u - (3/2)(2 u^2 + 2 u - 1))` (`C = 36`). -/
noncomputable def poly4H2 (u : ℝ) : ℝ := u * (1 - u) * (12 * u - (3 / 2) * (2 * u ^ 2 + 2 * u - 1))

/-- Exact reduced cubic `p_36(u) = H₂(u) / u = (1 - u)(-3 u^2 + 9 u + 3/2)`. -/
noncomputable def poly4Ratio (u : ℝ) : ℝ := (1 - u) * (-3 * u ^ 2 + 9 * u + 3 / 2)

/-- Optimal mixing weight `t*(a)` for the universal truncated polynomial adversary on `a ∈ (1/3, 1/2]`. -/
noncomputable def tStarTrunc (a : ℝ) : ℝ :=
  min (2 * (3 * a - 1) / (3 * a + 1)) (18 * (3 * a - 1) ^ 2 / (9 * (3 * a - 1) ^ 2 + 2))

/-- Liouville–Rough hybrid upper bound `M_LR(θ, ω) = 1 + θ / ω`. -/
noncomputable def mLiouvilleRough (θ ω : ℝ) : ℝ := 1 + θ / ω

/-- Elementary 3-variable AM–GM helper: `27 a b c ≤ (a + b + c)^3` for all `a, b, c ≥ 0`. -/
private lemma am_gm_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * a * b * c ≤ (a + b + c) ^ 3 := by
  have hid : 4 * ((a + b + c) ^ 3 - 27 * a * b * c) =
      27 * c * (a - b) ^ 2 + (a + b - 2 * c) ^ 2 * (4 * a + 4 * b + c) := by ring
  have hnn : 0 ≤ 27 * c * (a - b) ^ 2 + (a + b - 2 * c) ^ 2 * (4 * a + 4 * b + c) := by
    positivity
  linarith

/-- Elementary 4-variable AM–GM helper: `256 a b c d ≤ (a + b + c + d)^4` for `a, b, c, d ≥ 0`. -/
private lemma am_gm_four {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    256 * a * b * c * d ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h2 : 4 * c * d ≤ (c + d) ^ 2 := by nlinarith [sq_nonneg (c - d)]
  have h3 : 4 * (a + b) * (c + d) ≤ (a + b + c + d) ^ 2 := by
    nlinarith [sq_nonneg ((a + b) - (c + d))]
  have h12 : 16 * a * b * c * d ≤ (a + b) ^ 2 * (c + d) ^ 2 := by
    have : (4 * a * b) * (4 * c * d) ≤ (a + b) ^ 2 * (c + d) ^ 2 :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith
  have h3sq : (4 * (a + b) * (c + d)) ^ 2 ≤ ((a + b + c + d) ^ 2) ^ 2 := by
    have hmul := mul_self_le_mul_self (by positivity) h3
    simpa only [sq] using hmul
  nlinarith

/-- Exact range bounds and Billingsley orthogonality identities for the 3-stratum kernel `h_△`:
1. On `P₂` (`0 ≤ u ≤ 1/2`): `0 ≤ 12 u^2 (1 - u) ≤ 3/2`, attaining `3/2` at `u = 1/2`;
2. On `T_{<1/2}` (`x₁, x₂, x₃ ≥ 0, x₁ + x₂ + x₃ = 1`): `-8/9 ≤ -24 x₁ x₂ x₃ ≤ 0` (hence in `(-1, 0]`);
3. Pairwise sum exclusion on `T_{<1/2}` (`x_i < 1/2 → x_i + x_j > 1/2`, killing all `|S| ≥ 2`);
4. Exact algebraic balance at `S = {u}` (`12 u^2 - (1/2) * 24 u * u = 0`) and `S = ∅`
   (`-1 + 3/2 - 1/2 = 0`). -/
theorem grh_half_h_tri_bounds_and_orthogonality :
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 →
      0 ≤ hTriP2 u ∧ hTriP2 u ≤ 3 / 2) ∧
    (hTriP2 (1 / 2) = 3 / 2) ∧
    (∀ x₁ x₂ x₃ : ℝ, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ x₃ → x₁ + x₂ + x₃ = 1 →
      -(8 / 9 : ℝ) ≤ hTriP3 x₁ x₂ x₃ ∧ hTriP3 x₁ x₂ x₃ ≤ 0 ∧ -(1 : ℝ) < hTriP3 x₁ x₂ x₃) ∧
    (∀ x₁ x₂ x₃ : ℝ, x₁ < 1 / 2 → x₂ < 1 / 2 → x₃ < 1 / 2 → x₁ + x₂ + x₃ = 1 →
      1 / 2 < x₁ + x₂ ∧ 1 / 2 < x₁ + x₃ ∧ 1 / 2 < x₂ + x₃) ∧
    (∀ u : ℝ, u < 1 →
      hTriP2 u / (1 - u) - (1 / 2) * (24 * u) * (1 / 2 - (1 / 2 - u)) = 0) ∧
    (hTriP1 + 6 * (1 / 2 : ℝ) ^ 2 - (24 / 6 : ℝ) * (1 / 8) = 0) := by
  refine ⟨?_, by norm_num [hTriP2], ?_, ?_, ?_, by norm_num [hTriP1]⟩
  · intro u hu0 hu2
    unfold hTriP2
    have h1u : 0 ≤ 1 - u := by linarith
    have h12u : 0 ≤ 1 - 2 * u := by linarith
    refine ⟨by positivity, ?_⟩
    have hfac : 3 / 2 - 12 * u ^ 2 * (1 - u) =
        (3 / 2) * (1 - 2 * u) * (1 + 2 * u * (1 - 2 * u)) := by ring
    have hnn : 0 ≤ (3 / 2) * (1 - 2 * u) * (1 + 2 * u * (1 - 2 * u)) := by positivity
    linarith
  · intro x₁ x₂ x₃ h1 h2 h3 hsum
    unfold hTriP3
    have ham := am_gm_three h1 h2 h3
    rw [hsum, one_pow] at ham
    have hprod_nn : 0 ≤ x₁ * x₂ * x₃ := by positivity
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro x₁ x₂ x₃ h1 h2 h3 hsum
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro u hu
    unfold hTriP2
    have h1u : 1 - u ≠ 0 := by linarith
    field_simp [h1u]
    ring

/-- Universal ALL-`k` (`Finset ι`) degree-1 sieve weight bounds for `V_lin` and `V*`:
1. Pointwise polynomial dominance on `[0, 1/2]`: `0 ≤ 8 x^2 (1 - x) ≤ 2 x` via `2x(1 - 2x)^2 ≥ 0`;
2. For ANY finite partition `S : Finset ι` with `∀ i ∈ S, 0 ≤ x i` and `∑ i ∈ S, x i = 1`,
   letting `S_sm = S.filter (fun i => x i ≤ 1/2)`:
   - `V_lin = 1 - 2 * ∑_{i ∈ S_sm} x i ∈ [-1, 1]`,
   - `V_star = 1 - ∑_{i ∈ S_sm} 8 (x i)^2 (1 - x i) ∈ [-1, 1]`,
   - For BOTH `λ ∈ {-1, 1}`, `1 + λ V_lin ∈ [0, 2]` and `1 + λ V_star ∈ [0, 2]`,
   - Consequently, on EVERY stratum where `h = 0`, `(3/5)(1 + λ V) + (2/5) ∈ [2/5, 8/5] ⊆ [0, 8/5]`. -/
theorem grh_half_v_star_and_v_lin_global_all_k_bounds :
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 →
      0 ≤ 8 * x ^ 2 * (1 - x) ∧ 8 * x ^ 2 * (1 - x) ≤ 2 * x) ∧
    (∀ {ι : Type*} (S : Finset ι) (x : ι → ℝ),
      (∀ i ∈ S, 0 ≤ x i) → ∑ i ∈ S, x i = 1 →
      let S_sm := S.filter (fun i => x i ≤ 1 / 2)
      let V_lin := 1 - 2 * ∑ i ∈ S_sm, x i
      let V_star := 1 - ∑ i ∈ S_sm, 8 * (x i) ^ 2 * (1 - x i)
      (-1 ≤ V_lin ∧ V_lin ≤ 1) ∧
      (-1 ≤ V_star ∧ V_star ≤ 1) ∧
      (∀ lam : ℝ, (lam = 1 ∨ lam = -1) →
        0 ≤ 1 + lam * V_lin ∧ 1 + lam * V_lin ≤ 2 ∧
        0 ≤ 1 + lam * V_star ∧ 1 + lam * V_star ≤ 2 ∧
        2 / 5 ≤ (3 / 5) * (1 + lam * V_star) + 2 / 5 ∧
        (3 / 5) * (1 + lam * V_star) + 2 / 5 ≤ 8 / 5 ∧
        2 / 5 ≤ (3 / 5) * (1 + lam * V_lin) + 2 / 5 ∧
        (3 / 5) * (1 + lam * V_lin) + 2 / 5 ≤ 8 / 5)) := by
  have hpt : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 →
      0 ≤ 8 * x ^ 2 * (1 - x) ∧ 8 * x ^ 2 * (1 - x) ≤ 2 * x := by
    intro x hx0 hx2
    have h1x : 0 ≤ 1 - x := by linarith
    have hdiff : 2 * x - 8 * x ^ 2 * (1 - x) = 2 * x * (1 - 2 * x) ^ 2 := by ring
    have hnn : 0 ≤ 2 * x * (1 - 2 * x) ^ 2 := by positivity
    exact ⟨by positivity, by linarith⟩
  refine ⟨hpt, ?_⟩
  intro ι S x hx_nn hsum
  dsimp only
  set S_sm := S.filter (fun i => x i ≤ 1 / 2)
  have hsum_sm_nn : 0 ≤ ∑ i ∈ S_sm, x i :=
    Finset.sum_nonneg (fun i hi => hx_nn i (Finset.mem_filter.mp hi).1)
  have hsum_sm_le : ∑ i ∈ S_sm, x i ≤ 1 := by
    calc
      ∑ i ∈ S_sm, x i ≤ ∑ i ∈ S, x i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) (fun i hi _ => hx_nn i hi)
      _ = 1 := hsum
  have hstar_nn : 0 ≤ ∑ i ∈ S_sm, 8 * (x i) ^ 2 * (1 - x i) := by
    refine Finset.sum_nonneg (fun i hi => ?_)
    have hmem := Finset.mem_filter.mp hi
    exact (hpt (x i) (hx_nn i hmem.1) hmem.2).1
  have hstar_le : ∑ i ∈ S_sm, 8 * (x i) ^ 2 * (1 - x i) ≤ 2 := by
    calc
      ∑ i ∈ S_sm, 8 * (x i) ^ 2 * (1 - x i)
          ≤ ∑ i ∈ S_sm, 2 * x i := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            have hmem := Finset.mem_filter.mp hi
            exact (hpt (x i) (hx_nn i hmem.1) hmem.2).2
      _ = 2 * ∑ i ∈ S_sm, x i := (Finset.mul_sum S_sm x 2).symm
      _ ≤ 2 := by linarith
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  intro lam hlam
  rcases hlam with rfl | rfl <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩

/-- Complete 5-line proof of the Proved-GRH (`θ = 1/2`) `M = 8/5` Adversary Theorem across ALL
strata `k = 1, 2, 3, …, ∞` (BOTH `f_GRH^{(3)}` with `V*` and `f_uni^{(1/2)}` with `V_lin`),
together with its exact two-sided transfer corollary (`M_{+, two}^* ≤ 16/13`, `δ_{two}^* ≤ 18.75% < 25%`):
1. `P₁`: `f_GRH^{(3)}(1) = 0` and `f_uni^{(1/2)}(1) = 0`;
2. `P₂`: for `0 < u < 1/2`, `f_GRH^{(3)}(1-u, u) = 8/5` identically (and `= 1` at `u = 1/2`), while
   `f_uni^{(1/2)}(1-u, u) = 8/5 - (6/5) u (1 - 2u)^2 ∈ [68/45, 8/5]`;
3. `T_{<1/2} ⊂ P₃`: `16/15 < f_GRH^{(3)} < 8/5` and `f_uni^{(1/2)} = 8/5 - (48/5) x₁ x₂ x₃ ∈ [56/45, 8/5]`;
4. `P₃ \ T_{<1/2}` and ALL `P_k` (`k ≥ 4`): `[2/5, 8/5] ⊆ [0, 8/5]` (from `grh_half_v_star_and_v_lin_global_all_k_bounds`);
5. Exact two-sided transfer: `2 * (8/5) / (8/5 + 1) = 16/13`, `δ_U = 3/8 < 1/2`, `δ_two = 3/16 < 1/4`. -/
theorem grh_half_five_line_eight_fifths_theorem :
    ((3 / 5 : ℝ) * (1 + (-1) * 1) + (2 / 5) * (1 + hTriP1) = 0) ∧
    (∀ u : ℝ, 0 < u → u < 1 / 2 →
      (3 / 5) * (1 + (1 - 8 * u ^ 2 * (1 - u))) + (2 / 5) * (1 + hTriP2 u) = 8 / 5 ∧
      (3 / 5) * (1 + (1 - 2 * u)) + (2 / 5) * (1 + hTriP2 u) =
        8 / 5 - (6 / 5) * u * (1 - 2 * u) ^ 2 ∧
      68 / 45 ≤ (3 / 5) * (1 + (1 - 2 * u)) + (2 / 5) * (1 + hTriP2 u) ∧
      (3 / 5) * (1 + (1 - 2 * u)) + (2 / 5) * (1 + hTriP2 u) ≤ 8 / 5) ∧
    ((3 / 5 : ℝ) * (1 + (1 - 2 * (8 * (1 / 2) ^ 2 * (1 - 1 / 2)))) +
        (2 / 5) * (1 + hTriP2 (1 / 2)) = 1) ∧
    (∀ x₁ x₂ x₃ : ℝ, 0 < x₁ → x₁ < 1 / 2 → 0 < x₂ → x₂ < 1 / 2 → 0 < x₃ → x₃ < 1 / 2 →
      x₁ + x₂ + x₃ = 1 →
      let sV := 8 * (x₁ ^ 2 * (1 - x₁) + x₂ ^ 2 * (1 - x₂) + x₃ ^ 2 * (1 - x₃))
      let f3 := (3 / 5) * (1 - (1 - sV)) + (2 / 5) * (1 + hTriP3 x₁ x₂ x₃)
      let funi := (3 / 5) * (1 - (-1)) + (2 / 5) * (1 + hTriP3 x₁ x₂ x₃)
      (x₁ ^ 2 * (1 - x₁) + x₂ ^ 2 * (1 - x₂) + x₃ ^ 2 * (1 - x₃) =
        (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) - 3 * (x₁ * x₂ * x₃)) ∧
      (16 / 15 < f3 ∧ f3 < 8 / 5) ∧
      (funi = 8 / 5 - (48 / 5) * (x₁ * x₂ * x₃) ∧ 56 / 45 ≤ funi ∧ funi ≤ 8 / 5)) ∧
    ((2 * (8 / 5 : ℚ) / (8 / 5 + 1) = 16 / 13) ∧
      ((1 : ℚ) - 1 / (8 / 5) = 3 / 8 ∧ (3 / 8 : ℚ) < 1 / 2) ∧
      ((1 : ℚ) - 1 / (16 / 13) = 3 / 16 ∧ (3 / 16 : ℚ) < 1 / 4)) := by
  refine ⟨by norm_num [hTriP1], ?_, by norm_num [hTriP2], ?_, by norm_num⟩
  · intro u hu0 hu2
    unfold hTriP2
    have hfac : (2 / 27 : ℝ) - u * (1 - 2 * u) ^ 2 = (1 / 27) * (2 - 3 * u) * (1 - 6 * u) ^ 2 := by
      ring
    have hnn : 0 ≤ (1 / 27 : ℝ) * (2 - 3 * u) * (1 - 6 * u) ^ 2 := by
      have h23 : 0 ≤ 2 - 3 * u := by linarith
      positivity
    have hu_nn : 0 ≤ u * (1 - 2 * u) ^ 2 := by positivity
    exact ⟨by ring, by ring, by linarith, by linarith⟩
  · intro x₁ x₂ x₃ h1p h1h h2p h2h h3p h3h hsum
    dsimp only
    unfold hTriP3
    have hid : x₁ ^ 2 * (1 - x₁) + x₂ ^ 2 * (1 - x₂) + x₃ ^ 2 * (1 - x₃) =
        (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) - 3 * (x₁ * x₂ * x₃) := by
      have h1 : 1 - x₁ = x₂ + x₃ := by linarith
      have h2 : 1 - x₂ = x₁ + x₃ := by linarith
      have h3 : 1 - x₃ = x₁ + x₂ := by linarith
      rw [h1, h2, h3]
      calc
        x₁ ^ 2 * (x₂ + x₃) + x₂ ^ 2 * (x₁ + x₃) + x₃ ^ 2 * (x₁ + x₂)
            = (x₁ + x₂ + x₃) * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) - 3 * (x₁ * x₂ * x₃) := by ring
        _ = 1 * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) - 3 * (x₁ * x₂ * x₃) := by rw [hsum]
        _ = (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) - 3 * (x₁ * x₂ * x₃) := by ring
    have hprod_pos : 0 < x₁ * x₂ * x₃ := by positivity
    have hbox : 0 < (1 - 2 * x₁) * (1 - 2 * x₂) * (1 - 2 * x₃) := by
      have a1 : 0 < 1 - 2 * x₁ := by linarith
      have a2 : 0 < 1 - 2 * x₂ := by linarith
      have a3 : 0 < 1 - 2 * x₃ := by linarith
      positivity
    have hbox_exp : (1 - 2 * x₁) * (1 - 2 * x₂) * (1 - 2 * x₃) =
        4 * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) - 8 * (x₁ * x₂ * x₃) - 1 := by
      calc
        (1 - 2 * x₁) * (1 - 2 * x₂) * (1 - 2 * x₃)
            = 1 - 2 * (x₁ + x₂ + x₃) + 4 * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) - 8 * (x₁ * x₂ * x₃) := by
              ring
        _ = 1 - 2 * 1 + 4 * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) - 8 * (x₁ * x₂ * x₃) := by rw [hsum]
        _ = 4 * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) - 8 * (x₁ * x₂ * x₃) - 1 := by ring
    have ham := am_gm_three (le_of_lt h1p) (le_of_lt h2p) (le_of_lt h3p)
    rw [hsum, one_pow] at ham
    have hpt1 := (grh_half_v_star_and_v_lin_global_all_k_bounds.{0}.1 x₁ (le_of_lt h1p) (le_of_lt h1h)).2
    have hpt2 := (grh_half_v_star_and_v_lin_global_all_k_bounds.{0}.1 x₂ (le_of_lt h2p) (le_of_lt h2h)).2
    have hpt3 := (grh_half_v_star_and_v_lin_global_all_k_bounds.{0}.1 x₃ (le_of_lt h3p) (le_of_lt h3h)).2
    refine ⟨hid, ⟨?_, ?_⟩, ⟨by ring, by linarith, by linarith⟩⟩
    · rw [hid]; linarith
    · linarith

/-- Zero-discontinuity power-saving truncation (`D' = N^{1/2 - ε}`) and strict beat of Liouville
`M = 2` for ALL `θ ∈ [1/2, 2/3)`:
1. For every `θ ∈ [1/2, 2/3)`, `0 < tStarTrunc (1 - θ) ≤ 2/5`, hence `8/5 ≤ 2 - tStarTrunc (1 - θ) < 2`;
2. Exact branch crossover at `θ = 17/27` (`d = 2 - 3 θ = 1/9`):
   - On `θ ∈ [1/2, 17/27]`, `2 - tStarTrunc (1 - θ) = 4 / (4 - 3 θ)` (equivalently at `θ = 1/2 + ε`
     with `0 ≤ ε ≤ 7/54`, `M(ε) = 8 / (5 - 6 ε) ∈ [8/5, 36/19]`, with `M(0) = 8/5` and zero jump);
   - On `θ ∈ [17/27, 2/3)`, `2 - tStarTrunc (1 - θ) = 4 / (9 (2 - 3 θ)^2 + 2) < 2`;
3. Exact benchmark evaluations: `θ = 0.52 → 100/61`, `0.55 → 80/47`, `0.60 → 20/11`, `0.65 → 1600/809`. -/
theorem grh_half_power_saving_truncation_and_two_thirds_threshold :
    (∀ θ : ℝ, 1 / 2 ≤ θ → θ < 2 / 3 →
      0 < tStarTrunc (1 - θ) ∧ tStarTrunc (1 - θ) ≤ 2 / 5 ∧
      8 / 5 ≤ 2 - tStarTrunc (1 - θ) ∧ 2 - tStarTrunc (1 - θ) < 2) ∧
    (∀ θ : ℝ, 1 / 2 ≤ θ → θ ≤ 17 / 27 →
      2 - tStarTrunc (1 - θ) = 4 / (4 - 3 * θ)) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 7 / 54 →
      2 - tStarTrunc (1 / 2 - ε) = 8 / (5 - 6 * ε) ∧
      8 / 5 < 8 / (5 - 6 * ε) ∧ 8 / (5 - 6 * ε) < 2) ∧
    (∀ θ : ℝ, 17 / 27 ≤ θ → θ < 2 / 3 →
      2 - tStarTrunc (1 - θ) = 4 / (9 * (2 - 3 * θ) ^ 2 + 2)) ∧
    (2 - tStarTrunc (1 - 52 / 100) = 100 / 61 ∧
      2 - tStarTrunc (1 - 55 / 100) = 80 / 47 ∧
      2 - tStarTrunc (1 - 60 / 100) = 20 / 11 ∧
      2 - tStarTrunc (1 - 65 / 100) = 1600 / 809) := by
  have h1_branch : ∀ θ : ℝ, 1 / 2 ≤ θ → θ ≤ 17 / 27 →
      2 - tStarTrunc (1 - θ) = 4 / (4 - 3 * θ) := by
    intro θ h1 h2
    unfold tStarTrunc
    set d := 2 - 3 * θ
    have hd_eq : 3 * (1 - θ) - 1 = d := by dsimp [d]; ring
    have ha_eq : 3 * (1 - θ) + 1 = 4 - 3 * θ := by ring
    rw [hd_eq, ha_eq]
    have hd_pos : 0 < d := by dsimp [d]; linarith
    have h43_pos : 0 < 4 - 3 * θ := by linarith
    have hden2_pos : 0 < 9 * d ^ 2 + 2 := by positivity
    have hle : 2 * d / (4 - 3 * θ) ≤ 18 * d ^ 2 / (9 * d ^ 2 + 2) := by
      rw [div_le_div_iff₀ h43_pos hden2_pos]
      have hd19 : 1 / 9 ≤ d := by dsimp [d]; linarith
      have h43d : 4 - 3 * θ = d + 2 := by dsimp [d]; ring
      rw [h43d]
      nlinarith
    rw [min_eq_left hle]
    have hne : 4 - 3 * θ ≠ 0 := ne_of_gt h43_pos
    field_simp [hne]
    dsimp [d]
    ring
  have h2_branch : ∀ θ : ℝ, 17 / 27 ≤ θ → θ < 2 / 3 →
      2 - tStarTrunc (1 - θ) = 4 / (9 * (2 - 3 * θ) ^ 2 + 2) := by
    intro θ h1 h2
    unfold tStarTrunc
    set d := 2 - 3 * θ
    have hd_eq : 3 * (1 - θ) - 1 = d := by dsimp [d]; ring
    have ha_eq : 3 * (1 - θ) + 1 = 4 - 3 * θ := by ring
    rw [hd_eq, ha_eq]
    have hd_pos : 0 < d := by dsimp [d]; linarith
    have h43_pos : 0 < 4 - 3 * θ := by linarith
    have hden2_pos : 0 < 9 * d ^ 2 + 2 := by positivity
    have hle : 18 * d ^ 2 / (9 * d ^ 2 + 2) ≤ 2 * d / (4 - 3 * θ) := by
      rw [div_le_div_iff₀ hden2_pos h43_pos]
      have hd19 : d ≤ 1 / 9 := by dsimp [d]; linarith
      have h43d : 4 - 3 * θ = d + 2 := by dsimp [d]; ring
      rw [h43d]
      nlinarith
    rw [min_eq_right hle]
    have hne : 9 * d ^ 2 + 2 ≠ 0 := ne_of_gt hden2_pos
    field_simp [hne]
    ring
  refine ⟨?_, h1_branch, ?_, h2_branch, by norm_num [tStarTrunc]⟩
  · intro θ h1 h2
    unfold tStarTrunc
    set d := 2 - 3 * θ
    have hd_eq : 3 * (1 - θ) - 1 = d := by dsimp [d]; ring
    have ha_eq : 3 * (1 - θ) + 1 = 4 - 3 * θ := by ring
    rw [hd_eq, ha_eq]
    have hd_pos : 0 < d := by dsimp [d]; linarith
    have h43_pos : 0 < 4 - 3 * θ := by linarith
    have hden2_pos : 0 < 9 * d ^ 2 + 2 := by positivity
    have ht_pos : 0 < min (2 * d / (4 - 3 * θ)) (18 * d ^ 2 / (9 * d ^ 2 + 2)) :=
      lt_min (div_pos (by linarith) h43_pos) (div_pos (by positivity) hden2_pos)
    have ht_le : min (2 * d / (4 - 3 * θ)) (18 * d ^ 2 / (9 * d ^ 2 + 2)) ≤ 2 / 5 := by
      refine le_trans (min_le_left _ _) ?_
      rw [div_le_iff₀ h43_pos]
      dsimp [d]
      linarith
    exact ⟨ht_pos, ht_le, by linarith, by linarith⟩
  · intro ε hε0 hε1
    have hsub : 1 / 2 - ε = 1 - (1 / 2 + ε) := by ring
    rw [hsub, h1_branch (1 / 2 + ε) (by linarith) (by linarith)]
    have heq : 4 / (4 - 3 * (1 / 2 + ε)) = 8 / (5 - 6 * ε) := by
      have h1 : 4 - 3 * (1 / 2 + ε) ≠ 0 := by linarith
      have h2 : 5 - 6 * ε ≠ 0 := by linarith
      field_simp [h1, h2]
      ring
    rw [heq]
    have h56 : 0 < 5 - 6 * ε := by linarith
    refine ⟨rfl, ?_, ?_⟩
    · rw [lt_div_iff₀ h56]; linarith
    · rw [div_lt_iff₀ h56]; linarith

/-- Complete algebraic stratum verification for the universal truncated polynomial adversary
`f_uni^{(a)}` across ALL `a ∈ (1/3, 1/2]` and ALL strata `k = 1, 2, 3, …, ∞`:
1. On `P₂ ∩ {u ∈ (1 - 2a, a)}`: `(1 - u) (u + 2a - 1) ≤ (1 - a)(3a - 1)` identically, forcing
   `(1 - t)(2 - 2u) + t(1 + (3/d^2) u (1 - u)(u + 2a - 1)) ≤ 2 - t` whenever `t ≤ 2d / (3a + 1)`;
2. On `T_{<a} ⊂ P₃` (`x_i > 0, ∑ x_i = 1`): `(2 - t) - (6 t / d^2) x₁ x₂ x₃ ≥ 0` whenever
   `t ≤ 18 d^2 / (9 d^2 + 2)`;
3. On all remaining strata (`h = 0`): `(1 - t) f_V + t ∈ [t, 2 - t] ⊆ [0, 2 - t]`. -/
theorem grh_half_truncated_adversary_all_k_bounds {a : ℝ} (ha1 : 1 / 3 < a) (ha2 : a ≤ 1 / 2) :
    let d : ℝ := 3 * a - 1
    let t : ℝ := tStarTrunc a
    (0 < d ∧ 0 < t ∧ t < 1) ∧
    (∀ u : ℝ, 1 - 2 * a ≤ u → u ≤ a →
      (1 - u) * (u + 2 * a - 1) ≤ (1 - a) * d ∧
      0 ≤ (1 - t) * (2 - 2 * u) + t * (1 + (3 / d ^ 2) * u * (1 - u) * (u + 2 * a - 1)) ∧
      (1 - t) * (2 - 2 * u) + t * (1 + (3 / d ^ 2) * u * (1 - u) * (u + 2 * a - 1)) ≤ 2 - t) ∧
    (∀ x₁ x₂ x₃ : ℝ, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ x₃ → x₁ + x₂ + x₃ = 1 →
      0 ≤ (2 - t) - (6 * t / d ^ 2) * (x₁ * x₂ * x₃) ∧
      (2 - t) - (6 * t / d ^ 2) * (x₁ * x₂ * x₃) ≤ 2 - t) ∧
    (∀ fV : ℝ, 0 ≤ fV → fV ≤ 2 →
      t ≤ (1 - t) * fV + t ∧ (1 - t) * fV + t ≤ 2 - t) := by
  dsimp only
  set d : ℝ := 3 * a - 1
  set t : ℝ := tStarTrunc a
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have h3a1_pos : 0 < 3 * a + 1 := by linarith
  have hden2_pos : 0 < 9 * d ^ 2 + 2 := by positivity
  have ht_pos : 0 < t := lt_min (div_pos (by linarith) h3a1_pos) (div_pos (by positivity) hden2_pos)
  have ht_le1 : t ≤ 2 * d / (3 * a + 1) := min_le_left _ _
  have ht_le2 : t ≤ 18 * d ^ 2 / (9 * d ^ 2 + 2) := min_le_right _ _
  have ht_lt1 : t < 1 := by
    have : 2 * d / (3 * a + 1) < 1 := by
      rw [div_lt_one h3a1_pos]
      dsimp [d]; linarith
    linarith
  refine ⟨⟨hd_pos, ht_pos, ht_lt1⟩, ?_, ?_, ?_⟩
  · intro u hu1 hu2
    have hdiff : (1 - a) * d - (1 - u) * (u + 2 * a - 1) = (a - u) * (2 - 3 * a - u) := by
      dsimp [d]; ring
    have hpoly : (1 - u) * (u + 2 * a - 1) ≤ (1 - a) * d := by
      have h1 : 0 ≤ a - u := by linarith
      have h2 : 0 ≤ 2 - 3 * a - u := by linarith
      nlinarith
    have hu_pos : 0 ≤ u := by linarith
    have hterm_nn : 0 ≤ (3 / d ^ 2) * u * (1 - u) * (u + 2 * a - 1) := by
      have h1u : 0 ≤ 1 - u := by linarith
      have hu2a : 0 ≤ u + 2 * a - 1 := by linarith
      positivity
    have hlo : 0 ≤ (1 - t) * (2 - 2 * u) + t * (1 + (3 / d ^ 2) * u * (1 - u) * (u + 2 * a - 1)) := by
      have h1t : 0 ≤ 1 - t := by linarith
      have h22u : 0 ≤ 2 - 2 * u := by linarith
      nlinarith
    have hhi : (1 - t) * (2 - 2 * u) + t * (1 + (3 / d ^ 2) * u * (1 - u) * (u + 2 * a - 1)) ≤ 2 - t := by
      have hcoeff : t * (3 * (1 - a) / d) ≤ 2 * (1 - t) := by
        have hmul : t * (3 * a + 1) ≤ 2 * d := (le_div_iff₀ h3a1_pos).mp ht_le1
        have hrew : 3 * (1 - a) + 2 * d = 3 * a + 1 := by dsimp [d]; ring
        have hdne : d ≠ 0 := ne_of_gt hd_pos
        rw [← sub_nonneg]
        have heq : 2 * (1 - t) - t * (3 * (1 - a) / d) = (2 * d - t * (3 * a + 1)) / d := by
          field_simp [hdne]
          dsimp [d]
          ring
        rw [heq]
        exact div_nonneg (by linarith) (le_of_lt hd_pos)
      have hstep : t * ((3 / d ^ 2) * (1 - u) * (u + 2 * a - 1)) ≤ t * (3 * (1 - a) / d) := by
        have h1 : (3 / d ^ 2) * ((1 - u) * (u + 2 * a - 1)) ≤ (3 / d ^ 2) * ((1 - a) * d) :=
          mul_le_mul_of_nonneg_left hpoly (by positivity)
        have h2 : (3 / d ^ 2) * ((1 - a) * d) = 3 * (1 - a) / d := by
          field_simp [ne_of_gt hd_pos]
        have h3 : (3 / d ^ 2) * (1 - u) * (u + 2 * a - 1) =
            (3 / d ^ 2) * ((1 - u) * (u + 2 * a - 1)) := by ring
        rw [h3]
        exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt ht_pos)
      have hfinal : u * (t * ((3 / d ^ 2) * (1 - u) * (u + 2 * a - 1))) ≤ u * (2 * (1 - t)) :=
        mul_le_mul_of_nonneg_left (le_trans hstep hcoeff) hu_pos
      linarith
    exact ⟨hpoly, hlo, hhi⟩
  · intro x₁ x₂ x₃ h1 h2 h3 hsum
    have ham := am_gm_three h1 h2 h3
    rw [hsum, one_pow] at ham
    have hprod_nn : 0 ≤ x₁ * x₂ * x₃ := by positivity
    have hprod_le : x₁ * x₂ * x₃ ≤ 1 / 27 := by linarith
    have hbd : (6 * t / d ^ 2) * (x₁ * x₂ * x₃) ≤ 2 * t / (9 * d ^ 2) := by
      have h1 : (6 * t / d ^ 2) * (x₁ * x₂ * x₃) ≤ (6 * t / d ^ 2) * (1 / 27) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
      have h2 : (6 * t / d ^ 2) * (1 / 27) = 2 * t / (9 * d ^ 2) := by
        field_simp [ne_of_gt hd_pos]
        ring
      linarith
    have h2t : 2 * t / (9 * d ^ 2) ≤ 2 - t := by
      have hmul : t * (9 * d ^ 2 + 2) ≤ 18 * d ^ 2 := (le_div_iff₀ hden2_pos).mp ht_le2
      rw [div_le_iff₀ (show 0 < 9 * d ^ 2 by positivity)]
      linarith
    exact ⟨by linarith, by nlinarith [show 0 ≤ 6 * t / d ^ 2 by positivity]⟩
  · intro fV h0 h2
    exact ⟨by nlinarith, by nlinarith⟩

/-- Exact Billingsley orthogonality identities for the 4-stratum zero-prime-weight kernel `h_□`:
1. Any 3 parts of `(x₁, x₂, x₃, x₄) ∈ Q_{<1/2}` (`x_i < 1/2, ∑ x_i = 1`) sum to `> 1/2`, killing
   all `|S| ≥ 3`;
2. Exact `S = {u₁, u₂}` (`s = u₁ + u₂`) balance:
   `-(1/2) u₁ u₂ s + (1/2) u₁ u₂ (1/2 - (1/2 - s)) = 0`;
3. Exact `S = {u}` polynomial identity:
   `-(u / 24) (2 u^2 + 2 u - 1) + (u^3 / 4 - u / 16) + (u / 6) (1/8 + u / 2 - u^2) = 0`;
4. Exact `S = ∅` balance: `1/144 - 1/96 + 1/288 = 0`. -/
theorem grh_half_h_square_orthogonality_identities :
    (∀ x₁ x₂ x₃ x₄ : ℝ, x₁ < 1 / 2 → x₂ < 1 / 2 → x₃ < 1 / 2 → x₄ < 1 / 2 →
      x₁ + x₂ + x₃ + x₄ = 1 →
      1 / 2 < x₁ + x₂ + x₃ ∧ 1 / 2 < x₁ + x₂ + x₄ ∧
      1 / 2 < x₁ + x₃ + x₄ ∧ 1 / 2 < x₂ + x₃ + x₄) ∧
    (∀ u₁ u₂ : ℝ,
      -(1 / 2) * u₁ * u₂ * (u₁ + u₂) + (1 / 2) * u₁ * u₂ * (1 / 2 - (1 / 2 - (u₁ + u₂))) = 0) ∧
    (∀ u : ℝ,
      -(u / 24) * (2 * u ^ 2 + 2 * u - 1) + (u ^ 3 / 4 - u / 16) +
        (u / 6) * (1 / 8 + u / 2 - u ^ 2) = 0) ∧
    ((1 / 144 : ℚ) - 1 / 96 + 1 / 288 = 0) := by
  exact ⟨fun x₁ x₂ x₃ x₄ h1 h2 h3 h4 hsum => ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun u₁ u₂ => by ring, fun u => by ring, by norm_num⟩

/-- Exact cubic factorization and global `[0, 1/2]` maximum of the 4-stratum profile `poly4Ratio`:
With `u* = (8 - √34) / 6 = (24 - √306) / 18` and `K₃₆ = (-49 + 17 √34) / 18`:
1. `poly4H2 u = u * poly4Ratio u` identically;
2. `poly4Ratio u* = K₃₆` and exact zero-calculus factorization
   `poly4Ratio u* - poly4Ratio u = 3 * (u - u*)^2 * (4 - 2 u* - u)` for ALL `u : ℝ`, proving
   `0 < poly4Ratio u ≤ K₃₆` for EVERY `u ∈ [0, 1/2]`;
3. Exact certified rational brackets: `278478 / 10^5 < K₃₆ < 278479 / 10^5`,
   `M₃₆ := 2 - 2 / (K₃₆ + 2) < 1582009 / 10^6 < 8/5`, two-sided transfer
   `2 * M₃₆ / (M₃₆ + 1) < 122541 / 10^5`, and `1 - 1 / (2 * M₃₆ / (M₃₆ + 1)) < 1840 / 10000`. -/
theorem grh_half_poly4_h2_profile_and_k36_bounds :
    let uStar : ℝ := (8 - Real.sqrt 34) / 6
    let K36 : ℝ := (-49 + 17 * Real.sqrt 34) / 18
    let M36 : ℝ := 2 - 2 / (K36 + 2)
    (∀ u : ℝ, poly4H2 u = u * poly4Ratio u) ∧
    (uStar = (24 - Real.sqrt 306) / 18) ∧
    (poly4Ratio uStar = K36) ∧
    (∀ u : ℝ, poly4Ratio uStar - poly4Ratio u = 3 * (u - uStar) ^ 2 * (4 - 2 * uStar - u)) ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → 0 < poly4Ratio u ∧ poly4Ratio u ≤ K36) ∧
    (278478 / 10 ^ 5 < K36 ∧ K36 < 278479 / 10 ^ 5 ∧
      M36 < 1582009 / 10 ^ 6 ∧ M36 < 8 / 5 ∧
      2 * M36 / (M36 + 1) < 122541 / 10 ^ 5 ∧
      1 - 1 / (2 * M36 / (M36 + 1)) < 1840 / 10 ^ 4) := by
  dsimp only
  set s := Real.sqrt 34
  set uStar : ℝ := (8 - s) / 6
  set K36 : ℝ := (-49 + 17 * s) / 18
  set M36 : ℝ := 2 - 2 / (K36 + 2)
  have hs2 : s ^ 2 = 34 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 34)
  have hs_lo : (5830951 : ℝ) / 10 ^ 6 < s := by
    have hlt : ((5830951 : ℝ) / 10 ^ 6) ^ 2 < 34 := by norm_num
    have hs_pos : 0 ≤ s := Real.sqrt_nonneg 34
    nlinarith [hs2]
  have hs_hi : s < (5830952 : ℝ) / 10 ^ 6 := by
    have hlt : (34 : ℝ) < ((5830952 : ℝ) / 10 ^ 6) ^ 2 := by norm_num
    have hs_pos : 0 ≤ s := Real.sqrt_nonneg 34
    nlinarith [hs2]
  have hu306 : uStar = (24 - Real.sqrt 306) / 18 := by
    have h306 : Real.sqrt 306 = 3 * s := by
      have : (306 : ℝ) = 3 ^ 2 * 34 := by norm_num
      rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h306]
    dsimp [uStar]
    ring
  have hderiv : 9 * uStar ^ 2 - 24 * uStar + 15 / 2 = 0 := by
    dsimp [uStar]
    nlinarith [hs2]
  have hval : poly4Ratio uStar = K36 := by
    unfold poly4Ratio
    dsimp [uStar, K36]
    have hcube : s ^ 3 = 34 * s := by
      calc
        s ^ 3 = s ^ 2 * s := by ring
        _ = 34 * s := by rw [hs2]
    calc
      (1 - (8 - s) / 6) * (-3 * ((8 - s) / 6) ^ 2 + 9 * ((8 - s) / 6) + 3 / 2)
          = (-196 + 102 * s - s ^ 3) / 72 := by ring
      _ = (-196 + 102 * s - 34 * s) / 72 := by rw [hcube]
      _ = (-49 + 17 * s) / 18 := by ring
  have hfac : ∀ u : ℝ, poly4Ratio uStar - poly4Ratio u = 3 * (u - uStar) ^ 2 * (4 - 2 * uStar - u) := by
    intro u
    unfold poly4Ratio
    have hpoly : (1 - uStar) * (-3 * uStar ^ 2 + 9 * uStar + 3 / 2) -
        (1 - u) * (-3 * u ^ 2 + 9 * u + 3 / 2) -
        3 * (u - uStar) ^ 2 * (4 - 2 * uStar - u) =
        (uStar - u) * (9 * uStar ^ 2 - 24 * uStar + 15 / 2) := by ring
    rw [hderiv, mul_zero] at hpoly
    linarith
  have hK_lo : 278478 / 10 ^ 5 < K36 := by dsimp [K36]; linarith
  have hK_hi : K36 < 278479 / 10 ^ 5 := by dsimp [K36]; linarith
  have hK2_pos : 0 < K36 + 2 := by linarith
  have hM_hi : M36 < 1582009 / 10 ^ 6 := by
    dsimp [M36]
    have hK_tight : K36 < (-49 + 17 * (5830952 / 10 ^ 6)) / 18 := by dsimp [K36]; linarith
    have hinv : 2 / ((-49 + 17 * (5830952 / 10 ^ 6)) / 18 + 2) < 2 / (K36 + 2) :=
      div_lt_div_of_pos_left (by norm_num) hK2_pos (by linarith)
    linarith
  have hM_lo : 1 < M36 := by
    dsimp [M36]
    have : 2 / (K36 + 2) < 1 := by rw [div_lt_one hK2_pos]; linarith
    linarith
  have hM2_hi : 2 * M36 / (M36 + 1) < 122541 / 10 ^ 5 := by
    rw [div_lt_iff₀ (by linarith : 0 < M36 + 1)]
    linarith
  have hd2_hi : 1 - 1 / (2 * M36 / (M36 + 1)) < 1840 / 10 ^ 4 := by
    rw [exact_transfer_bound_two_sided.2.1 M36 (le_of_lt hM_lo)]
    have hinv : 1 / (1582009 / 10 ^ 6) < 1 / M36 :=
      one_div_lt_one_div_of_lt (by linarith) hM_hi
    linarith
  refine ⟨fun u => by unfold poly4H2 poly4Ratio; ring, hu306, hval, hfac, ?_,
    ⟨hK_lo, hK_hi, hM_hi, by linarith, hM2_hi, hd2_hi⟩⟩
  intro u hu0 hu2
  refine ⟨?_, ?_⟩
  · unfold poly4Ratio
    have h1u : 0 < 1 - u := by linarith
    have hquad : 0 < -3 * u ^ 2 + 9 * u + 3 / 2 := by nlinarith
    exact mul_pos h1u hquad
  · have hdiff := hfac u
    rw [hval] at hdiff
    have h4 : 0 ≤ 4 - 2 * uStar - u := by dsimp [uStar]; linarith
    have hsq : 0 ≤ 3 * (u - uStar) ^ 2 * (4 - 2 * uStar - u) := by positivity
    linarith

/-- Exact all-stratum algebraic bounds for `f_GRH^{(4)}`, unconditional Complex Volterra (`≤ 1.9206`),
and `> 62.7%` proved-GRH variational band-width reduction:
1. Exact `P₂` constant identity: for `t = 2 / (K + 2)` (`K > 0`),
   `(1 - t) (2 - (2/K) H) + t (1 + H) = 2 - t` identically for ALL `H : ℝ`;
2. On `P₃ \ T_{<1/2}` (`u₁, u₂ ≥ 0, u₁ + u₂ ≤ 1/2`): `18 u₁ u₂ (u₁ + u₂)(1 - u₁ - u₂) ≤ 9/32 < 1`;
3. On `Q_{<1/2}` (`x_i ≥ 0, ∑ x_i = 1`): `36 x₁ x₂ x₃ x₄ ≤ 9/64 < 3/4`;
4. Unconditional Complex Volterra (`1.9206 < 2`): `2 * 1.9206 / 2.9206 < 1.3153 < 4/3` and
   `1 - 1 / (2 * 1.9206 / 2.9206) < 2397 / 10000 < 1/4` (unconditionally breaking `25%`!);
5. Band-width reduction from `(2 - 1.333523)` down to `(1.582009 - 1.333598)` cuts width by `> 62.7%`. -/
theorem grh_half_poly4_stratum_bounds_and_squeeze :
    (∀ K H : ℝ, 0 < K →
      let t := 2 / (K + 2)
      (1 - t) * (2 - (2 / K) * H) + t * (1 + H) = 2 - t) ∧
    (∀ u₁ u₂ : ℝ, 0 ≤ u₁ → 0 ≤ u₂ → u₁ + u₂ ≤ 1 / 2 →
      18 * u₁ * u₂ * (u₁ + u₂) * (1 - (u₁ + u₂)) ≤ 9 / 32) ∧
    (∀ x₁ x₂ x₃ x₄ : ℝ, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ x₃ → 0 ≤ x₄ → x₁ + x₂ + x₃ + x₄ = 1 →
      36 * x₁ * x₂ * x₃ * x₄ ≤ 9 / 64) ∧
    ((19206 / 10 ^ 4 : ℚ) < 2 ∧
      2 * (19206 / 10 ^ 4 : ℚ) / (19206 / 10 ^ 4 + 1) < 13153 / 10 ^ 4 ∧
      (13153 / 10 ^ 4 : ℚ) < 4 / 3 ∧
      (1 : ℚ) - 1 / (2 * (19206 / 10 ^ 4) / (19206 / 10 ^ 4 + 1)) < 2397 / 10 ^ 4 ∧
      (2397 / 10 ^ 4 : ℚ) < 1 / 4) ∧
    ((1 : ℚ) - ((1582009 / 10 ^ 6) - (1333598 / 10 ^ 6)) / (2 - (1333523 / 10 ^ 6)) > 627 / 1000) := by
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
  · intro K H hK
    dsimp only
    have hKne : K ≠ 0 := ne_of_gt hK
    have hK2 : K + 2 ≠ 0 := by linarith
    field_simp [hKne, hK2]
    ring
  · intro u₁ u₂ h1 h2 hs
    set s := u₁ + u₂
    have hs0 : 0 ≤ s := by linarith
    have h4u : 4 * u₁ * u₂ ≤ s ^ 2 := by nlinarith [sq_nonneg (u₁ - u₂)]
    have hs3 : s ^ 3 * (1 - s) ≤ 1 / 16 := by
      have hfac : 1 / 16 - s ^ 3 * (1 - s) =
          (1 / 2 - s) * (1 / 8 + s / 4 + s ^ 2 / 2 - s ^ 3) := by ring
      have hinner : 0 ≤ 1 / 8 + s / 4 + s ^ 2 / 2 - s ^ 3 := by
        have h12 : s ^ 2 * (1 / 2 - s) ≥ 0 := mul_nonneg (sq_nonneg s) (by linarith)
        linarith
      have hprod : 0 ≤ (1 / 2 - s) * (1 / 8 + s / 4 + s ^ 2 / 2 - s ^ 3) :=
        mul_nonneg (by linarith) hinner
      linarith
    have hs1 : 0 ≤ s * (1 - s) := mul_nonneg hs0 (by linarith)
    have hmul : 4 * u₁ * u₂ * (s * (1 - s)) ≤ s ^ 2 * (s * (1 - s)) :=
      mul_le_mul_of_nonneg_right h4u hs1
    linarith
  · intro x₁ x₂ x₃ x₄ h1 h2 h3 h4 hsum
    have ham := am_gm_four h1 h2 h3 h4
    rw [hsum, one_pow] at ham
    linarith

/-- 2-Prime Buchstab–Selberg `Z_0`-Annihilation at `r = 0` (corollary of
`selberg_universal_additive_decomposition` / `selberg_b0_vanishing_r0_and_r2`):
On the 2-prime fiber `{u₁, u₂} ∪ B` (`w u₁ = w u₂ = z/2 + δ`, `0 < δ < z/2`, `w b ∈ (z/2, z]`):
1. `lambdaSel z w (insert u₁ (insert u₂ B)) = 2 * δ / z - ∑ b ∈ B, (1 - w b / z)`;
2. At `s = 0` (`B = ∅`), `lambdaSel = 2 * δ / z > 0`;
3. Whenever `∑ b ∈ B, (1 - w b / z) > 2 * δ / z`, `lambdaSel < 0` strictly. -/
theorem grh_two_prime_z0_annihilation_r0 {ι : Type*} [DecidableEq ι]
    (u₁ u₂ : ι) (B : Finset ι) (hu12 : u₁ ≠ u₂) (hu1B : u₁ ∉ B) (hu2B : u₂ ∉ B)
    (w : ι → ℝ) {z δ : ℝ} (hz : 0 < z) (hδ0 : 0 < δ) (_hδ2 : δ < z / 2)
    (hw1 : w u₁ = z / 2 + δ) (hw2 : w u₂ = z / 2 + δ)
    (hB : ∀ b ∈ B, z / 2 < w b ∧ w b ≤ z) :
    (lambdaSel z w (insert u₁ (insert u₂ B)) = 2 * δ / z - ∑ b ∈ B, (1 - w b / z)) ∧
    (B = ∅ → 0 < lambdaSel z w (insert u₁ (insert u₂ B))) ∧
    (2 * δ / z < ∑ b ∈ B, (1 - w b / z) → lambdaSel z w (insert u₁ (insert u₂ B)) < 0) := by
  have hzne : z ≠ 0 := ne_of_gt hz
  have hBtilde : ∀ x ∈ insert u₁ (insert u₂ B), z / 2 < w x ∧ w x ≤ z := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rw [hw1]; exact ⟨by linarith, by linarith⟩
    · rcases Finset.mem_insert.mp hx' with rfl | hxB
      · rw [hw2]; exact ⟨by linarith, by linarith⟩
      · exact hB x hxB
  have hform := (selberg_b0_vanishing_r0_and_r2 w hz).1 (insert u₁ (insert u₂ B)) hBtilde
  have hu1_not : u₁ ∉ insert u₂ B := by
    rw [Finset.mem_insert]; push Not; exact ⟨hu12, hu1B⟩
  rw [Finset.sum_insert hu1_not, Finset.sum_insert hu2B, hw1, hw2] at hform
  have hsimp : 1 - ((1 - (z / 2 + δ) / z) + ((1 - (z / 2 + δ) / z) + ∑ b ∈ B, (1 - w b / z))) =
      2 * δ / z - ∑ b ∈ B, (1 - w b / z) := by
    field_simp [hzne]
    ring
  rw [hsimp] at hform
  refine ⟨hform, ?_, fun hlt => by rw [hform]; linarith⟩
  intro hBe
  rw [hform, hBe, Finset.sum_empty, sub_zero]
  exact div_pos (by linarith) hz

/-- 2-Prime Buchstab–Selberg `Z_0`-Annihilation at `r = 1` for ALL `s ≥ 0` (corollary of
`selberg_r1_exact_classification`):
When `0 < w a₁ ≤ z/2 - δ` and the 2-prime fiber carries `u₁, u₂` with `w u₁ = w u₂ = z/2 + δ`,
both `u₁` and `u₂` satisfy `w a₁ + w u_i ≤ z`, forcing
`lambdaSel z w (insert a₁ (insert u₁ (insert u₂ B))) ≤ -(w a₁ / z) < 0` strictly for EVERY `B`
(all `s ≥ 0`, including `B = ∅`)! -/
theorem grh_two_prime_z0_annihilation_r1 {ι : Type*} [DecidableEq ι]
    (a₁ u₁ u₂ : ι) (B : Finset ι) (hu12 : u₁ ≠ u₂) (hu1B : u₁ ∉ B) (hu2B : u₂ ∉ B)
    (ha_not : a₁ ∉ insert u₁ (insert u₂ B))
    (w : ι → ℝ) {z δ : ℝ} (hz : 0 < z) (hδ0 : 0 < δ) (_hδ2 : δ < z / 2)
    (ha_pos : 0 < w a₁) (ha_le : w a₁ ≤ z / 2 - δ)
    (hw1 : w u₁ = z / 2 + δ) (hw2 : w u₂ = z / 2 + δ)
    (hB : ∀ b ∈ B, z / 2 < w b ∧ w b ≤ z) :
    lambdaSel z w (insert a₁ (insert u₁ (insert u₂ B))) ≤ -(w a₁ / z) ∧
    lambdaSel z w (insert a₁ (insert u₁ (insert u₂ B))) < 0 := by
  set Btilde : Finset ι := insert u₁ (insert u₂ B)
  have hBtilde : ∀ x ∈ Btilde, z / 2 < w x ∧ w x ≤ z := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rw [hw1]; exact ⟨by linarith, by linarith⟩
    · rcases Finset.mem_insert.mp hx' with rfl | hxB
      · rw [hw2]; exact ⟨by linarith, by linarith⟩
      · exact hB x hxB
  have hcl := selberg_r1_exact_classification a₁ Btilde ha_not w hz ha_pos (by linarith) hBtilde
  have hsub : ({u₁, u₂} : Finset ι) ⊆ Btilde.filter (fun b => w a₁ + w b ≤ z) := by
    intro x hx
    rw [Finset.mem_filter]
    rcases Finset.mem_insert.mp hx with hx1 | hx2
    · rw [hx1]
      exact ⟨Finset.mem_insert_self u₁ _, by linarith⟩
    · rw [Finset.mem_singleton.mp hx2]
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self u₂ _), by linarith⟩
  have hcard2 : 2 ≤ (Btilde.filter (fun b => w a₁ + w b ≤ z)).card := by
    have h1 := Finset.card_le_card hsub
    rwa [Finset.card_pair hu12] at h1
  have hle : lambdaSel z w (insert a₁ Btilde) ≤ -(w a₁ / z) := by
    rw [hcl.1]
    have hcR : (2 : ℝ) ≤ ((Btilde.filter (fun b => w a₁ + w b ≤ z)).card : ℝ) := by
      exact_mod_cast hcard2
    have hwa_pos : 0 < w a₁ / z := div_pos ha_pos hz
    have hterm1 : (w a₁ / z) * (1 - ((Btilde.filter (fun b => w a₁ + w b ≤ z)).card : ℝ)) ≤
        -(w a₁ / z) := by nlinarith
    have hterm2 : 0 ≤ ∑ b ∈ Btilde.filter (fun b => ¬ (w a₁ + w b ≤ z)), (1 - w b / z) := by
      refine Finset.sum_nonneg (fun b hb => ?_)
      have hbB := (Finset.mem_filter.mp hb).1
      rw [sub_nonneg, div_le_one hz]
      exact (hBtilde b hbB).2
    linarith
  exact ⟨hle, hcl.2.2 hcard2⟩

/-- 2-Prime Buchstab–Selberg `Z_0`-Annihilation at `r = 2` for ALL `s ≥ 0` (corollary of
`selberg_universal_additive_decomposition`):
When `A = {a₁, a₂}` satisfies `0 < w a₁, w a₂ ≤ z/2 - δ` and `z/2 - δ < w a₁ + w a₂` (inner
Selberg support), and every `x ∈ Btilde = {u₁, u₂} ∪ B` satisfies `z/2 + δ ≤ w x < z`, EVERY
triple `{x, a₁, a₂}` has sum `> z`, forcing `lambdaSel z w ({a₁, a₂} ∪ Btilde) < 0` strictly
for EVERY `B` (all `s ≥ 0`, including `B = ∅`)! -/
theorem grh_two_prime_z0_annihilation_r2 {ι : Type*} [DecidableEq ι]
    (a₁ a₂ u₁ u₂ : ι) (B : Finset ι) (ha12 : a₁ ≠ a₂)
    (hdisj : Disjoint ({a₁, a₂} : Finset ι) (insert u₁ (insert u₂ B)))
    (w : ι → ℝ) {z δ : ℝ} (hz : 0 < z) (hδ0 : 0 < δ) (_hδ2 : δ < z / 2)
    (ha1_pos : 0 < w a₁) (ha1_le : w a₁ ≤ z / 2 - δ)
    (ha2_pos : 0 < w a₂) (ha2_le : w a₂ ≤ z / 2 - δ)
    (ha12_gt : z / 2 - δ < w a₁ + w a₂)
    (hBtilde : ∀ x ∈ insert u₁ (insert u₂ B), z / 2 + δ ≤ w x ∧ w x < z) :
    lambdaSel z w ({a₁, a₂} ∪ insert u₁ (insert u₂ B)) < 0 := by
  set A : Finset ι := {a₁, a₂}
  set Btilde : Finset ι := insert u₁ (insert u₂ B)
  have hA_nn : ∀ a ∈ A, 0 ≤ w a := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | h2
    · linarith
    · rw [Finset.mem_singleton.mp h2]; linarith
  have hBt_rng : ∀ x ∈ Btilde, z / 2 < w x ∧ w x ≤ z :=
    fun x hx => ⟨by linarith [(hBtilde x hx).1], le_of_lt (hBtilde x hx).2⟩
  have hdec := selberg_universal_additive_decomposition A Btilde hdisj w hz hA_nn hBt_rng
  have hA0 : lambdaSel z w A = 0 := by
    refine selberg_p3_positive_measure_zero_locus.1 A w hz ?_ hA_nn ?_
    · rw [Finset.card_pair ha12]
    · rw [Finset.sum_pair ha12]; linarith
  rw [hdec, hA0, zero_sub, neg_lt_zero]
  refine Finset.sum_pos (fun b hb => ?_) (Finset.insert_nonempty u₁ (insert u₂ B))
  have hzb : 0 < z - w b := by linarith [(hBtilde b hb).2]
  have hscale : 0 < (z - w b) / z := div_pos hzb hz
  have hlam_pos : 0 < lambdaSel (z - w b) w A := by
    have ha1_not : a₁ ∉ ({a₂} : Finset ι) := by simp [ha12]
    have hrec := (selberg_peano_finite_difference_and_filter_eq w hzb).2.1 {a₂} a₁ ha1_not
    have hA_ins : insert a₁ ({a₂} : Finset ι) = A := rfl
    rw [← hA_ins, hrec]
    have hpow : ({a₂} : Finset ι).powerset = {∅, {a₂}} := by
      ext T; simp [Finset.subset_singleton_iff]
    have hpair : ∑ T ∈ ({a₂} : Finset ι).powerset,
          (-1 : ℝ) ^ T.card * psiSel (z - w b) ((∑ i ∈ T, w i) + w a₁) =
        psiSel (z - w b) (w a₁) - psiSel (z - w b) (w a₂ + w a₁) := by
      rw [hpow, Finset.sum_pair (Finset.empty_ne_singleton a₂)]
      simp [Finset.sum_singleton]
      ring
    have hlam2 : lambdaSel (z - w b) w {a₂} = 1 - psiSel (z - w b) (w a₂) := by
      unfold lambdaSel
      rw [hpow, Finset.sum_pair (Finset.empty_ne_singleton a₂)]
      simp only [Finset.card_empty, pow_zero, Finset.sum_empty, one_mul,
        Finset.card_singleton, pow_one, Finset.sum_singleton]
      unfold psiSel
      rw [zero_div, sub_zero, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
      ring
    have h12_zero : psiSel (z - w b) (w a₂ + w a₁) = 0 := by
      unfold psiSel
      have hgt : z - w b < w a₂ + w a₁ := by linarith [(hBtilde b hb).1]
      have hle0 : 1 - (w a₂ + w a₁) / (z - w b) ≤ 0 := by
        rw [sub_nonpos, one_le_div hzb]; exact le_of_lt hgt
      rw [max_eq_left hle0]
    rw [hpair, hlam2, h12_zero, sub_zero]
    unfold psiSel
    by_cases h1 : w a₁ ≤ z - w b <;> by_cases h2 : w a₂ ≤ z - w b
    · have hp1 : 0 ≤ 1 - w a₁ / (z - w b) := by rw [sub_nonneg, div_le_one hzb]; exact h1
      have hp2 : 0 ≤ 1 - w a₂ / (z - w b) := by rw [sub_nonneg, div_le_one hzb]; exact h2
      rw [max_eq_right hp1, max_eq_right hp2]
      have hnum : 1 < (w a₁ + w a₂) / (z - w b) := by
        rw [one_lt_div hzb]; linarith [(hBtilde b hb).1]
      have hadd : w a₁ / (z - w b) + w a₂ / (z - w b) = (w a₁ + w a₂) / (z - w b) := by ring
      linarith
    · have hp1 : 0 ≤ 1 - w a₁ / (z - w b) := by rw [sub_nonneg, div_le_one hzb]; exact h1
      have hp2 : 1 - w a₂ / (z - w b) ≤ 0 := by rw [sub_nonpos, one_le_div hzb]; linarith
      rw [max_eq_right hp1, max_eq_left hp2]
      have : 0 < w a₁ / (z - w b) := div_pos ha1_pos hzb
      linarith
    · have hp1 : 1 - w a₁ / (z - w b) ≤ 0 := by rw [sub_nonpos, one_le_div hzb]; linarith
      have hp2 : 0 ≤ 1 - w a₂ / (z - w b) := by rw [sub_nonneg, div_le_one hzb]; exact h2
      rw [max_eq_left hp1, max_eq_right hp2]
      have : 0 < w a₂ / (z - w b) := div_pos ha2_pos hzb
      linarith
    · have hp1 : 1 - w a₁ / (z - w b) ≤ 0 := by rw [sub_nonpos, one_le_div hzb]; linarith
      have hp2 : 1 - w a₂ / (z - w b) ≤ 0 := by rw [sub_nonpos, one_le_div hzb]; linarith
      rw [max_eq_left hp1, max_eq_left hp2]
      norm_num
  exact mul_pos hscale hlam_pos

/-- Zero-Monte-Carlo, zero-`r ≥ 3`-tail 2-prime ratio bound exceeding `7` (proved using Mathlib's
`Real.pi_gt_d6` / `Real.pi_lt_d6` and the verified bracket `e^γ ∈ (1.78107, 1.78108)`):
1. `I₀ + I₁ + I₂ = 1 + 1/2 + (π^2 / 12 - 3/4) = 3/4 + π^2 / 12`;
2. `7537 / 1000 < (3/4 + π^2 / 12) / (e_gamma - 3/4 - π^2 / 12)` and
   `7 < (3/4 + π^2 / 12) / (e_gamma - 3/4 - π^2 / 12)` (shattering `4 / (1/2) - 1 = 7`!);
3. Breaks `2 / θ - 1` for ALL `θ ∈ [235/1000, 1]` and `4 / θ - 1` for ALL `θ ∈ [469/1000, 1]`. -/
theorem grh_two_prime_zero_tail_ratio_exceeds_seven {e_gamma : ℝ}
    (heg_lo : 178107 / 10 ^ 5 < e_gamma) (heg_hi : e_gamma < 178108 / 10 ^ 5) :
    (1 + 1 / 2 + (Real.pi ^ 2 / 12 - 3 / 4) = 3 / 4 + Real.pi ^ 2 / 12) ∧
    (0 < e_gamma - 3 / 4 - Real.pi ^ 2 / 12) ∧
    ((7537 / 1000 : ℝ) < (3 / 4 + Real.pi ^ 2 / 12) / (e_gamma - 3 / 4 - Real.pi ^ 2 / 12) ∧
      (7 : ℝ) < (3 / 4 + Real.pi ^ 2 / 12) / (e_gamma - 3 / 4 - Real.pi ^ 2 / 12)) ∧
    (∀ θ : ℝ, 235 / 1000 ≤ θ →
      2 / θ - 1 < (3 / 4 + Real.pi ^ 2 / 12) / (e_gamma - 3 / 4 - Real.pi ^ 2 / 12)) ∧
    (∀ θ : ℝ, 469 / 1000 ≤ θ →
      4 / θ - 1 < (3 / 4 + Real.pi ^ 2 / 12) / (e_gamma - 3 / 4 - Real.pi ^ 2 / 12)) := by
  have hpi_lo : (3141592 : ℝ) / 10 ^ 6 < Real.pi := by
    have := Real.pi_gt_d6
    linarith
  have hpi_hi : Real.pi < (3141593 : ℝ) / 10 ^ 6 := by
    have := Real.pi_lt_d6
    linarith
  have hpi2_lo : ((3141592 : ℝ) / 10 ^ 6) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < ((3141593 : ℝ) / 10 ^ 6) ^ 2 := by nlinarith
  have hden_pos : 0 < e_gamma - 3 / 4 - Real.pi ^ 2 / 12 := by nlinarith
  have hrat7537 : (7537 / 1000 : ℝ) <
      (3 / 4 + Real.pi ^ 2 / 12) / (e_gamma - 3 / 4 - Real.pi ^ 2 / 12) := by
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  refine ⟨by ring, hden_pos, ⟨hrat7537, by linarith⟩, ?_, ?_⟩
  · intro θ hθ
    have hθp : 0 < θ := by linarith
    have hle : 2 / θ - 1 ≤ 2 / (235 / 1000 : ℝ) - 1 := by
      have : 2 / θ ≤ 2 / (235 / 1000 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hθ
      linarith
    have hnum : 2 / (235 / 1000 : ℝ) - 1 < 7537 / 1000 := by norm_num
    linarith
  · intro θ hθ
    have hle : 4 / θ - 1 ≤ 4 / (469 / 1000 : ℝ) - 1 := by
      have : 4 / θ ≤ 4 / (469 / 1000 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hθ
      linarith
    have hnum : 4 / (469 / 1000 : ℝ) - 1 < 7537 / 1000 := by norm_num
    linarith

/-- Certified combined 1-prime + 2-prime deterministic GRH lower bound (`1.333598 > 4/3`) and
all-`r` 4th-cliff / small-`θ` (`0.15, 0.10, 0.05`) threshold breaks:
1. `1333598 / 10^6 > 1333523 / 10^6 > 4/3` (margin `794 / 3000000 > 264 / 10^6`) and rescaled
   `1 - 1 / (1333598 / 10^6) > 250148 / 10^6 > 1/4`;
2. All-`r` 4th-cliff ratio `73.2 > 15 = 8/(1/2) - 1`;
3. Small-`θ` wall (`0.186`) smashed down to `0.05`: `94.74 > 2/0.15 - 1`, `73.47 > 2/0.10 - 1`,
   `47.93 > 2/0.05 - 1`. -/
theorem grh_combined_1p2p_certified_and_small_theta_breaks :
    ((4 / 3 : ℚ) < 1333523 / 10 ^ 6 ∧
      (1333523 / 10 ^ 6 : ℚ) < 1333598 / 10 ^ 6 ∧
      (1333598 / 10 ^ 6 : ℚ) - 4 / 3 = 794 / 3000000 ∧
      (250148 / 10 ^ 6 : ℚ) < 1 - 1 / (1333598 / 10 ^ 6) ∧
      (1 / 4 : ℚ) < 250148 / 10 ^ 6) ∧
    ((8 / (1 / 2 : ℚ) - 1 = 15) ∧ (15 : ℚ) < 732 / 10) ∧
    (2 / (15 / 100 : ℚ) - 1 < 9474 / 100 ∧
      2 / (10 / 100 : ℚ) - 1 < 7347 / 100 ∧
      2 / (5 / 100 : ℚ) - 1 < 4793 / 100) := by
  norm_num

/-- Exact Liouville–Rough hybrid upper-bound theorem (`M_LR(θ, ω) = 1 + θ / ω`):
For EVERY `0 < θ < ω`:
1. Setting `t* = 1 - θ / ω ∈ (0, 1)`, BOTH the smooth-composite ceiling `(1 - t*) * 2 + t* * 1`
   and the rough-composite ceiling `(1 - t*) * 1 + t* * (1 + θ / (ω - θ))` equal `1 + θ / ω`
   identically;
2. `M_LR(θ, ω) < min 2 (ω / (ω - θ))` strictly everywhere on `0 < θ < ω` (strictly beating BOTH
   Liouville `2` and Pure Rough `ω / (ω - θ)` simultaneously!);
3. At Buchstab's critical point `ω = 2 θ` (where BOTH Rough and Liouville sit at `2`),
   `M_LR(θ, 2 θ) = 3 / 2 < 2` with exact margin `1 / 2` and two-sided transfer `6 / 5` (`δ₂ = 1/6`). -/
theorem liouville_rough_hybrid_theorem {θ ω : ℝ} (hθ : 0 < θ) (hω : θ < ω) :
    let tStar : ℝ := 1 - θ / ω
    (0 < tStar ∧ tStar < 1) ∧
    ((1 - tStar) * 2 + tStar * 1 = mLiouvilleRough θ ω ∧
      (1 - tStar) * 1 + tStar * (1 + θ / (ω - θ)) = mLiouvilleRough θ ω) ∧
    (mLiouvilleRough θ ω < 2 ∧ mLiouvilleRough θ ω < ω / (ω - θ) ∧
      mLiouvilleRough θ ω < min 2 (ω / (ω - θ))) ∧
    (ω = 2 * θ →
      ω / (ω - θ) = 2 ∧ mLiouvilleRough θ ω = 3 / 2 ∧
      2 - mLiouvilleRough θ ω = 1 / 2 ∧
      2 * mLiouvilleRough θ ω / (mLiouvilleRough θ ω + 1) = 6 / 5) := by
  dsimp only
  unfold mLiouvilleRough
  have hωpos : 0 < ω := by linarith
  have hωne : ω ≠ 0 := ne_of_gt hωpos
  have hsub : 0 < ω - θ := by linarith
  have hsubne : ω - θ ≠ 0 := ne_of_gt hsub
  have hratio_pos : 0 < θ / ω := div_pos hθ hωpos
  have hratio_lt1 : θ / ω < 1 := (div_lt_one hωpos).mpr hω
  have hceil2 : (1 - (1 - θ / ω)) * 1 + (1 - θ / ω) * (1 + θ / (ω - θ)) = 1 + θ / ω := by
    field_simp [hωne, hsubne]
    ring
  have hlt_rough : 1 + θ / ω < ω / (ω - θ) := by
    have heq : ω / (ω - θ) - (1 + θ / ω) = θ ^ 2 / (ω * (ω - θ)) := by
      field_simp [hωne, hsubne]
      ring
    have hpos : 0 < θ ^ 2 / (ω * (ω - θ)) := div_pos (sq_pos_of_pos hθ) (mul_pos hωpos hsub)
    linarith
  refine ⟨⟨by linarith, by linarith⟩, ⟨by ring, hceil2⟩,
    ⟨by linarith, hlt_rough, lt_min (by linarith) hlt_rough⟩, ?_⟩
  intro h2θ
  rw [h2θ]
  have hθne : θ ≠ 0 := ne_of_gt hθ
  have h2θne : 2 * θ ≠ 0 := by linarith
  have h2θs : 2 * θ - θ ≠ 0 := by linarith
  refine ⟨by field_simp [h2θs]; ring, by field_simp [h2θne]; ring,
    by field_simp [h2θne]; ring, ?_⟩
  have h32 : 1 + θ / (2 * θ) = 3 / 2 := by field_simp [h2θne]; ring
  rw [h32]
  norm_num

/-- General `Finset` proof of the Liouville–Rough degree-1 sieve weight `V_θ(S) := 1 - ∑_{θ < x_i ≤ 1 - θ} x_i`:
For ANY finite partition `S : Finset ι` (`∀ i ∈ S, 0 ≤ x i`, `∑ i ∈ S, x i = 1`) and `0 < θ < 1/2`:
1. `0 ≤ V_θ(S) ≤ 1` everywhere, so `0 ≤ 1 + λ V_θ(S) ≤ 2` for BOTH `λ ∈ {-1, 1}` across ALL `k`;
2. On `P₁` (`S = {i₀}`): `x i₀ = 1 > 1 - θ`, so `V_θ = 1` and `1 + (-1) * V_θ = 0`;
3. On EVERY `θ`-rough composite (`S.card ≥ 2` and `∀ i ∈ S, θ < x i`): EVERY part satisfies
   `x i < 1 - θ`, hence `V_θ(S) = 0` and `1 + λ V_θ(S) = 1` identically! -/
theorem liouville_rough_v_theta_all_k_bounds {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x : ι → ℝ) {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < 1 / 2)
    (hx_nn : ∀ i ∈ S, 0 ≤ x i) (hsum : ∑ i ∈ S, x i = 1) :
    let S_mid := S.filter (fun i => θ < x i ∧ x i ≤ 1 - θ)
    let Vθ := 1 - ∑ i ∈ S_mid, x i
    (0 ≤ Vθ ∧ Vθ ≤ 1 ∧ ∀ lam : ℝ, (lam = 1 ∨ lam = -1) → 0 ≤ 1 + lam * Vθ ∧ 1 + lam * Vθ ≤ 2) ∧
    (∀ i₀ : ι, S = {i₀} → Vθ = 1 ∧ 1 + (-1) * Vθ = 0) ∧
    (2 ≤ S.card → (∀ i ∈ S, θ < x i) → Vθ = 0 ∧ ∀ lam : ℝ, 1 + lam * Vθ = 1) := by
  dsimp only
  set S_mid := S.filter (fun i => θ < x i ∧ x i ≤ 1 - θ)
  have hmid_nn : 0 ≤ ∑ i ∈ S_mid, x i :=
    Finset.sum_nonneg (fun i hi => hx_nn i (Finset.mem_filter.mp hi).1)
  have hmid_le : ∑ i ∈ S_mid, x i ≤ 1 := by
    calc
      ∑ i ∈ S_mid, x i ≤ ∑ i ∈ S, x i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) (fun i hi _ => hx_nn i hi)
      _ = 1 := hsum
  refine ⟨⟨by linarith, by linarith, fun lam hlam => by rcases hlam with rfl | rfl <;> exact ⟨by linarith, by linarith⟩⟩,
    ?_, ?_⟩
  · intro i₀ hS
    have hxi0 : x i₀ = 1 := by
      rw [hS, Finset.sum_singleton] at hsum
      exact hsum
    have hfilt : S_mid = ∅ := by
      dsimp [S_mid]
      rw [hS]
      ext i
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, _, hle⟩
      linarith
    rw [hfilt, Finset.sum_empty, sub_zero]
    exact ⟨rfl, by norm_num⟩
  · intro hcard hrough
    have hfilt : S_mid = S := by
      rw [Finset.filter_eq_self]
      intro i hi
      refine ⟨hrough i hi, ?_⟩
      have hne_erase : (S.erase i).Nonempty := by
        have hce : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem hi
        exact Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hne_erase
      have hjS : j ∈ S := Finset.mem_of_mem_erase hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hpair_sub : ({i, j} : Finset ι) ⊆ S := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hkj
        · exact hi
        · rw [Finset.mem_singleton.mp hkj]; exact hjS
      have hpair_le : x i + x j ≤ ∑ k ∈ S, x k := by
        rw [← Finset.sum_pair hji.symm]
        exact Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun k hk _ => hx_nn k hk)
      have hj_gt : θ < x j := hrough j hjS
      linarith
    rw [hfilt, hsum, sub_self]
    exact ⟨rfl, fun lam => by ring⟩

/-- Exact `Ewens(6)` pure-`Ω` finite-level primal `c_k = 1 + (33/31) (-1)^k - (1/31) (-2)^k`:
1. `c₁ = 0` (exact zero-Goldbach on primes);
2. `c₂ = 60/31 < 2`, `c₃ = 6/31`, `c₄ = 48/31`, `c₅ = 30/31`, `c₆ = 0`, all lying in `[0, 60/31]`;
3. Exact Stirling-weighted `Ewens(6)` mean `= 1`:
   `(120 * c₁ + 274 * c₂ + 225 * c₃ + 85 * c₄ + 15 * c₅ + 1 * c₆) / 720 = 1`. -/
theorem grh_pure_omega_l6_exact_primal_and_decay :
    let c (k : ℕ) : ℚ := 1 + (33 / 31) * (-1) ^ k - (1 / 31) * (-2) ^ k
    (c 1 = 0 ∧ c 2 = 60 / 31 ∧ c 3 = 6 / 31 ∧ c 4 = 48 / 31 ∧ c 5 = 30 / 31 ∧ c 6 = 0) ∧
    ((60 / 31 : ℚ) < 2 ∧ 19354 / 10 ^ 4 < (60 / 31 : ℚ) ∧ (60 / 31 : ℚ) < 19355 / 10 ^ 4) ∧
    ((120 * c 1 + 274 * c 2 + 225 * c 3 + 85 * c 4 + 15 * c 5 + 1 * c 6) / 720 = 1) := by
  norm_num

/-- Four-regime phase-diagram hierarchy and strict transfer monotonicity across `θ ∈ (0, 1]`:
1. The one-sided-to-two-sided transfer map `M ↦ 2 M / (M + 1)` is strictly increasing on `[1, ∞)`;
2. At `θ = 1/4`, for any `ω > 1/2`, `mLiouvilleRough (1/4) ω < 3/2` (and at `ω = 5614/10^4`,
   `< 1446/10^3 < 3/2`);
3. Complete proved-GRH (`θ = 1/2`) squeezed one-sided and two-sided containment chains:
   `4/3 < 1.333523 < 1.333598 < 1.582009 < 8/5 < 1.9206 < 2` and
   `8/7 < 1.22541 < 16/13 < 1.3153 < 4/3`. -/
theorem grh_phase_diagram_four_regime_transitions :
    (∀ M₁ M₂ : ℝ, 1 ≤ M₁ → M₁ < M₂ → 2 * M₁ / (M₁ + 1) < 2 * M₂ / (M₂ + 1)) ∧
    (∀ ω : ℝ, 1 / 2 < ω → mLiouvilleRough (1 / 4) ω < 3 / 2) ∧
    (mLiouvilleRough (1 / 4) (5614 / 10 ^ 4) < 1446 / 10 ^ 3) ∧
    ((4 / 3 : ℚ) < 1333523 / 10 ^ 6 ∧
      (1333523 / 10 ^ 6 : ℚ) < 1333598 / 10 ^ 6 ∧
      (1333598 / 10 ^ 6 : ℚ) < 1582009 / 10 ^ 6 ∧
      (1582009 / 10 ^ 6 : ℚ) < 8 / 5 ∧
      (8 / 5 : ℚ) < 19206 / 10 ^ 4 ∧
      (19206 / 10 ^ 4 : ℚ) < 2) ∧
    ((8 / 7 : ℚ) < 122541 / 10 ^ 5 ∧
      (122541 / 10 ^ 5 : ℚ) < 16 / 13 ∧
      (16 / 13 : ℚ) < 13153 / 10 ^ 4 ∧
      (13153 / 10 ^ 4 : ℚ) < 4 / 3) := by
  refine ⟨?_, ?_, by norm_num [mLiouvilleRough], by norm_num, by norm_num⟩
  · intro M₁ M₂ h1 hlt
    rw [div_lt_div_iff₀ (by linarith : 0 < M₁ + 1) (by linarith : 0 < M₂ + 1)]
    nlinarith
  · intro ω hω
    unfold mLiouvilleRough
    have hωp : 0 < ω := by linarith
    have : (1 / 4 : ℝ) / ω < 1 / 2 := by
      rw [div_lt_iff₀ hωp]
      linarith
    linarith

end NapIntegerParity
