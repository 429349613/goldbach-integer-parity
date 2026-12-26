import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Sparse-Voronoi Level of Distribution, `B22Separated` Regime II Ceilings, CFZ 2-Swap Telescoping, and Sharp `H_D^perp` Cliffs

Author: `nap`

Contents:
1. Section 1 (Sparse-Voronoi Level-of-Distribution, Level-`r'` Oldform Reduction & Chen Knock-On):
   - Exact rational Kim–Sarnak (`θ = 7/32`) peak identities (`8527/14080`, `μ_NEW = 1487/7040`),
     exact `v_NEW` crossover (`33/64`), concavity, and strict dominance over `v_lich` on
     `(25/128, 1/4)` (containing `[1/5, 1/4)`).
   - Exact `u_NEW` branch dominance, admissibility window `2*ϑ - 1 ≤ u_NEW(ϑ) ↔ ϑ ≤ 8527/14080`,
     Lichtman secondary-condition dominance `c2 < c1`, and the `(2, 4, 4)` regular-spectrum
     saturation ceiling `ϑ ≤ 5/8`.
   - Unified zero-Watt fixed-level envelope `(5 + θ) / (8 + 2*θ)` giving `167/270` (Kim–Sarnak)
     and `11/18` (Selberg `θ = 1/2`), both strictly beating `3/5` and `153/256`.
   - Exact Cauchy–Schwarz refutation of naive `H^2 M_c^2` (`5 > 4`), exact `+49/5888` naive
     oldform break at `β* = 7/184`, repaired Lemma 1.1 threshold `H ≤ √R_k`, squarefree
     Atkin–Lehner determinant identity, ILS Gram–Schmidt cross-term decay (`-25/64`), exact
     Level-`r'` Hölder weight product (both 4th-power and `Real.sqrt` forms), `d_rem` cancellation,
     finite-sum Hecke-squaring `L^2` Cauchy–Schwarz lemma, and Chen comparisons at the historical price
     (`D_{1,2} / H_N > 2.0334979`, `G + C_{1/6} > 0.927264 U > 9/10`).
2. Section 2 (`B22Separated` Smooth Regime II Elementary `1/24` Bound & Exact Ceiling Theorems C1–C4):
   - Exact corner benchmarks for elementary CS + 1-step `q`-van der Corput (`1/24 > 1/30 > 1/72`
     at TR, `1/16 > 1/40` at TL, `3/64 > 3/80` at BL) and a continuous closed-triangle dominance
     theorem (`+1/120` global minimum gain over fixed-`h` Bettin–Chandee 2018 on
     `1/4 ≤ α ≤ β ≤ 1/3`).
   - Exact CRT splitting and modular reciprocity modulo `1` for arbitrary coprime moduli.
   - Exact Analytic Ceiling Theorems C1 (single-sided operator floor `1/6`), C2 (1-step Hölder and
     2-step iterated CS dual LP ceilings `1/6` integer / `2/9 < 1/3` fractional, plus Gowers 4-box
     floor `1/48`), C3 (Schatten-`2k` `(k - 1)/(3k) < 1/3`, bipartite `(2 - α - β)/4 ≤ 1 - α - β`,
     and trilinear `(1 - β)/2 ≤ 1 - α - β`), and C4 (4-tensor injective-norm window
     `ν_max < α + β` and `SV-72` Theorem 3W BL margin `79/160 < 1/2`).
   - Two-step `q`-vdC saturation, Regime I vs Smooth Regime II `w_-` parity contrast, and
     divisor-collapse (`q₀ = 1`) / composite `w_evil ≡ 1` identities.
3. Section 3 (CFZ 2-Swap Algebraic Telescoping & Local Euler Factor Identities):
   - Exact local Euler factor and `A_p^{swap}` algebraic identities over any field `K`.
   - Exact `p = 2` local factor, `b = 0` + `b = 1` cancellation, `b ≥ 2` telescoping summand, and
     inductive proofs of the prime-power telescoping formulas for all `a ≥ 1` (both general odd `p`
     and `p = 2`).
   - Universal `s = 0` (`z = 1`) local-factor normalization `= 1` and exact impostor / `w_-`
     collapse algebra.
4. Section 4 (Sharp Variational `L^∞` & Boolean Sub-Prime Density Cliffs in `H_{N^θ}^perp`):
   - Exact rescaling isomorphism `δ = 1 - 1/M ↔ M = 1/(1 - δ)`, monotonicity, and Selberg one-sided
     (`2/(2 - θ)`, `θ/2`) and two-sided (`4/(4 - θ)`, `θ/4`) lower bounds (both algebraic and
     general finite-sum signed forms).
   - Zero-gap closure at full EH `θ = 1`, shared Buchstab critical switch `ω = 2*θ`, rough-witness
     rescaling, `A_quarter` and `A_U_Sel` exact probability/density identities, signed vs
     non-negative dual sum/ratio strict separation, and bounded-density affine bijection.
-/

namespace NapIntegerParity

open scoped BigOperators

/-! ## Section 1: Sparse-Voronoi Level-of-Distribution, Level-`r'` Oldforms & Chen Knock-On -/

/-- Kim–Sarnak exponent `θ = 7/32`. -/
def ksExp : ℚ := 7 / 32

/-- Sparse-Voronoi standard triply-well-factorable prime distribution peak `8527/14080`. -/
def peakNew : ℚ := 8527 / 14080

/-- Associated shift threshold `μ_NEW = 2 * peakNew - 1 = 1487/7040`. -/
def muNew : ℚ := 1487 / 7040

/-- Intercept `2735/2496` of the descending branch of `v_NEW`. -/
def vNewC0 : ℚ := 2735 / 2496

/-- Slope `181/78` of the descending branch of `v_NEW`. -/
def vNewSlope : ℚ := 181 / 78

/-- Slope `181/440` of the descending branch of `w_NEW`. -/
def wNewSlope : ℚ := 181 / 440

/-- Upper admissibility endpoint `u_NEW(ϑ)` for triply-well-factorable moduli. -/
def uNew (ϑ : ℚ) : ℚ :=
  min ((2 - 2 * ϑ) / 3) ((1 / 2 + (2 - ksExp - 2 * ϑ) * (1 + ksExp)) / (5 + 3 * ksExp))

/-- Piecewise-linear level function `v_NEW(t)` on `[0, 1/4]`. -/
def vNew (t : ℚ) : ℚ :=
  min ((1 + t) / 2) (vNewC0 - vNewSlope * t)

/-- Lichtman's baseline piecewise-linear level function `v_lich(t)`. -/
def vLich (t : ℚ) : ℚ :=
  min ((1 + t) / 2) (min ((32 - 34 * t) / 39) (57 / 64 - (3 / 2) * t))

/-- Lichtman's primary criterion expression `c1(α, θ, ν, q₁, q₂, q₃)`. -/
def lichtmanC1 (α θ ν q₁ q₂ q₃ : ℝ) : ℝ :=
  α * θ + ν + q₁ + 5 * q₂ + 2 * q₃ - 2

/-- Lichtman's secondary criterion expression `c2(θ, ν, q₁, q₂, q₃)`. -/
def lichtmanC2 (θ ν q₁ q₂ q₃ : ℝ) : ℝ :=
  2 * θ * (ν + q₃ - q₂) + ν + q₁ + 5 * q₂ + 2 * q₃ - 2

/-- Unified zero-Watt fixed-level `W_HDI4_AFE` distribution envelope `(5 + θ) / (8 + 2 * θ)`. -/
noncomputable def fixedLevelPeak (θ : ℝ) : ℝ := (5 + θ) / (8 + 2 * θ)

/-- Associated fixed-level `q₂` parameter `1 / (4 + θ)`. -/
noncomputable def fixedLevelQ2 (θ : ℝ) : ℝ := 1 / (4 + θ)

/-- Exact rational peak identity at Kim–Sarnak `θ = 7/32`:
`(15/2 + 4 * (7/32) - (7/32)^2) / (12 + 8 * (7/32)) = 8527/14080`, strictly ordered as
`153/256 < 3/5 < 8527/14080 < 5/8`. -/
theorem peak_new_eq :
    ((15 / 2 + 4 * ksExp - ksExp ^ 2) / (12 + 8 * ksExp) = peakNew) ∧
    (peakNew = 8527 / 14080) ∧
    ((153 / 256 : ℚ) < 3 / 5 ∧ (3 / 5 : ℚ) < peakNew ∧ peakNew < 5 / 8) := by
  norm_num [ksExp, peakNew]

/-- Exact shift threshold identity `2 * (8527/14080) - 1 = 1487/7040 = u_NEW(8527/14080)`,
strictly exceeding both Lichtman's `25/128` and the tail anchor `1/5`. -/
theorem mu_new_eq :
    (2 * peakNew - 1 = muNew) ∧
    (muNew = 1487 / 7040) ∧
    (uNew peakNew = muNew) ∧
    ((25 / 128 : ℚ) < 1 / 5 ∧ (1 / 5 : ℚ) < muNew ∧ muNew < 1 / 4) := by
  norm_num [uNew, ksExp, peakNew, muNew]

/-- Exact `v_NEW` crossover, anchor evaluations, and strict dominance over `v_lich`:
1. `v_NEW(1/4) = 33/64 = v_lich(1/4)`,
2. `v_NEW(1/5) = 3/5`,
3. `v_NEW(1487/7040) = 8527/14080 = (1 + 1487/7040)/2`,
4. `v_NEW(t) > v_lich(t)` for every `t ∈ (25/128, 1/4)`, and in particular every `t ∈ [1/5, 1/4)`. -/
theorem v_new_crossover_and_anchors :
    (vNew (1 / 4) = 33 / 64 ∧ vLich (1 / 4) = 33 / 64 ∧ vNew (1 / 4) = vLich (1 / 4)) ∧
    (vNew (1 / 5) = 3 / 5) ∧
    (vNew muNew = peakNew ∧ (1 + muNew) / 2 = peakNew ∧ vNewC0 - vNewSlope * muNew = peakNew) ∧
    (∀ t : ℚ, 25 / 128 < t → t < 1 / 4 → vLich t < vNew t) ∧
    (∀ t : ℚ, 1 / 5 ≤ t → t < 1 / 4 → vLich t < vNew t) := by
  have hdom : ∀ t : ℚ, 25 / 128 < t → t < 1 / 4 → vLich t < vNew t := by
    intro t ht1 ht2
    have hL : vLich t ≤ 57 / 64 - (3 / 2) * t :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have h1 : 57 / 64 - (3 / 2) * t < (1 + t) / 2 := by linarith
    have h2 : 57 / 64 - (3 / 2) * t < vNewC0 - vNewSlope * t := by
      unfold vNewC0 vNewSlope
      linarith
    have hN : 57 / 64 - (3 / 2) * t < vNew t := lt_min h1 h2
    exact lt_of_le_of_lt hL hN
  refine ⟨by norm_num [vNew, vLich, vNewC0, vNewSlope],
    by norm_num [vNew, vNewC0, vNewSlope],
    by norm_num [vNew, muNew, peakNew, vNewC0, vNewSlope],
    hdom, fun t h1 h2 => hdom t (by linarith) h2⟩

/-- Exact Kim–Sarnak rational identities for `vNewC0`, `vNewSlope`, `wNewSlope`, the tail fixed
point `(1 - 3 * (1/5)) / 2 = 1/5 ≤ μ_NEW`, and global concavity of `v_NEW` as a minimum of two
affine functions. -/
theorem v_new_and_w_new_slope_identities :
    (vNewC0 = (5 / 2 + ksExp - ksExp ^ 2) / (2 * (1 + ksExp))) ∧
    (vNewSlope = (5 + 3 * ksExp) / (2 * (1 + ksExp))) ∧
    (wNewSlope = (5 + 3 * ksExp) / (12 + 8 * ksExp)) ∧
    ((1 - 3 * (1 / 5 : ℚ)) / 2 = 1 / 5 ∧ (1 / 5 : ℚ) ≤ muNew) ∧
    (∀ a b s : ℚ, 0 ≤ s → s ≤ 1 →
      (1 - s) * vNew a + s * vNew b ≤ vNew ((1 - s) * a + s * b)) := by
  refine ⟨by norm_num [vNewC0, ksExp],
    by norm_num [vNewSlope, ksExp],
    by norm_num [wNewSlope, ksExp],
    by norm_num [muNew], ?_⟩
  intro a b s hs0 hs1
  have h1s : 0 ≤ 1 - s := by linarith
  refine le_min ?_ ?_
  · have ha : (1 - s) * vNew a ≤ (1 - s) * ((1 + a) / 2) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) h1s
    have hb : s * vNew b ≤ s * ((1 + b) / 2) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hs0
    linarith
  · have ha : (1 - s) * vNew a ≤ (1 - s) * (vNewC0 - vNewSlope * a) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) h1s
    have hb : s * vNew b ≤ s * (vNewC0 - vNewSlope * b) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hs0
    linarith

/-- Exact `u_NEW` branch dominance, admissibility window characterization, and antitonicity:
1. For every `ϑ ≤ 8527/14080`, the Kim–Sarnak branch strictly governs `u_NEW(ϑ)` below `(2 - 2ϑ)/3`;
2. The admissibility interval `[2ϑ - 1, u_NEW(ϑ)]` is nonempty iff `ϑ ≤ 8527/14080`;
3. `u_NEW` is monotonically nonincreasing. -/
theorem u_new_branch_dominance_and_admissibility :
    (∀ ϑ : ℚ, ϑ ≤ peakNew →
      (1 / 2 + (2 - ksExp - 2 * ϑ) * (1 + ksExp)) / (5 + 3 * ksExp) ≤ (2 - 2 * ϑ) / 3) ∧
    (∀ ϑ : ℚ, 2 * ϑ - 1 ≤ uNew ϑ ↔ ϑ ≤ peakNew) ∧
    (∀ ϑ₁ ϑ₂ : ℚ, ϑ₁ ≤ ϑ₂ → uNew ϑ₂ ≤ uNew ϑ₁) := by
  have hsimp : ∀ x : ℚ,
      (1 / 2 + (2 - ksExp - 2 * x) * (1 + ksExp)) / (5 + 3 * ksExp) =
        2735 / 5792 - (78 / 181) * x := by
    intro x
    unfold ksExp
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro ϑ hϑ
    rw [hsimp ϑ]
    unfold peakNew at hϑ
    linarith
  · intro ϑ
    unfold uNew peakNew
    rw [hsimp ϑ, le_min_iff]
    constructor
    · rintro ⟨_, h2⟩; linarith
    · intro h; exact ⟨by linarith, by linarith⟩
  · intro ϑ₁ ϑ₂ hle
    unfold uNew
    rw [hsimp ϑ₁, hsimp ϑ₂]
    exact min_le_min (by linarith) (by linarith)

/-- Exact dominance of Lichtman's primary criterion over the secondary criterion:
for all real `ϑ > 1/2`, `θ > 0`, and `q₂ ≥ 2*ϑ - 1`, `c2 - c1 = θ * (2*ϑ - 4*q₂ - 1) ≤ θ * (3 - 6*ϑ) < 0`,
so `lichtmanC2 < lichtmanC1` throughout the admissible region. -/
theorem lichtman_c2_lt_c1 (ϑ θ ν q₁ q₂ q₃ : ℝ) :
    (lichtmanC2 θ ν q₁ q₂ q₃ - lichtmanC1 1 θ ν q₁ q₂ q₃ =
      θ * (2 * (ν + q₂ + q₃) - 4 * q₂ - 1)) ∧
    (1 / 2 < ϑ → 0 < θ → 2 * ϑ - 1 ≤ q₂ →
      θ * (2 * ϑ - 4 * q₂ - 1) ≤ θ * (3 - 6 * ϑ) ∧
      θ * (2 * ϑ - 4 * q₂ - 1) < 0) ∧
    (ν + q₂ + q₃ = ϑ → 1 / 2 < ϑ → 0 < θ → 2 * ϑ - 1 ≤ q₂ →
      lichtmanC2 θ ν q₁ q₂ q₃ < lichtmanC1 1 θ ν q₁ q₂ q₃) := by
  have hdiff : lichtmanC2 θ ν q₁ q₂ q₃ - lichtmanC1 1 θ ν q₁ q₂ q₃ =
      θ * (2 * (ν + q₂ + q₃) - 4 * q₂ - 1) := by
    unfold lichtmanC1 lichtmanC2
    ring
  refine ⟨hdiff, ?_, ?_⟩
  · intro hϑ hθ hq2
    exact ⟨by nlinarith, by nlinarith⟩
  · intro hsum hϑ hθ hq2
    rw [hsum] at hdiff
    nlinarith

/-- Exact `(2, 4, 4)` regular-spectrum saturation ceiling `ϑ ≤ 5/8`:
if `-2 * ϑ + 5 * q₂ ≤ 0` and `2 * ϑ - 1 ≤ q₂`, then `ϑ ≤ 5/8`, with equality forcing `q₂ = 1/4`. -/
theorem engine_saturation_five_eighths (ϑ q₂ : ℝ) :
    (-2 * ϑ + 5 * q₂ ≤ 0 → 2 * ϑ - 1 ≤ q₂ → ϑ ≤ 5 / 8) ∧
    (-2 * ϑ + 5 * q₂ ≤ 0 → 2 * ϑ - 1 ≤ q₂ → ϑ = 5 / 8 → q₂ = 1 / 4) ∧
    ((-2 * ϑ + 5 * q₂ = 0 ∧ q₂ = 2 * ϑ - 1) ↔ (ϑ = 5 / 8 ∧ q₂ = 1 / 4)) := by
  refine ⟨fun h1 h2 => by linarith, fun h1 h2 h3 => by linarith, ?_⟩
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩; norm_num

/-- Exact fixed-level zero-Watt `W_HDI4_AFE` peaks (`167/270` under Kim–Sarnak `7/32` and
`11/18` under Selberg `1/2`), unified envelope `(1 + 1/(4 + θ)) / 2 = (5 + θ) / (8 + 2θ)`,
strict antitonicity in `θ ≥ 0`, and full strict record ordering
`153/256 < 3/5 < 8527/14080 < 11/18 < 167/270 < 5/8`. -/
theorem fixed_level_zero_watt_peaks :
    (∀ θ : ℝ, 0 ≤ θ → (1 + fixedLevelQ2 θ) / 2 = fixedLevelPeak θ) ∧
    (∀ θ₁ θ₂ : ℝ, 0 ≤ θ₁ → θ₁ < θ₂ → fixedLevelPeak θ₂ < fixedLevelPeak θ₁) ∧
    ((5 + (0 : ℚ)) / (8 + 2 * 0) = 5 / 8 ∧
      (5 + 7 / 32 : ℚ) / (8 + 2 * (7 / 32)) = 167 / 270 ∧
      (5 + 1 / 2 : ℚ) / (8 + 2 * (1 / 2)) = 11 / 18) ∧
    ((153 / 256 : ℚ) < 3 / 5 ∧ (3 / 5 : ℚ) < peakNew ∧ peakNew < 11 / 18 ∧
      (11 / 18 : ℚ) < 167 / 270 ∧ (167 / 270 : ℚ) < 5 / 8) := by
  refine ⟨?_, ?_, by norm_num, by norm_num [peakNew]⟩
  · intro θ hθ
    unfold fixedLevelQ2 fixedLevelPeak
    have h4 : 4 + θ ≠ 0 := by linarith
    have h8 : 8 + 2 * θ ≠ 0 := by linarith
    field_simp [h4, h8]
    ring
  · intro θ₁ θ₂ h1 hlt
    unfold fixedLevelPeak
    have hd1 : 0 < 8 + 2 * θ₁ := by linarith
    have hd2 : 0 < 8 + 2 * θ₂ := by linarith
    rw [div_lt_div_iff₀ hd2 hd1]
    nlinarith

/-- Exact hostile-audit refutations:
1. Cauchy–Schwarz lower-bound refutation of naive `H^2 M_c^2` at `S₀ = H = Y = S`:
   `2 * (2 * 1 + 1) - 1 = 5 > 4` (exact `+1` exponent violation = full factor `S₀`);
2. Exact naive-oldform passage break on `5/8` at `β*(θ) = θ / (4 + 8θ)`:
   common violation `θ * β* = θ/8 - β*/2 = θ^2 / (4 + 8θ) > 0`, specializing at Kim–Sarnak
   `θ = 7/32` to `β* = 7/184` and exact excess `+49/5888 > 0`. -/
theorem sparse_voronoi_naive_refutation_and_oldform_break :
    (2 * (2 * (1 : ℚ) + 1) - 1 = 5 ∧ (4 : ℚ) < 5 ∧ (5 : ℚ) - 4 = 1) ∧
    (∀ θ : ℝ, 0 < θ →
      let β := θ / (4 + 8 * θ)
      θ * β = θ / 8 - β / 2 ∧
      θ * β = θ ^ 2 / (4 + 8 * θ) ∧
      0 < θ * β) ∧
    ((7 / 32 : ℚ) / (4 + 8 * (7 / 32)) = 7 / 184 ∧
      (7 / 32 : ℚ) * (7 / 184) = 49 / 5888 ∧
      (7 / 32 : ℚ) / 8 - (7 / 184) / 2 = 49 / 5888 ∧
      (0 : ℚ) < 49 / 5888) := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  intro θ hθ
  dsimp only
  have hden : 0 < 4 + 8 * θ := by linarith
  have hne : 4 + 8 * θ ≠ 0 := ne_of_gt hden
  refine ⟨by field_simp [hne]; ring, by field_simp [hne], by positivity⟩

/-- Exact threshold of the repaired Sparse-Voronoi 4th-moment bound `H^2 M_c^2 (1 + H^2 / R_k)`
and exact squarefree Atkin–Lehner `SL_2(ℝ)` determinant identity:
1. `max (2h + 2M_c) (4h + 2M_c - R_k) = 2h + 2M_c ↔ 2h ≤ R_k` (so `S₀ = 1`, `R_k = 2S`,
   satisfies `2h ≤ R_k` for all `h ≤ S`, whereas `H > √R_k` forces the `H^4 M_c^2 / R_k` term);
2. If `a * q₂ * x - c' * y₀ = 1`, then `(q₂ * x) * (a * q₂) - (-y₀) * (-(c' * q₂)) = q₂`. -/
theorem repaired_voronoi_fourth_moment_threshold (h M_c R_k S a q₂ x c' y₀ : ℝ) :
    (max (2 * h + 2 * M_c) (4 * h + 2 * M_c - R_k) = 2 * h + 2 * M_c ↔ 2 * h ≤ R_k) ∧
    (2 * h + 2 * M_c < 4 * h + 2 * M_c - R_k ↔ R_k < 2 * h) ∧
    (h ≤ S → 2 * h ≤ 2 * S) ∧
    (a * q₂ * x - c' * y₀ = 1 → (q₂ * x) * (a * q₂) - (-y₀) * (-(c' * q₂)) = q₂) := by
  refine ⟨?_, ⟨fun hlt => by linarith, fun hlt => by linarith⟩,
    fun hle => by linarith, ?_⟩
  · rw [max_eq_left_iff]
    constructor <;> intro h' <;> linarith
  · intro hbez
    calc
      (q₂ * x) * (a * q₂) - (-y₀) * (-(c' * q₂))
          = q₂ * (a * q₂ * x - c' * y₀) := by ring
      _ = q₂ * 1 := by rw [hbez]
      _ = q₂ := by ring

/-- Exact ILS Gram–Schmidt cross-term decay, Level-`r'` Hölder weight factorization (both
algebraic 4th-power and `Real.sqrt` forms), and exact `d_rem` cancellation:
1. `-1/2 + (7/32)/2 = -25/64 < 0`, `-1/2 + (1/2)/2 = -1/4 ≤ 0`, and `∀ θ ≤ 1, -1/2 + θ/2 ≤ 0`;
2. For all `d₁, d₀, L₀ > 0`, `(d₁/L₀)^3 * (d₀^2/(d₁*L₀)) = (d₁*d₀/L₀^2)^2` and
   `√(d₁/L₀) * √(√(d₁/L₀)) * √(√(d₀^2/(d₁*L₀))) = √(d₁*d₀/L₀^2)`;
3. For all `d_rem, d₁ ≠ 0`, `(d_rem / d₁) * (R_k / d_rem) = R_k / d₁`. -/
theorem ils_gram_schmidt_and_level_rp_weight_identities :
    ((-1 / 2 : ℚ) + (7 / 32) / 2 = -25 / 64 ∧ (-25 / 64 : ℚ) < 0 ∧
      (-1 / 2 : ℚ) + (1 / 2) / 2 = -1 / 4 ∧ (-1 / 4 : ℚ) ≤ 0) ∧
    (∀ θ : ℝ, θ ≤ 1 → -1 / 2 + θ / 2 ≤ 0) ∧
    (∀ d₁ d₀ L₀ : ℝ, 0 < d₁ → 0 < d₀ → 0 < L₀ →
      (d₁ / L₀) ^ 3 * (d₀ ^ 2 / (d₁ * L₀)) = (d₁ * d₀ / L₀ ^ 2) ^ 2 ∧
      Real.sqrt (d₁ / L₀) * Real.sqrt (Real.sqrt (d₁ / L₀)) *
          Real.sqrt (Real.sqrt (d₀ ^ 2 / (d₁ * L₀))) =
        Real.sqrt (d₁ * d₀ / L₀ ^ 2)) ∧
    (∀ d_rem d₁ R_k : ℝ, d_rem ≠ 0 → d₁ ≠ 0 →
      (d_rem / d₁) * (R_k / d_rem) = R_k / d₁) := by
  refine ⟨by norm_num, fun θ hθ => by linarith, ?_, ?_⟩
  · intro d₁ d₀ L₀ hd₁ hd₀ hL₀
    have hd₁ne : d₁ ≠ 0 := ne_of_gt hd₁
    have hL₀ne : L₀ ≠ 0 := ne_of_gt hL₀
    have h4 : (d₁ / L₀) ^ 3 * (d₀ ^ 2 / (d₁ * L₀)) = (d₁ * d₀ / L₀ ^ 2) ^ 2 := by
      field_simp [hd₁ne, hL₀ne]
    refine ⟨h4, ?_⟩
    set A := Real.sqrt (d₁ / L₀) * Real.sqrt (Real.sqrt (d₁ / L₀)) *
      Real.sqrt (Real.sqrt (d₀ ^ 2 / (d₁ * L₀)))
    set B := Real.sqrt (d₁ * d₀ / L₀ ^ 2)
    have hA0 : 0 ≤ A := by positivity
    have hB0 : 0 ≤ B := by positivity
    have ha0 : 0 ≤ d₁ / L₀ := by positivity
    have hb0 : 0 ≤ d₀ ^ 2 / (d₁ * L₀) := by positivity
    have hc0 : 0 ≤ d₁ * d₀ / L₀ ^ 2 := by positivity
    have hA4 : (A ^ 2) ^ 2 = (B ^ 2) ^ 2 := by
      have hsqA : A ^ 2 = (d₁ / L₀) * Real.sqrt (d₁ / L₀) *
          Real.sqrt (d₀ ^ 2 / (d₁ * L₀)) := by
        dsimp only [A]
        rw [mul_pow, mul_pow, Real.sq_sqrt ha0,
          Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _)]
      have hsqB : B ^ 2 = d₁ * d₀ / L₀ ^ 2 := Real.sq_sqrt hc0
      rw [hsqA, hsqB, mul_pow, mul_pow, Real.sq_sqrt ha0, Real.sq_sqrt hb0]
      linarith [h4]
    have hA2 : A ^ 2 = B ^ 2 :=
      (sq_eq_sq₀ (sq_nonneg A) (sq_nonneg B)).mp hA4
    exact (sq_eq_sq₀ hA0 hB0).mp hA2
  · intro d_rem d₁ R_k hdr hd₁
    field_simp [hdr, hd₁]

/-- Exact finite-sum Hecke-squaring `L^2` Cauchy–Schwarz lemma: for any finite index sets
`S_d, S_n : Finset ℕ` and any real sequence `γ : ℕ → ℝ`, pairing `γ(d * n₁)` with `γ(d * n₂)`
over `d ∈ S_d` satisfies
`∑ n₁ ∈ S_n, ∑ n₂ ∈ S_n, (∑ d ∈ S_d, γ (d * n₁) * γ (d * n₂)) ^ 2 ≤ (∑ d ∈ S_d, ∑ n ∈ S_n, γ (d * n) ^ 2) ^ 2`. -/
theorem hecke_squaring_l2_cauchy_schwarz (S_d S_n : Finset ℕ) (γ : ℕ → ℝ) :
    (∀ n₁ n₂ : ℕ,
      (∑ d ∈ S_d, γ (d * n₁) * γ (d * n₂)) ^ 2 ≤
        (∑ d ∈ S_d, γ (d * n₁) ^ 2) * (∑ d ∈ S_d, γ (d * n₂) ^ 2)) ∧
    (∑ n₁ ∈ S_n, ∑ n₂ ∈ S_n, (∑ d ∈ S_d, γ (d * n₁) * γ (d * n₂)) ^ 2 ≤
      (∑ d ∈ S_d, ∑ n ∈ S_n, γ (d * n) ^ 2) ^ 2) := by
  have hpt : ∀ n₁ n₂ : ℕ,
      (∑ d ∈ S_d, γ (d * n₁) * γ (d * n₂)) ^ 2 ≤
        (∑ d ∈ S_d, γ (d * n₁) ^ 2) * (∑ d ∈ S_d, γ (d * n₂) ^ 2) :=
    fun n₁ n₂ => Finset.sum_mul_sq_le_sq_mul_sq S_d (fun d => γ (d * n₁)) (fun d => γ (d * n₂))
  refine ⟨hpt, ?_⟩
  calc
    ∑ n₁ ∈ S_n, ∑ n₂ ∈ S_n, (∑ d ∈ S_d, γ (d * n₁) * γ (d * n₂)) ^ 2
        ≤ ∑ n₁ ∈ S_n, ∑ n₂ ∈ S_n,
            (∑ d ∈ S_d, γ (d * n₁) ^ 2) * (∑ d ∈ S_d, γ (d * n₂) ^ 2) :=
          Finset.sum_le_sum (fun n₁ _ => Finset.sum_le_sum (fun n₂ _ => hpt n₁ n₂))
    _ = ∑ n₁ ∈ S_n, (∑ d ∈ S_d, γ (d * n₁) ^ 2) * (∑ n₂ ∈ S_n, ∑ d ∈ S_d, γ (d * n₂) ^ 2) := by
          refine Finset.sum_congr rfl (fun n₁ _ => ?_)
          rw [← Finset.mul_sum]
    _ = (∑ n₁ ∈ S_n, ∑ d ∈ S_d, γ (d * n₁) ^ 2) * (∑ n₂ ∈ S_n, ∑ d ∈ S_d, γ (d * n₂) ^ 2) := by
          rw [← Finset.sum_mul]
    _ = (∑ d ∈ S_d, ∑ n ∈ S_n, γ (d * n) ^ 2) ^ 2 := by
          rw [Finset.sum_comm, sq]

/-- Exact comparison at the historical price 6.6999738. Both this price
and the values of S6, sub and E are inputs to the arithmetic. The old SV-70
comparison uses 6.7573404. See `SV70.historical_price_comparison` in the main
package for the revised SV-70 bound and conditional threshold 2.0334979. -/
theorem chen_knockon_certified_bounds :
    let twoK_new : ℚ := 66999738 / 10 ^ 7
    let sv70_K : ℚ := 67573404 / (2 * 10 ^ 7)
    let L_cert : ℚ := 520572726 / 10 ^ 8
    let J_cert : ℚ := 473468915 / 10 ^ 9
    let S6 : ℚ := 3168736 / 10 ^ 6
    let sub : ℚ := 871598 / 10 ^ 6
    let E : ℚ := 408919 / 10 ^ 6
    (20334979 / 10 ^ 7 < L_cert - twoK_new * J_cert ∧ 2 < L_cert - twoK_new * J_cert) ∧
    (915535 / 10 ^ 6 < S6 - sub - sv70_K * E ∧ 9 / 10 < S6 - sub - sv70_K * E) ∧
    (927264 / 10 ^ 6 < S6 - sub - (twoK_new / 2) * E ∧
      9 / 10 < S6 - sub - (twoK_new / 2) * E) ∧
    (twoK_new / 2 < sv70_K ∧
      S6 - sub - sv70_K * E < S6 - sub - (twoK_new / 2) * E) := by
  norm_num

/-! ## Section 2: `B22Separated` Smooth Regime II Elementary `1/24` Bound & Ceilings C1–C4 -/

/-- Direct CS + 1-step `q`-van der Corput saving exponent on `m₁ = u₁ v₁`. -/
noncomputable def gammaQvdcDirect (α β μ₁ ν₁ : ℝ) : ℝ :=
  min (μ₁ / 2) (min ((1 - β - ν₁) / 4) ((α - β + ν₁ / 2) / 4))

/-- Swapped CS + 1-step `q`-van der Corput saving exponent on `m₂ = u₂ v₂`. -/
noncomputable def gammaQvdcSwap (α β μ₂ ν₂ : ℝ) : ℝ :=
  min (μ₂ / 2) (min ((1 - α - ν₂) / 4) ((β - α + ν₂ / 2) / 4))

/-- Balanced direct `q`-vdC saving (`μ₁ = ν₁ = (1 - α) / 2`). -/
noncomputable def gammaQvdcBal (α β : ℝ) : ℝ :=
  gammaQvdcDirect α β ((1 - α) / 2) ((1 - α) / 2)

/-- Balanced swapped `q`-vdC saving (`μ₂ = ν₂ = (1 - β) / 2`). -/
noncomputable def gammaQvdcSwapBal (α β : ℝ) : ℝ :=
  gammaQvdcSwap α β ((1 - β) / 2) ((1 - β) / 2)

/-- Fixed-`h` Bettin–Chandee (2018, Thm 1, `K = 1`) normalized saving exponent. -/
noncomputable def gammaBc18Fix (α β : ℝ) : ℝ :=
  max 0 (min ((3 / 20) * (2 - α - β) - (1 / 4) * (1 - α))
             ((1 / 8) * (2 - α - β) - (1 / 8) * (1 - α)))

/-- `h`-summed Bettin–Chandee (2018, Thm 1, `K = H = N^{1 - α - β}`) normalized saving exponent. -/
noncomputable def gammaBc18Summed (α β : ℝ) : ℝ :=
  max 0 ((2 - α - β) - max ((36 - 19 * α - 14 * β) / 20) ((15 - 8 * α - 7 * β) / 8))

/-- Exact corner comparisons of the elementary CS + 1-step `q`-van der Corput bound against
Bettin–Chandee (2018) and Duke–Friedlander–Iwaniec (1997):
- TR `(1/3, 1/3)`: `1/24 > 1/30 > 1/72` (unbalanced `(2/9, 4/9)` reaches `1/18`; `h`-summed BC18 = `1/12`);
- TL `(1/4, 1/3)`: swapped `1/16 = (5/2) * (1/40) > 1/40`;
- BL `(1/4, 1/4)`: `3/64 = (5/4) * (3/80) > 3/80` (`h`-summed BC18 = `3/32`). -/
theorem b22_qvdc_beats_bc18_and_dfi97_corners :
    (gammaQvdcBal (1 / 3) (1 / 3) = 1 / 24 ∧
      gammaQvdcSwapBal (1 / 3) (1 / 3) = 1 / 24 ∧
      gammaBc18Fix (1 / 3) (1 / 3) = 1 / 30 ∧
      gammaBc18Summed (1 / 3) (1 / 3) = 1 / 12 ∧
      gammaQvdcDirect (1 / 3) (1 / 3) (2 / 9) (4 / 9) = 1 / 18 ∧
      (1 / 72 : ℝ) < 1 / 30 ∧ (1 / 30 : ℝ) < 1 / 24) ∧
    (gammaQvdcSwapBal (1 / 4) (1 / 3) = 1 / 16 ∧
      gammaBc18Fix (1 / 4) (1 / 3) = 1 / 40 ∧
      (1 / 40 : ℝ) < 1 / 16 ∧ (1 / 16 : ℝ) = (5 / 2) * (1 / 40)) ∧
    (gammaQvdcBal (1 / 4) (1 / 4) = 3 / 64 ∧
      gammaBc18Fix (1 / 4) (1 / 4) = 3 / 80 ∧
      gammaBc18Summed (1 / 4) (1 / 4) = 3 / 32 ∧
      (3 / 80 : ℝ) < 3 / 64 ∧ (3 / 64 : ℝ) = (5 / 4) * (3 / 80)) := by
  norm_num [gammaQvdcBal, gammaQvdcSwapBal, gammaQvdcDirect, gammaQvdcSwap,
    gammaBc18Fix, gammaBc18Summed]

/-- Continuous closed-triangle dominance theorem: for EVERY `(α, β)` in the closed `B22` triangle
`1/4 ≤ α ≤ β ≤ 1/3`, the elementary CS + 1-step `q`-van der Corput bound strictly beats fixed-`h`
Bettin–Chandee (2018) by at least `1/120`, with exact gap `(1 - 28α + 27β) / 80 ≥ 1/120`
(attained uniquely at TR `(1/3, 1/3)`), while remaining strictly below both `1/6` and `1 - α - β`. -/
theorem b22_qvdc_closed_triangle_dominance {α β : ℝ}
    (hα : 1 / 4 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1 / 3) :
    (gammaQvdcBal α β = (1 + 3 * α - 4 * β) / 16) ∧
    (gammaQvdcSwapBal α β = (1 - 4 * α + 3 * β) / 16) ∧
    (gammaBc18Fix α β = (1 + 2 * α - 3 * β) / 20) ∧
    (max (gammaQvdcBal α β) (gammaQvdcSwapBal α β) - gammaBc18Fix α β =
      (1 - 28 * α + 27 * β) / 80) ∧
    (gammaBc18Fix α β + 1 / 120 ≤ max (gammaQvdcBal α β) (gammaQvdcSwapBal α β)) ∧
    ((max (gammaQvdcBal α β) (gammaQvdcSwapBal α β) = gammaBc18Fix α β + 1 / 120) ↔
      (α = 1 / 3 ∧ β = 1 / 3)) ∧
    (max (gammaQvdcBal α β) (gammaQvdcSwapBal α β) < 1 / 6 ∧ (1 / 6 : ℝ) < 1 - α - β) := by
  have hbal : gammaQvdcBal α β = (1 + 3 * α - 4 * β) / 16 := by
    unfold gammaQvdcBal gammaQvdcDirect
    rw [min_eq_right (by linarith : (α - β + (1 - α) / 2 / 2) / 4 ≤ (1 - β - (1 - α) / 2) / 4)]
    rw [min_eq_right (by linarith : (α - β + (1 - α) / 2 / 2) / 4 ≤ (1 - α) / 2 / 2)]
    ring
  have hswap : gammaQvdcSwapBal α β = (1 - 4 * α + 3 * β) / 16 := by
    unfold gammaQvdcSwapBal gammaQvdcSwap
    rw [min_eq_right (by linarith : (β - α + (1 - β) / 2 / 2) / 4 ≤ (1 - α - (1 - β) / 2) / 4)]
    rw [min_eq_right (by linarith : (β - α + (1 - β) / 2 / 2) / 4 ≤ (1 - β) / 2 / 2)]
    ring
  have hbc : gammaBc18Fix α β = (1 + 2 * α - 3 * β) / 20 := by
    unfold gammaBc18Fix
    rw [min_eq_left (by linarith :
      (3 / 20) * (2 - α - β) - (1 / 4) * (1 - α) ≤ (1 / 8) * (2 - α - β) - (1 / 8) * (1 - α))]
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ (3 / 20) * (2 - α - β) - (1 / 4) * (1 - α))]
    ring
  have hmax : max (gammaQvdcBal α β) (gammaQvdcSwapBal α β) = (1 - 4 * α + 3 * β) / 16 := by
    rw [hbal, hswap, max_eq_right (by linarith)]
  refine ⟨hbal, hswap, hbc, ?_, ?_, ?_, ?_⟩
  · rw [hmax, hbc]; ring
  · rw [hmax, hbc]; linarith
  · rw [hmax, hbc]
    constructor
    · intro heq; exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩; norm_num
  · rw [hmax]; exact ⟨by linarith, by linarith⟩

/-- Helper: if `Nat.Coprime a b` and both `(a : ℤ)` and `(b : ℤ)` divide `x`, then `(a : ℤ) * b ∣ x`. -/
private lemma int_mul_dvd_of_nat_coprime {a b : ℕ} {x : ℤ} (hcop : Nat.Coprime a b)
    (ha : (a : ℤ) ∣ x) (hb : (b : ℤ) ∣ x) : (a : ℤ) * (b : ℤ) ∣ x := by
  have ha' : a ∣ x.natAbs := Int.natCast_dvd.mp ha
  have hb' : b ∣ x.natAbs := Int.natCast_dvd.mp hb
  have hab : a * b ∣ x.natAbs := hcop.mul_dvd_of_dvd_of_dvd ha' hb'
  simpa [Nat.cast_mul] using Int.natCast_dvd.mpr hab

/-- Helper: if `Nat.Coprime a b` and `(a : ℤ) ∣ (b : ℤ) * x`, then `(a : ℤ) ∣ x`. -/
private lemma int_dvd_of_dvd_mul_left_of_nat_coprime {a b : ℕ} {x : ℤ} (hcop : Nat.Coprime a b)
    (hdvd : (a : ℤ) ∣ (b : ℤ) * x) : (a : ℤ) ∣ x := by
  have h1 : a ∣ ((b : ℤ) * x).natAbs := Int.natCast_dvd.mp hdvd
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
  exact Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_left h1)

/-- Exact CRT splitting and modular reciprocity modulo `1` for arbitrary coprime moduli:
1. If `gcd(m₁, m₂) = 1`, `m₁ r₁ ≡ 1 (mod m₂)`, and `m₂ r₂ ≡ 1 (mod m₁)`, then
   `hN * r₁ / m₂ + hN * r₂ / m₁ - hN / (m₁ * m₂) ∈ ℤ`;
2. If `gcd(u₂, v₂) = 1`, `gcd(m₁, u₂ v₂) = 1`, `m₁ r ≡ 1 (mod u₂ v₂)`,
   `m₁ v₂ r_u ≡ 1 (mod u₂)`, and `m₁ u₂ r_v ≡ 1 (mod v₂)`, then
   `hN * r / (u₂ v₂) - (hN * r_u / u₂ + hN * r_v / v₂) ∈ ℤ`. -/
theorem b22_crt_and_reciprocity_mod_one :
    (∀ (m₁ m₂ : ℕ) (hN r₁ r₂ : ℤ), 0 < m₁ → 0 < m₂ → Nat.Coprime m₁ m₂ →
      (m₁ : ℤ) * r₁ ≡ 1 [ZMOD (m₂ : ℤ)] → (m₂ : ℤ) * r₂ ≡ 1 [ZMOD (m₁ : ℤ)] →
      ∃ k : ℤ, ((hN * r₁ : ℤ) : ℚ) / (m₂ : ℚ) + ((hN * r₂ : ℤ) : ℚ) / (m₁ : ℚ) -
        (hN : ℚ) / ((m₁ : ℚ) * (m₂ : ℚ)) = (k : ℚ)) ∧
    (∀ (m₁ u₂ v₂ : ℕ) (hN r r_u r_v : ℤ), 0 < u₂ → 0 < v₂ →
      Nat.Coprime u₂ v₂ → Nat.Coprime m₁ (u₂ * v₂) →
      (m₁ : ℤ) * r ≡ 1 [ZMOD ((u₂ * v₂ : ℕ) : ℤ)] →
      (m₁ : ℤ) * (v₂ : ℤ) * r_u ≡ 1 [ZMOD (u₂ : ℤ)] →
      (m₁ : ℤ) * (u₂ : ℤ) * r_v ≡ 1 [ZMOD (v₂ : ℤ)] →
      ∃ k : ℤ, ((hN * r : ℤ) : ℚ) / ((u₂ : ℚ) * (v₂ : ℚ)) -
        (((hN * r_u : ℤ) : ℚ) / (u₂ : ℚ) + ((hN * r_v : ℤ) : ℚ) / (v₂ : ℚ)) = (k : ℚ)) := by
  constructor
  · intro m₁ m₂ hN r₁ r₂ hm₁ hm₂ hcop hr₁ hr₂
    have hd1 : (m₁ : ℤ) ∣ (m₁ : ℤ) * r₁ + (m₂ : ℤ) * r₂ - 1 := by
      obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hr₂.symm
      refine ⟨r₁ + c, ?_⟩
      linarith
    have hd2 : (m₂ : ℤ) ∣ (m₁ : ℤ) * r₁ + (m₂ : ℤ) * r₂ - 1 := by
      obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hr₁.symm
      refine ⟨r₂ + c, ?_⟩
      linarith
    obtain ⟨q, hq⟩ := int_mul_dvd_of_nat_coprime hcop hd1 hd2
    refine ⟨hN * q, ?_⟩
    have hm1q : (m₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm2q : (m₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqQ : ((m₁ : ℚ) * (r₁ : ℚ) + (m₂ : ℚ) * (r₂ : ℚ) - 1) =
        ((m₁ : ℚ) * (m₂ : ℚ)) * (q : ℚ) := by
      exact_mod_cast hq
    push_cast
    field_simp [hm1q, hm2q]
    have hmul := congrArg (fun t : ℚ => (hN : ℚ) * t) hqQ
    ring_nf at hmul ⊢
    exact hmul
  · intro m₁ u₂ v₂ hN r r_u r_v hu₂ hv₂ hcop_uv hcop_m hr hru hrv
    have hcop_um : Nat.Coprime u₂ m₁ := (Nat.Coprime.coprime_mul_right_right hcop_m).symm
    have hcop_vm : Nat.Coprime v₂ m₁ := (Nat.Coprime.coprime_mul_left_right hcop_m).symm
    obtain ⟨c0, hc0⟩ := Int.modEq_iff_dvd.mp hr.symm
    obtain ⟨cu, hcu⟩ := Int.modEq_iff_dvd.mp hru.symm
    obtain ⟨cv, hcv⟩ := Int.modEq_iff_dvd.mp hrv.symm
    have hm_du : (u₂ : ℤ) ∣ (m₁ : ℤ) * (r - (v₂ : ℤ) * r_u - (u₂ : ℤ) * r_v) := by
      refine ⟨(v₂ : ℤ) * c0 - cu - (m₁ : ℤ) * r_v, ?_⟩
      have hc0' : (m₁ : ℤ) * r - 1 = (u₂ : ℤ) * (v₂ : ℤ) * c0 := by
        simpa [Nat.cast_mul] using hc0
      linarith
    have hm_dv : (v₂ : ℤ) ∣ (m₁ : ℤ) * (r - (v₂ : ℤ) * r_u - (u₂ : ℤ) * r_v) := by
      refine ⟨(u₂ : ℤ) * c0 - cv - (m₁ : ℤ) * r_u, ?_⟩
      have hc0' : (m₁ : ℤ) * r - 1 = (u₂ : ℤ) * (v₂ : ℤ) * c0 := by
        simpa [Nat.cast_mul] using hc0
      linarith
    have hdu : (u₂ : ℤ) ∣ (r - (v₂ : ℤ) * r_u - (u₂ : ℤ) * r_v) :=
      int_dvd_of_dvd_mul_left_of_nat_coprime hcop_um hm_du
    have hdv : (v₂ : ℤ) ∣ (r - (v₂ : ℤ) * r_u - (u₂ : ℤ) * r_v) :=
      int_dvd_of_dvd_mul_left_of_nat_coprime hcop_vm hm_dv
    obtain ⟨q, hq⟩ := int_mul_dvd_of_nat_coprime hcop_uv hdu hdv
    refine ⟨hN * q, ?_⟩
    have huq : (u₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hvq : (v₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqQ : ((r : ℚ) - (v₂ : ℚ) * (r_u : ℚ) - (u₂ : ℚ) * (r_v : ℚ)) =
        ((u₂ : ℚ) * (v₂ : ℚ)) * (q : ℚ) := by
      exact_mod_cast hq
    push_cast
    field_simp [huq, hvq]
    have hmul := congrArg (fun t : ℚ => (hN : ℚ) * t) hqQ
    ring_nf at hmul ⊢
    exact hmul

/-- Ceiling Theorem C1 (Single-Sided Operator-Norm Floor):
1. On `1/4 ≤ α ≤ 1/3`, the single-sided floor `(1 - α) / 4` satisfies `1/6 ≤ (1 - α)/4 ≤ 3/16`,
   attaining `1/6 < 1/3` uniquely at `α = 1/3`;
2. Any `U × V` matrix of Frobenius norm `√(U * V)` and top singular value `σ₁` satisfying
   `U * V ≤ σ₁^2 * min U V` obeys `max U V ≤ σ₁^2` and `1 / (U * V) ≤ (max (1/U) (1/V))^2`. -/
theorem b22_ceiling_c1_single_sided {α : ℝ} (hα1 : 1 / 4 ≤ α) (hα2 : α ≤ 1 / 3) :
    ((1 / 6 : ℝ) ≤ (1 - α) / 4 ∧ (1 - α) / 4 ≤ 3 / 16) ∧
    (((1 - α) / 4 = 1 / 6 ↔ α = 1 / 3) ∧
      (1 - (1 / 3 : ℝ)) / 4 = 1 / 6 ∧ (1 / 6 : ℝ) < 1 / 3) ∧
    (∀ U V σ₁ : ℝ, 0 < U → 0 < V → U * V ≤ σ₁ ^ 2 * min U V →
      max U V ≤ σ₁ ^ 2 ∧ 1 / (U * V) ≤ max (1 / U) (1 / V) ^ 2) := by
  refine ⟨⟨by linarith, by linarith⟩,
    ⟨⟨fun h => by linarith, fun h => by linarith⟩, by norm_num, by norm_num⟩, ?_⟩
  intro U V σ₁ hU hV hσ
  have hUV : U * V = max U V * min U V := by
    rcases le_total U V with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]
  have hmin_pos : 0 < min U V := lt_min hU hV
  have hmax_le : max U V ≤ σ₁ ^ 2 := by
    rw [hUV] at hσ
    exact le_of_mul_le_mul_right hσ hmin_pos
  have hinv : 1 / (U * V) ≤ max (1 / U) (1 / V) ^ 2 := by
    have h1 : 1 / U ≤ max (1 / U) (1 / V) := le_max_left _ _
    have h2 : 1 / V ≤ max (1 / U) (1 / V) := le_max_right _ _
    have h1p : 0 ≤ 1 / U := by positivity
    have h2p : 0 ≤ 1 / V := by positivity
    have hmul : (1 / U) * (1 / V) ≤ max (1 / U) (1 / V) * max (1 / U) (1 / V) :=
      mul_le_mul h1 h2 h2p (le_trans h1p h1)
    have hEq : 1 / (U * V) = (1 / U) * (1 / V) := by
      have hUne : U ≠ 0 := ne_of_gt hU
      have hVne : V ≠ 0 := ne_of_gt hV
      field_simp [hUne, hVne]
    rw [hEq, sq]
    exact hmul
  exact ⟨hmax_le, hinv⟩

/-- Ceiling Theorem C2 (Part 1 — 1-Step CS / `2k`-th Moment Hölder Oracle Ceiling):
For any real split `x_in + x_out = T ≥ 0` and integer `k ≥ 1`,
`min (x_in / 2) (x_out / (4k)) ≤ T / (4k + 2) ≤ T / 6`, capping `T = 4/3` at `2/9 < 1/3`
(exact deficit `1/9`); over all integer 4-variable subsets `out_cnt ∈ {1, 2, 3}`, the exact
ceiling is `1/6`. -/
theorem b22_ceiling_c2_one_step_holder :
    (∀ x_in x_out T : ℝ, 0 ≤ x_in → 0 ≤ x_out → x_in + x_out = T →
      ∀ k : ℕ, 1 ≤ k →
        min (x_in / 2) (x_out / (4 * (k : ℝ))) ≤ T / (4 * (k : ℝ) + 2) ∧
        T / (4 * (k : ℝ) + 2) ≤ T / 6) ∧
    ((4 / 3 : ℚ) / 6 = 2 / 9 ∧ (1 / 3 : ℚ) - 2 / 9 = 1 / 9) ∧
    (∀ out_cnt k : ℕ, 1 ≤ out_cnt → out_cnt ≤ 3 → 1 ≤ k →
      min (((4 - out_cnt : ℕ) : ℝ) / 6) ((out_cnt : ℝ) / (12 * (k : ℝ))) ≤ 1 / 6) := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro x_in x_out T hxin hxout hsum k hk
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h4k : (0 : ℝ) < 4 * (k : ℝ) := by linarith
    have hden : (0 : ℝ) < 4 * (k : ℝ) + 2 := by linarith
    have hT0 : 0 ≤ T := by linarith
    set g := min (x_in / 2) (x_out / (4 * (k : ℝ)))
    have hg1 : 2 * g ≤ x_in := by
      have : g ≤ x_in / 2 := min_le_left _ _
      linarith
    have hg2 : 4 * (k : ℝ) * g ≤ x_out := by
      have hle : g ≤ x_out / (4 * (k : ℝ)) := min_le_right _ _
      have := (le_div_iff₀ h4k).mp hle
      linarith
    have hbound : g ≤ T / (4 * (k : ℝ) + 2) := by
      rw [le_div_iff₀ hden]
      nlinarith
    have hmono : T / (4 * (k : ℝ) + 2) ≤ T / 6 :=
      div_le_div_of_nonneg_left hT0 (by norm_num) (by linarith)
    exact ⟨hbound, hmono⟩
  · intro out_cnt k ho1 ho3 hk
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h12k : (0 : ℝ) < 12 * (k : ℝ) := by linarith
    have hcases : out_cnt = 1 ∨ out_cnt = 2 ∨ out_cnt = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · refine le_trans (min_le_right _ _) ?_
      rw [div_le_iff₀ h12k]
      norm_num
      linarith
    · refine le_trans (min_le_right _ _) ?_
      rw [div_le_iff₀ h12k]
      norm_num
      linarith
    · refine le_trans (min_le_left _ _) ?_
      norm_num

/-- Ceiling Theorem C2 (Part 2 — 2-Step Iterated CS Dual LP Certificate & Gowers 4-Box Floor):
1. For all `a₁, a₂, a₃ ≥ 0` with `a₁ + a₂ + a₃ = 1`, dual LP multipliers `(1/3, 2/3)` certify
   `min (a₁ / 4 + a₃ / 2) (a₂ / 4) ≤ 1/6`, hence for `T = 4/3`, `(4/3) * γ_T ≤ 2/9 < 1/3`
   (exact deficit `1/9`);
2. Over all integer 4-variable splits `a₁ + a₂ + a₃ = 4`, the ceiling remains `1/6`;
3. The 4-fold Gowers box-norm diagonal floor is `1/48 < 1/6 < 1/3`. -/
theorem b22_ceiling_c2_iterated_cs_dual_lp :
    (∀ a₁ a₂ a₃ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → a₁ + a₂ + a₃ = 1 →
      let γ_T := min (a₁ / 4 + a₃ / 2) (a₂ / 4)
      ((1 / 3 : ℝ) * (a₁ / 4 + a₃ / 2) + (2 / 3 : ℝ) * (a₂ / 4) = a₁ / 12 + (a₂ + a₃) / 6) ∧
      (γ_T ≤ 1 / 6) ∧
      ((4 / 3 : ℝ) * γ_T ≤ 2 / 9 ∧ (4 / 3 : ℝ) * γ_T < 1 / 3)) ∧
    ((1 / 3 : ℚ) - 2 / 9 = 1 / 9 ∧ (1 / 3 : ℚ) / 16 = 1 / 48 ∧
      (1 / 48 : ℚ) < 1 / 6 ∧ (1 / 6 : ℚ) < 1 / 3) ∧
    (∀ a₁ a₂ a₃ : ℕ, a₁ + a₂ + a₃ = 4 →
      min ((a₁ : ℚ) / 12 + (a₃ : ℚ) / 6) ((a₂ : ℚ) / 12) ≤ 1 / 6) := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro a₁ a₂ a₃ h1 h2 h3 hsum
    dsimp only
    have hdual : (1 / 3 : ℝ) * (a₁ / 4 + a₃ / 2) + (2 / 3 : ℝ) * (a₂ / 4) =
        a₁ / 12 + (a₂ + a₃) / 6 := by ring
    have hg1 : min (a₁ / 4 + a₃ / 2) (a₂ / 4) ≤ a₁ / 4 + a₃ / 2 := min_le_left _ _
    have hg2 : min (a₁ / 4 + a₃ / 2) (a₂ / 4) ≤ a₂ / 4 := min_le_right _ _
    have hle : min (a₁ / 4 + a₃ / 2) (a₂ / 4) ≤ 1 / 6 := by linarith
    exact ⟨hdual, hle, by linarith, by linarith⟩
  · intro a₁ a₂ a₃ hsum
    by_cases h2 : a₂ ≤ 2
    · refine le_trans (min_le_right _ _) ?_
      have h2q : (a₂ : ℚ) ≤ 2 := by exact_mod_cast h2
      linarith
    · refine le_trans (min_le_left _ _) ?_
      have h13 : a₁ + a₃ ≤ 1 := by omega
      have h13q : (a₁ : ℚ) + (a₃ : ℚ) ≤ 1 := by exact_mod_cast h13
      have h1nn : (0 : ℚ) ≤ (a₁ : ℚ) := Nat.cast_nonneg a₁
      linarith

/-- Ceiling Theorem C3 (Schatten-`2k`, Bipartite Operator-Norm, and Trilinear Injective-Norm Walls):
1. For every integer `k ≥ 1`, `(k - 1) / (3k) < 1/3` with exact gap `1 / (3k)` (`k = 2, 3, 4`
   giving `1/6, 2/9, 1/4`);
2. On the entire closed `B22` triangle `1/4 ≤ α ≤ β ≤ 1/3`,
   `(1 - α - β) - (2 - α - β) / 4 = (2 - 3*(α + β)) / 4 ≥ 0`, with equality iff `α = β = 1/3`
   and exact strict deficit `1/8` at BL `(1/4, 1/4)`;
3. The trilinear injective-norm floor `(1 - β) / 2` satisfies `1/3 ≤ (1 - β) / 2 ≤ 1 - α - β`
   everywhere on the triangle, attaining equality iff `α = β = 1/3`. -/
theorem b22_ceiling_c3_bipartite_schatten_trilinear :
    (∀ k : ℕ, 1 ≤ k →
      ((k : ℝ) - 1) / (3 * (k : ℝ)) < 1 / 3 ∧
      (1 / 3 : ℝ) - ((k : ℝ) - 1) / (3 * (k : ℝ)) = 1 / (3 * (k : ℝ))) ∧
    (((2 - 1 : ℚ) / (3 * 2) = 1 / 6) ∧
      ((3 - 1 : ℚ) / (3 * 3) = 2 / 9) ∧
      ((4 - 1 : ℚ) / (3 * 4) = 1 / 4)) ∧
    (∀ α β : ℝ, 1 / 4 ≤ α → α ≤ β → β ≤ 1 / 3 →
      ((1 - α - β) - (2 - α - β) / 4 = (2 - 3 * (α + β)) / 4) ∧
      ((2 - α - β) / 4 ≤ 1 - α - β) ∧
      (((2 - α - β) / 4 = 1 - α - β) ↔ (α = 1 / 3 ∧ β = 1 / 3)) ∧
      ((1 - β) / 2 ≤ 1 - α - β) ∧
      (((1 - β) / 2 = 1 - α - β) ↔ (α = 1 / 3 ∧ β = 1 / 3)) ∧
      ((1 / 3 : ℝ) ≤ (1 - β) / 2)) ∧
    ((1 - (1 / 4 : ℚ) - 1 / 4) - (2 - 1 / 4 - 1 / 4) / 4 = 1 / 8) := by
  refine ⟨?_, by norm_num, ?_, by norm_num⟩
  · intro k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
    have hgap : (1 / 3 : ℝ) - ((k : ℝ) - 1) / (3 * (k : ℝ)) = 1 / (3 * (k : ℝ)) := by
      field_simp [hkne]
      ring
    have hpos : (0 : ℝ) < 1 / (3 * (k : ℝ)) := by positivity
    exact ⟨by linarith, hgap⟩
  · intro α β hα hαβ hβ
    refine ⟨by ring, by linarith, ?_, by linarith, ?_, by linarith⟩
    · constructor
      · intro heq; exact ⟨by linarith, by linarith⟩
      · rintro ⟨rfl, rfl⟩; norm_num
    · constructor
      · intro heq; exact ⟨by linarith, by linarith⟩
      · rintro ⟨rfl, rfl⟩; norm_num

/-- Ceiling Theorem C4 (Exact 4-Tensor Injective-Norm Window & `SV-72` Theorem 3W Margin):
1. `(2 - α - β - ν_max) / 2 > 1 - α - β ↔ ν_max < α + β`;
2. Balanced TR clears `1/3` by `+1/6` (`1/2 > 1/3`) and balanced BL clears `1/2` by `+1/16`
   (`9/16 > 1/2`);
3. At BL `(1/4, 1/4)`, the old `δ = 1/4` threshold leaves `ν_max = 1/2 = α + β` (zero margin),
   whereas `SV-72` Theorem 3W (`δ = 41/160 > 1/4`) forces `ν_max = 79/160 < 1/2`, opening a strict
   4-tensor window `161/320 > 1/2` (margin `+1/320`). -/
theorem b22_ceiling_c4_four_tensor_window :
    (∀ α β ν_max : ℝ, (2 - α - β - ν_max) / 2 > 1 - α - β ↔ ν_max < α + β) ∧
    ((2 - (1 / 3 : ℚ) - 1 / 3 - 1 / 3) / 2 = 1 / 2 ∧
      (1 / 2 : ℚ) - 1 / 3 = 1 / 6 ∧ (1 / 3 : ℚ) < 1 / 2) ∧
    ((2 - (1 / 4 : ℚ) - 1 / 4 - 3 / 8) / 2 = 9 / 16 ∧
      (9 / 16 : ℚ) - 1 / 2 = 1 / 16 ∧ (1 / 2 : ℚ) < 9 / 16) ∧
    ((3 / 4 : ℚ) - 1 / 4 = 1 / 2 ∧ (1 / 4 : ℚ) + 1 / 4 = 1 / 2 ∧
      (1 / 4 : ℚ) < 41 / 160 ∧ (3 / 4 : ℚ) - 41 / 160 = 79 / 160 ∧
      (79 / 160 : ℚ) < 1 / 4 + 1 / 4 ∧
      (2 - (1 / 4 : ℚ) - 1 / 4 - 79 / 160) / 2 = 161 / 320 ∧
      (161 / 320 : ℚ) - 1 / 2 = 1 / 320) := by
  refine ⟨fun α β ν_max => ⟨fun h => by linarith, fun h => by linarith⟩,
    by norm_num, by norm_num, by norm_num⟩

/-- Exact saturation of 2-step `q`-van der Corput at balanced TR (`α = β = 1/3`):
the 2-step diagonal exponent `M₂ + u₁ = 1` has square root `1/2`, matching the 1-step Weil
exponent `q₂ / 2 = 1/2` identically, locking `|I|` at `7/12` and normalized saving at `1/24`. -/
theorem b22_two_step_qvdc_saturation :
    let M₂ : ℚ := 2 / 3
    let u₁ : ℚ := 1 / 3
    let q₂ : ℚ := 1
    (M₂ + u₁ = 1 ∧ (M₂ + u₁) / 2 = q₂ / 2) ∧
    ((M₂ + q₂ / 2) / 2 = 7 / 12) ∧
    ((M₂ - 7 / 12) / 2 = 1 / 24) := by
  norm_num

/-- Exact algebraic parity contrast between `B22` Regime I (`c = μ`) and Smooth Regime II
(`c ≡ 1`) under the Selberg pair weight `w_-(m, n) = 1 - λ(m) λ(n)`:
1. Whenever `μ_a λ_a = |μ_a|`, `μ_b λ_b = |μ_b|`, and `λ_{m₁}^2 = λ_{m₂}^2 = 1`, applying `w_-`
   shifts Regime I identically by `-|μ_a| |μ_b|` (negating the entire positive main term);
2. On semiprimes (`λ_{m₁} = λ_{m₂} = 1`), `w_- = 0` annihilates the sum while `w_+ = 2` doubles it. -/
theorem b22_regime1_vs_regime2_parity_contrast (μ_a μ_b lam_a lam_b lam_m1 lam_m2 : ℝ) :
    (μ_a * lam_a = |μ_a| → μ_b * lam_b = |μ_b| → lam_m1 ^ 2 = 1 → lam_m2 ^ 2 = 1 →
      (μ_a * lam_m1) * (μ_b * lam_m2) * (1 - (lam_a * lam_m1) * (lam_b * lam_m2)) =
        (μ_a * lam_m1) * (μ_b * lam_m2) - |μ_a| * |μ_b|) ∧
    (lam_m1 = 1 → lam_m2 = 1 → 1 - lam_m1 * lam_m2 = 0 ∧ 1 + lam_m1 * lam_m2 = 2) := by
  constructor
  · intro ha hb hm1 hm2
    calc
      (μ_a * lam_m1) * (μ_b * lam_m2) * (1 - (lam_a * lam_m1) * (lam_b * lam_m2))
          = (μ_a * lam_m1) * (μ_b * lam_m2) -
            (μ_a * lam_a) * (μ_b * lam_b) * (lam_m1 ^ 2) * (lam_m2 ^ 2) := by ring
      _ = (μ_a * lam_m1) * (μ_b * lam_m2) - |μ_a| * |μ_b| * 1 * 1 := by rw [ha, hb, hm1, hm2]
      _ = (μ_a * lam_m1) * (μ_b * lam_m2) - |μ_a| * |μ_b| := by ring
  · intro h1 h2
    rw [h1, h2]
    norm_num

/-- Exact divisor-collapse resonance (`q₀ = 1`) and composite `w_evil ≡ 1` identities:
1. If `m₂ ∣ h * N`, then `h * N * r ≡ 0 [ZMOD m₂]` for every `r` (so the phase is identically `1`);
2. For all `a, b, m₁, m₂ > 1`, both `a * m₁` and `b * m₂` are composite, forcing
   `w_evil(a * m₁, b * m₂) = 1` identically. -/
theorem b22_divisor_collapse_q0_one_identity :
    (∀ m₂ h N r : ℤ, m₂ ∣ h * N →
      h * N * r ≡ 0 [ZMOD m₂] ∧
      (m₂ ≠ 0 → ∃ k : ℤ, ((h * N * r : ℤ) : ℚ) / (m₂ : ℚ) = (k : ℚ))) ∧
    (∀ a b m₁ m₂ : ℕ, 1 < a → 1 < b → 1 < m₁ → 1 < m₂ →
      ∀ lam₁ lam₂ : ℝ,
        ¬ Nat.Prime (a * m₁) ∧ ¬ Nat.Prime (b * m₂) ∧
        (1 + (if (a * m₁).Prime then (1 : ℝ) else 0) * lam₂) *
          (1 + lam₁ * (if (b * m₂).Prime then (1 : ℝ) else 0)) = 1) := by
  have hcomp : ∀ u v : ℕ, 1 < u → 1 < v → ¬ Nat.Prime (u * v) := by
    intro u v hu hv hp
    rcases hp.eq_one_or_self_of_dvd u ⟨v, rfl⟩ with h1 | hself
    · omega
    · have hlt : u * 1 < u * v := Nat.mul_lt_mul_of_pos_left hv (by omega)
      omega
  constructor
  · intro m₂ h N r hdvd
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨?_, ?_⟩
    · rw [Int.modEq_zero_iff_dvd]
      exact ⟨c * r, by rw [hc]; ring⟩
    · intro hm₂
      refine ⟨c * r, ?_⟩
      have hm2q : (m₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm₂
      have hcQ : (h : ℚ) * (N : ℚ) = (m₂ : ℚ) * (c : ℚ) := by exact_mod_cast hc
      push_cast
      rw [hcQ]
      field_simp [hm2q]
  · intro a b m₁ m₂ ha hb hm₁ hm₂ lam₁ lam₂
    have h1 := hcomp a m₁ ha hm₁
    have h2 := hcomp b m₂ hb hm₂
    refine ⟨h1, h2, ?_⟩
    simp [h1, h2]

/-! ## Section 3: CFZ 2-Swap Algebraic Telescoping & Local Euler Factor Identities -/

/-- Exact prime-power summand `φ*(p^b) * loc_p(z; b)` in the CFZ 2-swap divisor sum
(where `z` stands for `p^{-s}`), written without natural-number subtraction. -/
def cfzLocalTerm {K : Type*} [Field K] (p z : K) : ℕ → K
  | 0 => (1 - 2 / p + z / p) / ((1 - z) * (1 - 1 / p) ^ 2)
  | 1 => (p - 2) * ((p / (p - 1)) ^ 2 * (z - 1 / p) / (1 - z))
  | b + 2 =>
      ((p - 1) ^ 2 * p ^ b) *
        ((p / (p - 1)) ^ 2 * (z ^ (b + 2) - z ^ (b + 1) / p) / (1 - z))

/-- Exact local Euler factor identity linking the CFZ 2-swap local factor at odd `p` to the
Hardy–Littlewood singular-series Euler factor:
`(1 - 2/p + z/p) / ((1 - z) * (1 - 1/p)^2) = (1 - 1/(p - 1)^2) * (1 + ((p - 1)/(p - 2)) * (z / (1 - z)))`. -/
theorem cfz_local_euler_factor_identity {K : Type*} [Field K] {p z : K}
    (hp0 : p ≠ 0) (hp1 : p - 1 ≠ 0) (hp2 : p - 2 ≠ 0) (hz1 : 1 - z ≠ 0) :
    (1 - 2 / p + z / p) / ((1 - z) * (1 - 1 / p) ^ 2) =
      (1 - 1 / (p - 1) ^ 2) * (1 + ((p - 1) / (p - 2)) * (z / (1 - z))) := by
  have h1p : (1 : K) - 1 / p ≠ 0 := by
    have heq : (1 : K) - 1 / p = (p - 1) / p := by field_simp [hp0]
    rw [heq]
    exact div_ne_zero hp1 hp0
  field_simp [hp0, hp1, hp2, hz1, h1p]
  ring

/-- Exact `A_p^{swap}` Euler-factor simplification over any field `K`:
`(1 - z/p) * (1 - 2/p + z/p) / (1 - 1/p)^2 = 1 - (1 - z)^2 / (p - 1)^2`. -/
theorem cfz_swap_euler_algebra {K : Type*} [Field K] {p : K} (z : K)
    (hp0 : p ≠ 0) (hp1 : p - 1 ≠ 0) :
    (1 - z / p) * (1 - 2 / p + z / p) / (1 - 1 / p) ^ 2 =
      1 - (1 - z) ^ 2 / (p - 1) ^ 2 := by
  have h1p : (1 : K) - 1 / p ≠ 0 := by
    have heq : (1 : K) - 1 / p = (p - 1) / p := by field_simp [hp0]
    rw [heq]
    exact div_ne_zero hp1 hp0
  field_simp [hp0, hp1, h1p]
  ring

/-- Exact `p = 2` local factor identity:
`(1 - 2/2 + z/2) / ((1 - z) * (1 - 1/2)^2) = 2 * z / (1 - z)`, matching
`A_2^{swap}(s) / ((1 - z) * (1 - z/2))`. -/
theorem cfz_swap_local_factor_p2 {K : Type*} [Field K] {z : K}
    (h2 : (2 : K) ≠ 0) (hz1 : 1 - z ≠ 0) :
    ((1 - 2 / (2 : K) + z / 2) / ((1 - z) * (1 - 1 / 2) ^ 2) = 2 * z / (1 - z)) ∧
    (1 - z / 2 ≠ 0 →
      (1 - (1 - z) ^ 2 / ((2 : K) - 1) ^ 2) / ((1 - z) * (1 - z / 2)) = 2 * z / (1 - z)) := by
  have h21 : (2 : K) - 1 ≠ 0 := by
    have : (2 : K) - 1 = 1 := by ring
    rw [this]
    exact one_ne_zero
  have h12 : (1 : K) - 1 / 2 ≠ 0 := by
    have : (1 : K) - 1 / 2 = 1 / 2 := by field_simp [h2]; ring
    rw [this]
    exact div_ne_zero one_ne_zero h2
  refine ⟨by field_simp [h2, hz1, h12]; ring, ?_⟩
  intro hz2
  have h2z : (2 : K) - z ≠ 0 := by
    intro h
    apply hz2
    have hzeq : z = 2 := (sub_eq_zero.mp h).symm
    rw [hzeq]
    field_simp [h2]
    ring
  field_simp [h2, hz1, h21, hz2, h2z]
  ring

/-- Exact `b = 0` plus `b = 1` cancellation in the CFZ prime-power sum:
for every `p ≠ 0, 1` and `z ≠ 1`, `cfzLocalTerm p z 0 + cfzLocalTerm p z 1 = (p * z) / (1 - z)`. -/
theorem cfz_prime_power_b0_plus_b1 {K : Type*} [Field K] {p z : K}
    (hp0 : p ≠ 0) (hp1 : p - 1 ≠ 0) (hz1 : 1 - z ≠ 0) :
    cfzLocalTerm p z 0 + cfzLocalTerm p z 1 = (p * z) / (1 - z) := by
  have h1p : (1 : K) - 1 / p ≠ 0 := by
    have heq : (1 : K) - 1 / p = (p - 1) / p := by field_simp [hp0]
    rw [heq]
    exact div_ne_zero hp1 hp0
  unfold cfzLocalTerm
  field_simp [hp0, hp1, hz1, h1p]
  ring

/-- Exact telescoping summand identity for `b ≥ 2`:
`cfzLocalTerm p z (b + 2) = ((p * z)^(b + 2) - (p * z)^(b + 1)) / (1 - z)`. -/
theorem cfz_prime_power_higher_term {K : Type*} [Field K] {p z : K}
    (hp0 : p ≠ 0) (hp1 : p - 1 ≠ 0) (hz1 : 1 - z ≠ 0) (b : ℕ) :
    cfzLocalTerm p z (b + 2) = ((p * z) ^ (b + 2) - (p * z) ^ (b + 1)) / (1 - z) := by
  unfold cfzLocalTerm
  field_simp [hp0, hp1, hz1]
  ring

/-- Exact CFZ prime-power telescoping theorem for general `p ≠ 0, 1` (in particular every odd
prime `p ≥ 3`) and every exponent `a ≥ 1`, proved by induction on `a`:
1. `∑_{b=0}^{a} cfzLocalTerm p z b = (p * z)^a / (1 - z)`,
2. Dividing by `φ(p^a) = (p - 1) * p^(a - 1)` yields `(p / (p - 1)) * (z^a / (1 - z))`. -/
theorem cfz_prime_power_telescoping_odd_p {K : Type*} [Field K] {p z : K}
    (hp0 : p ≠ 0) (hp1 : p - 1 ≠ 0) (hz1 : 1 - z ≠ 0) {a : ℕ} (ha : 1 ≤ a) :
    (∑ b ∈ Finset.range (a + 1), cfzLocalTerm p z b = (p * z) ^ a / (1 - z)) ∧
    ((∑ b ∈ Finset.range (a + 1), cfzLocalTerm p z b) / ((p - 1) * p ^ (a - 1)) =
      (p / (p - 1)) * (z ^ a / (1 - z))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have hsum : ∀ n : ℕ,
      ∑ b ∈ Finset.range (n + 2), cfzLocalTerm p z b = (p * z) ^ (n + 1) / (1 - z) := by
    intro n
    induction n with
    | zero =>
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simpa [pow_one] using cfz_prime_power_b0_plus_b1 hp0 hp1 hz1
    | succ k ih =>
        rw [Finset.sum_range_succ, ih, cfz_prime_power_higher_term hp0 hp1 hz1 k]
        ring
  have hm := hsum m
  refine ⟨hm, ?_⟩
  rw [hm]
  simp only [Nat.add_sub_cancel]
  have hpm : p ^ m ≠ 0 := pow_ne_zero m hp0
  field_simp [hp0, hp1, hz1, hpm]
  ring

/-- Exact CFZ prime-power telescoping theorem at `p = 2` for every `a ≥ 1`:
`cfzLocalTerm 2 z 0 = 2 * z / (1 - z)`, `cfzLocalTerm 2 z 1 = 0` (`φ*(2) = 0`), and
`(∑_{b=0}^{a} cfzLocalTerm 2 z b) / 2^(a - 1) = 2 * (z^a / (1 - z))`. -/
theorem cfz_prime_power_telescoping_p2 {K : Type*} [Field K] {z : K}
    (h2 : (2 : K) ≠ 0) (hz1 : 1 - z ≠ 0) {a : ℕ} (ha : 1 ≤ a) :
    (cfzLocalTerm (2 : K) z 0 = 2 * z / (1 - z)) ∧
    (cfzLocalTerm (2 : K) z 1 = 0) ∧
    ((∑ b ∈ Finset.range (a + 1), cfzLocalTerm (2 : K) z b) / ((2 : K) ^ (a - 1)) =
      2 * (z ^ a / (1 - z))) := by
  have h21 : (2 : K) - 1 ≠ 0 := by
    have : (2 : K) - 1 = 1 := by ring
    rw [this]
    exact one_ne_zero
  have htel := (cfz_prime_power_telescoping_odd_p (p := (2 : K)) h2 h21 hz1 ha).2
  have hsub21 : (2 : K) - 1 = 1 := by ring
  refine ⟨(cfz_swap_local_factor_p2 h2 hz1).1, ?_, ?_⟩
  · unfold cfzLocalTerm
    have : (2 : K) - 2 = 0 := by ring
    rw [this, zero_mul]
  · simpa [hsub21] using htel

/-- Exact residue normalization at `s = 0` (`z = 1`): every local factor in the CFZ 2-swap Euler
product (`2 * (1 - 1/2)`, `(p / (p - 1)) * (1 - 1/p)`, and `A_p^{swap}(0)`) equals `1`. -/
theorem cfz_residue_local_factors_at_zero {K : Type*} [Field K] {p : K}
    (h2 : (2 : K) ≠ 0) (hp0 : p ≠ 0) (hp1 : p - 1 ≠ 0) :
    ((2 : K) * (1 - 1 / 2) = 1) ∧
    ((p / (p - 1)) * (1 - 1 / p) = 1) ∧
    (1 - (1 - (1 : K)) ^ 2 / (p - 1) ^ 2 = 1) ∧
    ((1 - 1 / p) * (1 - 2 / p + 1 / p) / (1 - 1 / p) ^ 2 = 1) := by
  have h1p : (1 : K) - 1 / p ≠ 0 := by
    have heq : (1 : K) - 1 / p = (p - 1) / p := by field_simp [hp0]
    rw [heq]
    exact div_ne_zero hp1 hp0
  refine ⟨by field_simp [h2]; ring,
    by field_simp [hp0, hp1],
    by simp,
    by field_simp [hp0, hp1, h1p]; ring⟩

/-- Exact algebraic impostor collapse and `w_-` prime-pair annihilation underlying the parity
circularity of `R_par`:
1. Any zero-Goldbach weight `f` (`f(m) f(N - m) = 0` on `S`) annihilates every weighted binary
   correlation `∑_{m ∈ S} f(m) f(N - m) w(m) = 0`, collapsing `G - c * D₀^2` identically to `-c * D₀^2`;
2. On any set `S` where `λ ≡ -1` (all primes), `1 - λ(p) λ(q) = 0` for all `p, q ∈ S` and
   `∑_{p ∈ S} λ(p) w(p) = - ∑_{p ∈ S} w(p)`. -/
theorem cfz_parity_impostor_collapse_and_wminus_kill {R : Type*} [CommRing R]
    (N : ℕ) (S : Finset ℕ) (f lam w : ℕ → R) (G c D₀ : R) :
    ((∀ m ∈ S, f m * f (N - m) = 0) → ∑ m ∈ S, f m * f (N - m) * w m = 0) ∧
    (G = 0 → G - c * D₀ ^ 2 = -(c * D₀ ^ 2)) ∧
    ((∀ p ∈ S, lam p = -1) →
      (∀ p ∈ S, ∀ q ∈ S, 1 - lam p * lam q = 0) ∧
      (∑ p ∈ S, lam p * w p = -(∑ p ∈ S, w p))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hf
    refine Finset.sum_eq_zero (fun m hm => ?_)
    rw [hf m hm, zero_mul]
  · intro hG
    rw [hG, zero_sub]
  · intro hlam
    refine ⟨fun p hp q hq => by rw [hlam p hp, hlam q hq]; ring, ?_⟩
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [hlam p hp]
    ring

/-! ## Section 4: Sharp Variational `L^∞` & Boolean Sub-Prime Density Cliffs in `H_{N^θ}^perp` -/

/-- Exact rescaling isomorphism linking non-negative `L^∞` ceilings `M > 1` and equidistributed
Boolean sub-prime deletion fractions `δ ∈ (0, 1)`:
`δ = 1 - 1 / M ↔ M = 1 / (1 - δ)`, strict order isomorphism in both directions, and exact
correspondence of the Selberg lower bounds `2 / (2 - θ) ↔ θ / 2` and `4 / (4 - θ) ↔ θ / 4`. -/
theorem hdperp_rescaling_isomorphism :
    (∀ M δ : ℝ, 1 < M → 0 < δ → δ < 1 →
      (δ = 1 - 1 / M ↔ M = 1 / (1 - δ))) ∧
    (∀ M₁ M₂ : ℝ, 1 < M₁ → 1 < M₂ →
      (M₁ < M₂ ↔ 1 - 1 / M₁ < 1 - 1 / M₂)) ∧
    (∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ < 1 → 0 < δ₂ → δ₂ < 1 →
      (δ₁ < δ₂ ↔ 1 / (1 - δ₁) < 1 / (1 - δ₂))) ∧
    (∀ θ : ℝ, 0 < θ → θ < 2 →
      1 - 1 / (2 / (2 - θ)) = θ / 2 ∧ 1 - 1 / (4 / (4 - θ)) = θ / 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M δ hM hδ0 hδ1
    have hMne : M ≠ 0 := by linarith
    have h1δ : 1 - δ ≠ 0 := by linarith
    constructor
    · intro h
      have h1 : 1 - δ = 1 / M := by linarith
      rw [h1]
      field_simp [hMne]
    · intro h
      rw [h]
      field_simp [h1δ]
      ring
  · intro M₁ M₂ h1 h2
    have h1p : 0 < M₁ := by linarith
    have h2p : 0 < M₂ := by linarith
    constructor
    · intro hlt
      have : 1 / M₂ < 1 / M₁ := one_div_lt_one_div_of_lt h1p hlt
      linarith
    · intro hlt
      have hinv : 1 / M₂ < 1 / M₁ := by linarith
      exact (one_div_lt_one_div h2p h1p).mp hinv
  · intro δ₁ δ₂ _ h1 _ h2
    have h1p : 0 < 1 - δ₁ := by linarith
    have h2p : 0 < 1 - δ₂ := by linarith
    constructor
    · intro hlt
      exact one_div_lt_one_div_of_lt h2p (by linarith)
    · intro hlt
      have := (one_div_lt_one_div h1p h2p).mp hlt
      linarith
  · intro θ hθ0 hθ2
    have h2 : 2 - θ ≠ 0 := by linarith
    have h4 : 4 - θ ≠ 0 := by linarith
    exact ⟨by field_simp [h2]; ring, by field_simp [h4]; ring⟩

/-- Exact Selberg one-sided and two-sided variational lower bounds for all `θ ∈ (0, 1]`:
1. One-sided: `(2 / θ) K₀ ≤ M₁ (2 / θ - 1) K₀` forces `2 / (2 - θ) ≤ M₁` and `θ / 2 ≤ 1 - 1 / M₁`;
2. Two-sided: `(4 / θ) K₀ ≤ M₂ (4 / θ - 1) K₀` forces `4 / (4 - θ) ≤ M₂` and `θ / 4 ≤ 1 - 1 / M₂`;
3. Strict ordering `4 / (4 - θ) < 2 / (2 - θ)` and `θ / 4 < θ / 2`. -/
theorem hdperp_selberg_lower_bounds {θ K₀ M₁ M₂ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hK₀ : 0 < K₀) :
    ((2 / θ) * K₀ ≤ M₁ * ((2 / θ - 1) * K₀) →
      2 / (2 - θ) ≤ M₁ ∧ θ / 2 ≤ 1 - 1 / M₁) ∧
    ((4 / θ) * K₀ ≤ M₂ * ((4 / θ - 1) * K₀) →
      4 / (4 - θ) ≤ M₂ ∧ θ / 4 ≤ 1 - 1 / M₂) ∧
    (4 / (4 - θ) < 2 / (2 - θ) ∧ θ / 4 < θ / 2) := by
  have hθne : θ ≠ 0 := ne_of_gt hθ0
  have h2p : 0 < 2 - θ := by linarith
  have h4p : 0 < 4 - θ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro h1
    have h1' : 2 / θ ≤ M₁ * (2 / θ - 1) := by
      have : (2 / θ) * K₀ ≤ (M₁ * (2 / θ - 1)) * K₀ := by linarith
      exact le_of_mul_le_mul_right this hK₀
    have hmul := mul_le_mul_of_nonneg_right h1' (le_of_lt hθ0)
    have hl : (2 / θ) * θ = 2 := by field_simp [hθne]
    have hr : M₁ * (2 / θ - 1) * θ = M₁ * (2 - θ) := by field_simp [hθne]
    have hM : 2 / (2 - θ) ≤ M₁ := by
      rw [div_le_iff₀ h2p]
      linarith
    have hMpos : 0 < M₁ := lt_of_lt_of_le (by positivity) hM
    have hinv : 1 / M₁ ≤ (2 - θ) / 2 := by
      have := one_div_le_one_div_of_le (show (0 : ℝ) < 2 / (2 - θ) by positivity) hM
      have h2ne : 2 - θ ≠ 0 := ne_of_gt h2p
      have heq : 1 / (2 / (2 - θ)) = (2 - θ) / 2 := by field_simp [h2ne]
      linarith
    exact ⟨hM, by linarith⟩
  · intro h2
    have h2' : 4 / θ ≤ M₂ * (4 / θ - 1) := by
      have : (4 / θ) * K₀ ≤ (M₂ * (4 / θ - 1)) * K₀ := by linarith
      exact le_of_mul_le_mul_right this hK₀
    have hmul := mul_le_mul_of_nonneg_right h2' (le_of_lt hθ0)
    have hl : (4 / θ) * θ = 4 := by field_simp [hθne]
    have hr : M₂ * (4 / θ - 1) * θ = M₂ * (4 - θ) := by field_simp [hθne]
    have hM : 4 / (4 - θ) ≤ M₂ := by
      rw [div_le_iff₀ h4p]
      linarith
    have hinv : 1 / M₂ ≤ (4 - θ) / 4 := by
      have := one_div_le_one_div_of_le (show (0 : ℝ) < 4 / (4 - θ) by positivity) hM
      have h4ne : 4 - θ ≠ 0 := ne_of_gt h4p
      have heq : 1 / (4 / (4 - θ)) = (4 - θ) / 4 := by field_simp [h4ne]
      linarith
    exact ⟨hM, by linarith⟩
  · refine ⟨?_, by linarith⟩
    rw [div_lt_div_iff₀ h4p h2p]
    linarith

/-- General finite-sum two-sided Selberg `L^∞` lower bound WITHOUT assuming non-negativity:
for any arbitrarily signed zero-Goldbach weight (`f(p) * f(N - p) = 0` on `G_minus`) bounded by
`|f| ≤ M`, pairing each Goldbach pair via `|f(p) + f(N - p)| ≤ M` and weighting non-Goldbach
primes by nonnegative `w` of total mass `(4 / θ - 2) * K₀` forces `4 / (4 - θ) ≤ M`. -/
theorem hdperp_selberg_finite_sum_two_sided_bound {ι : Type*}
    (G_minus NonG : Finset ι) (w f f_ref : ι → ℝ) {K₀ θ M : ℝ}
    (hw : ∀ i ∈ NonG, 0 ≤ w i)
    (hG : ∀ i ∈ G_minus, f i * f_ref i = 0 ∧ |f i| ≤ M ∧ |f_ref i| ≤ M)
    (hNonG : ∀ i ∈ NonG, |f i| ≤ M)
    (hK₀ : 0 < K₀) (hθ0 : 0 < θ) (hθ2 : θ < 2)
    (hcard : (G_minus.card : ℝ) = K₀)
    (hwsum : ∑ i ∈ NonG, w i = (4 / θ - 2) * K₀)
    (hlb : (4 / θ) * K₀ ≤ |(∑ i ∈ G_minus, (f i + f_ref i)) + ∑ i ∈ NonG, f i * w i|) :
    4 / (4 - θ) ≤ M := by
  have htri : |(∑ i ∈ G_minus, (f i + f_ref i)) + ∑ i ∈ NonG, f i * w i| ≤
      |∑ i ∈ G_minus, (f i + f_ref i)| + |∑ i ∈ NonG, f i * w i| := abs_add_le _ _
  have h1 : |∑ i ∈ G_minus, (f i + f_ref i)| ≤ K₀ * M := by
    calc
      |∑ i ∈ G_minus, (f i + f_ref i)|
          ≤ ∑ i ∈ G_minus, |f i + f_ref i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ G_minus, M := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            rcases hG i hi with ⟨hzero, hf1, hf2⟩
            rcases mul_eq_zero.mp hzero with h0 | h0
            · simpa [h0] using hf2
            · simpa [h0] using hf1
      _ = (G_minus.card : ℝ) * M := by simp
      _ = K₀ * M := by rw [hcard]
  have h2 : |∑ i ∈ NonG, f i * w i| ≤ M * ((4 / θ - 2) * K₀) := by
    calc
      |∑ i ∈ NonG, f i * w i|
          ≤ ∑ i ∈ NonG, |f i * w i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ NonG, M * w i := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            rw [abs_mul, abs_of_nonneg (hw i hi)]
            exact mul_le_mul_of_nonneg_right (hNonG i hi) (hw i hi)
      _ = M * ∑ i ∈ NonG, w i := (Finset.mul_sum NonG w M).symm
      _ = M * ((4 / θ - 2) * K₀) := by rw [hwsum]
  have hcomb : (4 / θ) * K₀ ≤ M * ((4 / θ - 1) * K₀) := by linarith
  have hdiv : 4 / θ ≤ M * (4 / θ - 1) := by
    have : (4 / θ) * K₀ ≤ (M * (4 / θ - 1)) * K₀ := by linarith
    exact le_of_mul_le_mul_right this hK₀
  have hθne : θ ≠ 0 := ne_of_gt hθ0
  have h4p : 0 < 4 - θ := by linarith
  have hmul := mul_le_mul_of_nonneg_right hdiv (le_of_lt hθ0)
  have hl : (4 / θ) * θ = 4 := by field_simp [hθne]
  have hr : M * (4 / θ - 1) * θ = M * (4 - θ) := by field_simp [hθne]
  rw [div_le_iff₀ h4p]
  linarith

/-- Exact zero-gap closure at full Elliott–Halberstam `θ = 1` on BOTH one-sided and two-sided
setups, together with the exact GRH (`θ = 1/2`) intermediate variational bands:
- Full EH `θ = 1`: `2 / (2 - 1) = 2` (`δ_U^* = 1/2`) and `4 / (4 - 1) = 4/3` (`δ_two^* = 1/4`);
- GRH `θ = 1/2`: one-sided `[4/3, 2]` / `[1/4, 1/2]` (gap `2/3`, `1/4`), two-sided `[8/7, 4/3]` /
  `[1/8, 1/4]` (gap `4/21`, `1/8`). -/
theorem hdperp_zero_gap_at_full_eh :
    (2 / (2 - (1 : ℚ)) = 2 ∧ (1 : ℚ) / 2 = 1 - 1 / 2) ∧
    (4 / (4 - (1 : ℚ)) = 4 / 3 ∧ (1 : ℚ) / 4 = 1 - 1 / (4 / 3)) ∧
    (∀ M : ℝ, 2 / (2 - 1) ≤ M → M ≤ 2 → M = 2) ∧
    (∀ M : ℝ, 4 / (4 - 1) ≤ M → M ≤ 4 / 3 → M = 4 / 3) ∧
    (2 / (2 - (1 / 2 : ℚ)) = 4 / 3 ∧ (2 : ℚ) - 4 / 3 = 2 / 3 ∧
      4 / (4 - (1 / 2 : ℚ)) = 8 / 7 ∧ (4 / 3 : ℚ) - 8 / 7 = 4 / 21 ∧
      (1 / 2 : ℚ) - 1 / 4 = 1 / 4 ∧ (1 / 4 : ℚ) - 1 / 8 = 1 / 8) := by
  refine ⟨by norm_num, by norm_num, fun M h1 h2 => by linarith,
    fun M h1 h2 => by linarith, by norm_num⟩

/-- Shared critical Buchstab switch theorem: for every `θ > 0` and `ω > θ`, ALL FOUR upper-bound
transitions (one-sided `M`, two-sided `M`, one-sided `δ`, two-sided `δ`) coincide identically at
`ω = 2 * θ`, and the rough witness strictly beats the Liouville witness iff `2 * θ < ω`. -/
theorem hdperp_shared_critical_buchstab_switch {ω θ : ℝ} (hθ : 0 < θ) (hω : θ < ω) :
    (ω / (ω - θ) = 2 ↔ ω = 2 * θ) ∧
    (2 * ω / (2 * ω - θ) = 4 / 3 ↔ ω = 2 * θ) ∧
    (θ / ω = 1 / 2 ↔ ω = 2 * θ) ∧
    (θ / (2 * ω) = 1 / 4 ↔ ω = 2 * θ) ∧
    (ω / (ω - θ) < 2 ↔ 2 * θ < ω) ∧
    (2 * ω / (2 * ω - θ) < 4 / 3 ↔ 2 * θ < ω) := by
  have hωp : 0 < ω := by linarith
  have h1p : 0 < ω - θ := by linarith
  have h2p : 0 < 2 * ω - θ := by linarith
  have h1ne : ω - θ ≠ 0 := ne_of_gt h1p
  have h2ne : 2 * ω - θ ≠ 0 := ne_of_gt h2p
  have hωne : ω ≠ 0 := ne_of_gt hωp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_eq_iff h1ne]; constructor <;> intro h <;> linarith
  · rw [div_eq_iff h2ne]; constructor <;> intro h <;> linarith
  · rw [div_eq_iff hωne]; constructor <;> intro h <;> linarith
  · have h2ωne : 2 * ω ≠ 0 := by linarith
    rw [div_eq_iff h2ωne]; constructor <;> intro h <;> linarith
  · rw [div_lt_iff₀ h1p]; constructor <;> intro h <;> linarith
  · rw [div_lt_iff₀ h2p]; constructor <;> intro h <;> linarith

/-- Exact rescaling and strict two-sided-vs-one-sided advantage of the unconditional rough
witnesses (`R_U` and `A_rough_2`) for all `0 < θ < ω`. -/
theorem hdperp_rough_witness_rescaling_exact {ω θ : ℝ} (hθ : 0 < θ) (hω : θ < ω) :
    (1 - 1 / (ω / (ω - θ)) = θ / ω) ∧
    (1 - 1 / (2 * ω / (2 * ω - θ)) = θ / (2 * ω)) ∧
    (2 * ω / (2 * ω - θ) < ω / (ω - θ)) ∧
    (θ / (2 * ω) < θ / ω) := by
  have hωp : 0 < ω := by linarith
  have h1p : 0 < ω - θ := by linarith
  have h2p : 0 < 2 * ω - θ := by linarith
  have hωne : ω ≠ 0 := ne_of_gt hωp
  have h1ne : ω - θ ≠ 0 := ne_of_gt h1p
  have h2ne : 2 * ω - θ ≠ 0 := ne_of_gt h2p
  refine ⟨by field_simp [hωne, h1ne]; ring,
    by field_simp [hωne, h2ne]; ring, ?_, ?_⟩
  · rw [div_lt_div_iff₀ h2p h1p]
    nlinarith
  · rw [div_lt_div_iff₀ (show 0 < 2 * ω by linarith) hωp]
    nlinarith

/-- Exact probability, balanced deletion, and coupling identities for the strictly Boolean
Liouville-coupled witness `A_quarter`:
1. For `λ ∈ {-1, 1}`, `3/4 + (1/4) * λ ∈ {1/2, 1} ⊆ [0, 1]` and deletion `1 - p ∈ {0, 1/2}`;
2. Over any finite set `S` where `∑_{p ∈ S} λ(p) = 0`, average retention is exact `3/4` and
   average deletion is exact `1/4` (half of `A_half`'s `1/2`);
3. Exact coupling identity `(1/2) * 1 + (1/2) * (3/4 - 1/4) = 3/4 > 1/2`. -/
theorem hdperp_a_quarter_probability_bounds :
    (∀ lam : ℝ, (lam = 1 ∨ lam = -1) →
      (3 / 4 + (1 / 4) * lam = 1 ∨ 3 / 4 + (1 / 4) * lam = 1 / 2) ∧
      0 ≤ 3 / 4 + (1 / 4) * lam ∧ 3 / 4 + (1 / 4) * lam ≤ 1 ∧
      (1 - (3 / 4 + (1 / 4) * lam) = 0 ∨ 1 - (3 / 4 + (1 / 4) * lam) = 1 / 2)) ∧
    (∀ {ι : Type*} (S : Finset ι) (lam : ι → ℝ),
      ∑ p ∈ S, lam p = 0 →
        (∑ p ∈ S, (3 / 4 + (1 / 4) * lam p) = (3 / 4 : ℝ) * (S.card : ℝ)) ∧
        (∑ p ∈ S, (1 - (3 / 4 + (1 / 4) * lam p)) = (1 / 4 : ℝ) * (S.card : ℝ))) ∧
    ((1 / 2 : ℚ) * 1 + (1 / 2) * (3 / 4 - 1 / 4) = 3 / 4 ∧
      (1 / 2 : ℚ) < 3 / 4 ∧ (1 / 4 : ℚ) = (1 / 2) * (1 / 2)) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro lam hlam
    rcases hlam with rfl | rfl
    · refine ⟨Or.inl (by norm_num), by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · refine ⟨Or.inr (by norm_num), by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · intro ι S lam hbal
    have h1 : ∑ p ∈ S, (3 / 4 + (1 / 4) * lam p) = (3 / 4 : ℝ) * (S.card : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hbal, mul_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_comm]
    have h2 : ∑ p ∈ S, (1 - (3 / 4 + (1 / 4) * lam p)) = (1 / 4 : ℝ) * (S.card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, h1]
      ring
    exact ⟨h1, h2⟩

/-- Exact deterministic one-sided witness `f_U^{Sel}(q) = 1 + λ(N - q)` and its Boolean rescaling
`A_U^{Sel}` (`(1 + λ)/2`): pointwise `{0, 2}` and `{0, 1}` ranges, exact `L^1` preservation, and
exact `1/2` upper-half deletion when `λ` is balanced. -/
theorem hdperp_a_u_sel_deterministic_witness :
    (∀ lam : ℝ, (lam = 1 ∨ lam = -1) →
      (1 + lam = 2 ∨ 1 + lam = 0) ∧ 0 ≤ 1 + lam ∧ 1 + lam ≤ 2 ∧
      ((1 + lam) / 2 = 1 ∨ (1 + lam) / 2 = 0)) ∧
    (∀ {ι : Type*} (S : Finset ι) (lam : ι → ℝ),
      ∑ q ∈ S, lam q = 0 →
        (∑ q ∈ S, (1 + lam q) = (S.card : ℝ)) ∧
        (∑ q ∈ S, (1 - (1 + lam q) / 2) = (1 / 2 : ℝ) * (S.card : ℝ))) := by
  constructor
  · intro lam hlam
    rcases hlam with rfl | rfl
    · refine ⟨Or.inl (by norm_num), by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · refine ⟨Or.inr (by norm_num), by norm_num, by norm_num, Or.inr (by norm_num)⟩
  · intro ι S lam hbal
    have h1 : ∑ q ∈ S, (1 + lam q) = (S.card : ℝ) := by
      rw [Finset.sum_add_distrib, hbal, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ q ∈ S, (1 - (1 + lam q) / 2) = (1 / 2 : ℝ) * (S.card : ℝ) := by
      have hpt : ∀ q ∈ S, (1 : ℝ) - (1 + lam q) / 2 = 1 / 2 - (1 / 2) * lam q := by
        intro q _; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hbal, mul_zero,
        sub_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact ⟨h1, h2⟩

/-- Exact signed-vs-nonnegative dual denominator inequality (structural engine of Theorem 2.2):
for any finite index set `I` and any real dual weight `W : ι → ℝ`,
1. `∑_{i ∈ I} |W(i)| = ∑_{i ∈ I} max(0, W(i)) + ∑_{i ∈ I} max(0, -W(i))`,
2. `∑_{i ∈ I} W(i) = ∑_{i ∈ I} max(0, W(i)) - ∑_{i ∈ I} max(0, -W(i))`,
3. `∑_{i ∈ I} max(0, W(i)) ≤ ∑_{i ∈ I} |W(i)|`,
4. Strict inequality `∑_{i ∈ I} max(0, W(i)) < ∑_{i ∈ I} |W(i)|` holds iff `∃ i ∈ I, W(i) < 0`,
   and equality holds iff `∀ i ∈ I, 0 ≤ W(i)`. -/
theorem hdperp_signed_le_nonnegative_dual {ι : Type*} (I : Finset ι) (W : ι → ℝ) :
    (∑ i ∈ I, |W i| = (∑ i ∈ I, max 0 (W i)) + ∑ i ∈ I, max 0 (-W i)) ∧
    (∑ i ∈ I, W i = (∑ i ∈ I, max 0 (W i)) - ∑ i ∈ I, max 0 (-W i)) ∧
    (∑ i ∈ I, max 0 (W i) ≤ ∑ i ∈ I, |W i|) ∧
    (∑ i ∈ I, max 0 (W i) < ∑ i ∈ I, |W i| ↔ ∃ i ∈ I, W i < 0) ∧
    (∑ i ∈ I, max 0 (W i) = ∑ i ∈ I, |W i| ↔ ∀ i ∈ I, 0 ≤ W i) := by
  have habs_pt : ∀ x : ℝ, |x| = max 0 x + max 0 (-x) := by
    intro x
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, max_eq_right hx, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonpos hx, max_eq_left hx, max_eq_right (by linarith)]; ring
  have hval_pt : ∀ x : ℝ, x = max 0 x - max 0 (-x) := by
    intro x
    rcases le_total 0 x with hx | hx
    · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
  have habs : ∑ i ∈ I, |W i| = (∑ i ∈ I, max 0 (W i)) + ∑ i ∈ I, max 0 (-W i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => habs_pt (W i))
  have hval : ∑ i ∈ I, W i = (∑ i ∈ I, max 0 (W i)) - ∑ i ∈ I, max 0 (-W i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => hval_pt (W i))
  have hneg_nn : 0 ≤ ∑ i ∈ I, max 0 (-W i) :=
    Finset.sum_nonneg (fun i _ => le_max_left 0 _)
  have heq_iff : ∑ i ∈ I, max 0 (W i) = ∑ i ∈ I, |W i| ↔ ∀ i ∈ I, 0 ≤ W i := by
    rw [habs]
    constructor
    · intro h i hi
      have h0 : ∑ j ∈ I, max 0 (-W j) = 0 := by linarith
      have hi0 : max 0 (-W i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => le_max_left 0 _)).mp h0 i hi
      have : -W i ≤ 0 := by
        have := le_max_right (0 : ℝ) (-W i)
        linarith
      linarith
    · intro hall
      have h0 : ∑ i ∈ I, max 0 (-W i) = 0 :=
        Finset.sum_eq_zero (fun i hi => max_eq_left (by linarith [hall i hi]))
      linarith
  have hlt_iff : ∑ i ∈ I, max 0 (W i) < ∑ i ∈ I, |W i| ↔ ∃ i ∈ I, W i < 0 := by
    constructor
    · intro hlt
      by_contra hnone
      have hall : ∀ i ∈ I, 0 ≤ W i := by
        intro i hi
        by_contra hnotge
        exact hnone ⟨i, hi, lt_of_not_ge hnotge⟩
      have heq := heq_iff.mpr hall
      linarith
    · rintro ⟨i, hi, hlti⟩
      have hne : ∑ j ∈ I, max 0 (W j) ≠ ∑ j ∈ I, |W j| := by
        intro heq
        have := heq_iff.mp heq i hi
        linarith
      exact lt_of_le_of_ne (by linarith) hne
  exact ⟨habs, hval, by linarith, hlt_iff, heq_iff⟩

/-- Exact dual-ratio strict separation theorem (`M_{+, U}^* > M_{\pm, U}^*` on sign-changing
dual sieve weights `W^- ≠ 0`): for any positive numerator `N_W > 0` and positive denominator
`∑_{i ∈ I} max(0, W(i)) > 0`, the signed dual ratio is bounded by the non-negative dual ratio,
with strict inequality whenever `∃ i ∈ I, W(i) < 0` and equality whenever `∀ i ∈ I, 0 ≤ W(i)`. -/
theorem hdperp_dual_ratio_strict_separation {ι : Type*} (I : Finset ι) (W : ι → ℝ) {N_W : ℝ}
    (hN : 0 < N_W) (hD : 0 < ∑ i ∈ I, max 0 (W i)) :
    (N_W / (∑ i ∈ I, |W i|) ≤ N_W / (∑ i ∈ I, max 0 (W i))) ∧
    ((∃ i ∈ I, W i < 0) → N_W / (∑ i ∈ I, |W i|) < N_W / (∑ i ∈ I, max 0 (W i))) ∧
    ((∀ i ∈ I, 0 ≤ W i) → N_W / (∑ i ∈ I, |W i|) = N_W / (∑ i ∈ I, max 0 (W i))) := by
  have hinfo := hdperp_signed_le_nonnegative_dual I W
  refine ⟨div_le_div_of_nonneg_left (le_of_lt hN) hD hinfo.2.2.1, ?_, ?_⟩
  · intro hex
    exact div_lt_div_of_pos_left hN hD (hinfo.2.2.2.1.mpr hex)
  · intro hall
    rw [hinfo.2.2.2.2.mpr hall]

/-- Exact bounded-density affine bijection (`ν(a) = (M - a) / (M - 1)`, `U = M / (M - 1)`)
mapping the non-negative zero-Goldbach primal problem identically onto bounded-density prime
maximization, fixing average density `1` and satisfying `1 / U = 1 - 1 / M = δ`. -/
theorem hdperp_bounded_density_affine_bijection {M : ℝ} (hM : 1 < M) (a ν : ℝ) :
    ((0 ≤ a ∧ a ≤ M) ↔
      (0 ≤ (M - a) / (M - 1) ∧ (M - a) / (M - 1) ≤ M / (M - 1))) ∧
    (a = 0 ↔ (M - a) / (M - 1) = M / (M - 1)) ∧
    (a = 1 ↔ (M - a) / (M - 1) = 1) ∧
    (ν = (M - a) / (M - 1) ↔ a = M - (M - 1) * ν) ∧
    (1 / (M / (M - 1)) = 1 - 1 / M) := by
  have h1p : 0 < M - 1 := by linarith
  have h1ne : M - 1 ≠ 0 := ne_of_gt h1p
  have hMne : M ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ h1p, div_le_div_iff_of_pos_right h1p]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rw [div_eq_div_iff h1ne h1ne]
    constructor <;> intro h <;> nlinarith
  · rw [div_eq_iff h1ne]
    constructor <;> intro h <;> linarith
  · rw [eq_div_iff h1ne]
    constructor <;> intro h <;> linarith
  · field_simp [hMne, h1ne]

end NapIntegerParity
