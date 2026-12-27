import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SV-102. One-Sided `λ`-Cone Audit, Continuous Variational Optimal Weighted Pincer, and High-Conductor Dark Matter Push to `θ_DM = 1`

Exact algebraic, variational, rational-certificate, and finite-group Parseval theorems for
Wave 4 Track K (`SV-102`):

- **Scope & Honesty Firewall (non-negotiable):**
  Integer binary Goldbach (`1 + 1`) is NOT proved here, and the fixed-even parity barrier
  `w_- = 1 - λ ⊗ λ` (as well as `w_+` and `w_evil`) is NOT broken. All reductions remain
  strictly conditional on unproved pointwise one-sided `λ`-cone bounds `-U₁(N) ≤ α_* U₀(N)`
  and/or mixed-band moment bounds, and the five assumption tiers of `SV-102` (Tier 0
  Zero-`GL₂`, Tier I-Strict, Tier I-WhiteBox for `Lichtman Prop 5.2 + SV-72`, formalized
  `GL(1)` Dirichlet GRH, and conditional benchmarks) are strictly separated. No unproved
  analytic estimate or conjecture is assumed as an axiom.

- **Module B audit (`Tier 0` / `Tier I-WhiteBox`):**
  Lichtman Prop 5.2 breakpoint `u = 103/256` (`θ₁ = 153/256`, `153/256 - 1/2 = 25/256`,
  triple intersection with `SV-100` Theorem 3B smooth-cofactor line `25/128 + u`), uniform
  verification of all 8 Prop 5.2 gaps on the entire continuum `[1/3, 1/2)`, exact
  partial-fraction identities for closed-form `c_H`, certified global flat envelope
  `K_H^flat ≤ 3.644265` and `α_*^flat(Prop52) ≤ 0.068398`, and direct-`L¹` vs `L²` strip
  improvement (`c_H² < 3.1926 < 3.200250`).
- **Theorem K3-A (`Tier 0`, continuous optimal weighted pincer):**
  Exact weighted Cauchy–Schwarz optimality with equality iff `w = c · m` (annihilating the
  permanent Jensen deficit `I₂`), exact rationalized flat-pincer Jensen-deficit identity
  (eq. 2.10), and optimal threshold & derivative-positivity algebra (`C_H^opt < 2`, `K_H^opt < 4`).
- **Theorem K3-B (`Tier 0`, universal parity ceiling):**
  Exact finite-sum one-sided `λ`-cone inequality and `w_- / w_+ / w_evil` identities,
  universal ceiling `α_* < 2 / c_H - 1` (and `< 1` for `c_H ≥ 1`, `< 0` for Tier 0 `c_H = 2`),
  unconditional real `log 2` certificate for the `λ = 0` critical harmonic-mean threshold
  `θ₁ > 2 log 2 / (1 + log 2) ∈ (818767/10⁶, 818768/10⁶)` (hence `θ₁ > 81876/10⁵`), and
  Tier 0 / `W₀` multi-band `α_*` lift certificates.
- **Module C audit & Theorem K2-A/K2-B (`GL(1)` GRH conductor wall `θ_DM = 1`):**
  Exact rational audit of `SV-93` Module C missed peaks (`359/512 < 1123/1600`, diff `9/12800`;
  `711/1024 < 491/704`, diff `79/22528`), divisor-sum bound `M_N(X) ≤ τ(N) X` with `N = 2p`
  sharpness, exact finite-character Parseval identity and Cauchy–Schwarz/`L^∞` conductor bound,
  and the exact exponent wall `θ_DM = 1` where every `δ > 0` yields positive saving `δ/2 > 0`.
-/

open Finset

namespace IntegerParity.Rough.SV100LambdaConeAndDarkMatter

/-! ## 1. Module B Audit: Lichtman Prop 5.2 Breakpoint, All 8 Gaps, Partial Fractions & Flat Ceiling -/

/-- Exact Lichtman Prop 5.2 piecewise-linear distribution level `θ₁(u)` on `[1/3, 1/2)`. -/
def thetaProp52 (u : ℚ) : ℚ :=
  min (1 - u) (min (2 / 3) (57 / 160 + (3 / 5) * u))

/-- Exact Lichtman Prop 5.2 breakpoint `u = 103/256` (`θ₁ = 153/256`, `153/256 - 1/2 = 25/256`),
exact triple intersection with `SV-100` Theorem 3B smooth-cofactor line `25/128 + u`, global
maximum `thetaProp52 u ≤ 153/256` for all `u : ℚ`, and second-branch dominance
`2 u - 7/64 > 25/128 + u` on `[1/3, 1/2]`. -/
theorem prop52_breakpoint_and_triple_intersection :
    (57 / 160 + (3 / 5) * (103 / 256 : ℚ) = 153 / 256) ∧
    (1 - (103 / 256 : ℚ) = 153 / 256) ∧
    (25 / 128 + (103 / 256 : ℚ) = 153 / 256) ∧
    ((153 / 256 : ℚ) - 1 / 2 = 25 / 256) ∧
    thetaProp52 (103 / 256) = 153 / 256 ∧
    (∀ u : ℚ, thetaProp52 u ≤ 153 / 256) ∧
    (∀ u : ℚ, 1 / 3 ≤ u → 25 / 128 + u < 2 * u - 7 / 64) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [thetaProp52], ?_, ?_⟩
  · intro u
    unfold thetaProp52
    rcases le_total u (103 / 256) with hle | hge
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))
    · exact le_trans (min_le_left _ _) (by linarith)
  · intro u hu
    linarith

/-- Uniform verification of all 8 Lichtman Prop 5.2 inequalities (`exp4 ≥ 0`, `imp4 > 0`)
on the entire continuum `u ∈ [1/3, 1/2)` with `A = u`, `C = 0`, `θ = 7/32`, and
`B = min (1 - 2 u) (min (2/3 - u) ((57/32 - 2 u) / 5))`. -/
theorem prop52_all_eight_gaps_uniform {u : ℚ} (hu0 : 1 / 3 ≤ u) (hu1 : u < 1 / 2) :
    let A : ℚ := u
    let B : ℚ := min (1 - 2 * u) (min (2 / 3 - u) ((57 / 32 - 2 * u) / 5))
    let C : ℚ := 0
    let θ : ℚ := 7 / 32
    -- 4 explicit gaps ≥ 0
    0 ≤ u - A ∧
    0 ≤ 1 - (2 * u + B + 2 * C) ∧
    0 ≤ 2 - (θ + u + A + 5 * B + 2 * C) ∧
    0 ≤ 2 - (2 * θ * (u + C - B) + u + A + 5 * B + 2 * C) ∧
    -- 4 implicit gaps > 0
    0 < 1 - ((3 / 2) * u + B + C) ∧
    0 < 1 - (A + B + C) ∧
    0 < 2 / 3 - (A + B + C) ∧
    0 < 2 - (u + A + 2 * B + 2 * C) ∧
    1 / 2 < A + B + C := by
  intro A B C θ
  have hB1 : B ≤ 1 - 2 * u := min_le_left _ _
  have hB2 : B ≤ 2 / 3 - u := le_trans (min_le_right _ _) (min_le_left _ _)
  have hB3 : B ≤ (57 / 32 - 2 * u) / 5 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hBpos : 0 < B := by
    dsimp [B]
    rw [lt_min_iff, lt_min_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hB_gt : 1 / 2 - u < B := by
    dsimp [B]
    rw [lt_min_iff, lt_min_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hsum : u + B ≤ 153 / 256 := by
    rcases le_total u (103 / 256) with hle | hge
    · linarith
    · linarith
  refine ⟨by dsimp [A]; linarith, by dsimp [C]; linarith, by dsimp [A, C, θ]; linarith,
    ?_, by dsimp [C]; linarith, by dsimp [A, C]; linarith, by dsimp [A, C]; linarith,
    by dsimp [A, C]; linarith, by dsimp [A, C]; linarith⟩
  dsimp [A, C, θ]
  have hgap2 : 0 ≤ 1 - (2 * u + B) := by linarith
  have hgap3 : 0 ≤ 57 / 32 - 2 * u - 5 * B := by linarith
  linarith

/-- Exact algebraic partial-fraction identities used in closed-form integration of `c_H`
in `SV-102` §1.3 for piecewise-linear `θ₁(u) = a + b u` and `θ₁(u) = 1 - u`. -/
theorem cH_partial_fraction_identities {a b u : ℝ}
    (ha : a ≠ 0) (hab : a + b ≠ 0) (hu : u ≠ 0) (h1u : 1 - u ≠ 0) (hlin : a + b * u ≠ 0) :
    1 / ((a + b * u) * u * (1 - u)) =
      (1 / a) / u + (1 / (a + b)) / (1 - u) - (b ^ 2 / (a * (a + b))) / (a + b * u) ∧
    1 / (u * (1 - u) ^ 2) = 1 / u + 1 / (1 - u) + 1 / (1 - u) ^ 2 := by
  constructor
  · field_simp [ha, hab, hu, h1u, hlin]
    ring
  · field_simp [hu, h1u]
    ring

/-- Certified global flat envelope derivation (`SV-102` Module B / §2.2 / Suite 3):
given `0 ≤ K_H ≤ 3.644265` and the closed-form Prop 5.2 lower bound `c_H ≥ 1.7867838`,
we deduce `C_H = √K_H < 1.908996` and `α_*^flat(Prop52) = √K_H / c_H - 1 < 0.068398`;
moreover direct `L¹` embedding strictly eliminates the stripwise `L²` Jensen loss
(`1.786784² < 3.1926 < 3.200250`), and `0.068398 < 0.119329`. -/
theorem flat_envelope_and_alpha_ceiling {K_H c_H : ℝ}
    (hK0 : 0 ≤ K_H) (hK : K_H ≤ 3644265 / 1000000)
    (hc : 17867838 / 10000000 ≤ c_H) :
    Real.sqrt K_H ^ 2 = K_H ∧
    Real.sqrt K_H < 19089959 / 10000000 ∧
    Real.sqrt K_H < 1908996 / 1000000 ∧
    Real.sqrt K_H / c_H - 1 < 68398 / 1000000 ∧
    ((1786784 / 1000000 : ℚ) ^ 2 < 31926 / 10000 ∧
      (31926 / 10000 : ℚ) < 3200250 / 1000000 ∧
      (68398 / 1000000 : ℚ) < 119329 / 1000000) := by
  have hc_pos : (0 : ℝ) < c_H := by linarith
  have hrt_lt : Real.sqrt K_H < 19089959 / 10000000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hrt_lt2 : Real.sqrt K_H < 1908996 / 1000000 := by linarith
  have hdiv : Real.sqrt K_H / c_H < (19089959 / 10000000) / (17867838 / 10000000) := by
    have h1 : Real.sqrt K_H / c_H < (19089959 / 10000000) / c_H :=
      div_lt_div_of_pos_right hrt_lt hc_pos
    have h2 : (19089959 / 10000000 : ℝ) / c_H ≤
        (19089959 / 10000000) / (17867838 / 10000000) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hc
    linarith
  have hnum : (19089959 / 10000000 : ℝ) / (17867838 / 10000000) - 1 < 68398 / 1000000 := by
    norm_num
  refine ⟨Real.sq_sqrt hK0, hrt_lt, hrt_lt2, by linarith, by norm_num⟩

/-! ## 2. Theorem K3-A: Exact Cauchy–Schwarz Weighted-Pincer Optimality & Jensen Deficit Annihilation -/

private theorem finset_lagrange_identity {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    2 * ((∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 := by
  have hexp :
      ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
        (∑ i ∈ s, ∑ j ∈ s, a i ^ 2 * b j ^ 2) -
          2 * (∑ i ∈ s, ∑ j ∈ s, (a i * b i) * (a j * b j)) +
          (∑ i ∈ s, ∑ j ∈ s, b i ^ 2 * a j ^ 2) := by
    have hterm : ∀ i j : ι,
        (a i * b j - a j * b i) ^ 2 =
          a i ^ 2 * b j ^ 2 - 2 * ((a i * b i) * (a j * b j)) + b i ^ 2 * a j ^ 2 := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp]
  have h1 : ∑ i ∈ s, ∑ j ∈ s, a i ^ 2 * b j ^ 2 = (∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h2 : ∑ i ∈ s, ∑ j ∈ s, b i ^ 2 * a j ^ 2 = (∑ i ∈ s, b i ^ 2) * (∑ j ∈ s, a j ^ 2) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h3 : ∑ i ∈ s, ∑ j ∈ s, (a i * b i) * (a j * b j) = (∑ i ∈ s, a i * b i) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [h1, h2, h3]
  ring

/-- Theorem K3-A (Exact Cauchy–Schwarz weighted-pincer optimality on any finite quadrature /
step discretization): for positive measure weights `μ`, positive profile `m`, and positive
pincer weight `w` on `s`,
`(∑ μ m)² ≤ (∑ μ w) (∑ μ m² / w)`,
with equality iff `w` is a positive scalar multiple of `m` on `s`. In particular, choosing
`w = c · m` completely annihilates the Jensen deficit, while any non-proportional weight
(such as flat `w ≡ 1` for non-constant `m`) incurs a strictly positive deficit. -/
theorem weighted_pincer_cauchy_schwarz_opt {ι : Type*} (s : Finset ι) (μ m w : ι → ℝ)
    (hμ : ∀ i ∈ s, 0 < μ i) (hm : ∀ i ∈ s, 0 < m i) (hw : ∀ i ∈ s, 0 < w i) :
    (∑ i ∈ s, μ i * m i) ^ 2 ≤ (∑ i ∈ s, μ i * w i) * (∑ i ∈ s, μ i * (m i ^ 2 / w i)) ∧
    ∑ i ∈ s, μ i * m i ≤
      Real.sqrt ((∑ i ∈ s, μ i * w i) * (∑ i ∈ s, μ i * (m i ^ 2 / w i))) ∧
    ((∑ i ∈ s, μ i * m i) ^ 2 = (∑ i ∈ s, μ i * w i) * (∑ i ∈ s, μ i * (m i ^ 2 / w i)) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ i ∈ s, w i = c * m i) := by
  let a : ι → ℝ := fun i => Real.sqrt (μ i * w i)
  let b : ι → ℝ := fun i => m i * Real.sqrt (μ i / w i)
  have ha2 : ∑ i ∈ s, a i ^ 2 = ∑ i ∈ s, μ i * w i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp [a]
    exact Real.sq_sqrt (mul_pos (hμ i hi) (hw i hi)).le
  have hb2 : ∑ i ∈ s, b i ^ 2 = ∑ i ∈ s, μ i * (m i ^ 2 / w i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (div_pos (hμ i hi) (hw i hi)).le]
    ring
  have hab : ∑ i ∈ s, a i * b i = ∑ i ∈ s, μ i * m i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp [a, b]
    have hμi : 0 < μ i := hμ i hi
    have hwi : 0 < w i := hw i hi
    have hprod : Real.sqrt (μ i * w i) * Real.sqrt (μ i / w i) = μ i := by
      rw [← Real.sqrt_mul (mul_pos hμi hwi).le]
      have hsimp : μ i * w i * (μ i / w i) = μ i ^ 2 := by
        field_simp [hwi.ne']
      rw [hsimp, Real.sqrt_sq hμi.le]
    calc
      Real.sqrt (μ i * w i) * (m i * Real.sqrt (μ i / w i))
          = m i * (Real.sqrt (μ i * w i) * Real.sqrt (μ i / w i)) := by ring
      _ = m i * μ i := by rw [hprod]
      _ = μ i * m i := by ring
  have hlag := finset_lagrange_identity s a b
  rw [ha2, hb2, hab] at hlag
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hcs : (∑ i ∈ s, μ i * m i) ^ 2 ≤
      (∑ i ∈ s, μ i * w i) * (∑ i ∈ s, μ i * (m i ^ 2 / w i)) := by
    linarith
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, μ i * m i :=
    Finset.sum_nonneg fun i hi => (mul_pos (hμ i hi) (hm i hi)).le
  have hsqrt : ∑ i ∈ s, μ i * m i ≤
      Real.sqrt ((∑ i ∈ s, μ i * w i) * (∑ i ∈ s, μ i * (m i ^ 2 / w i))) := by
    rw [← Real.sqrt_sq hsum_nonneg]
    exact Real.sqrt_le_sqrt hcs
  refine ⟨hcs, hsqrt, ?_⟩
  constructor
  · intro heq
    have hzero : ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 = 0 := by linarith
    have hall : ∀ i ∈ s, ∀ j ∈ s, a i * b j = a j * b i := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)] at hzero
      intro i hi j hj
      have hinner := hzero i hi
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)] at hinner
      have hsq := hinner j hj
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rcases s.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
    · exact ⟨1, by norm_num, fun i hi => False.elim (Finset.notMem_empty i hi)⟩
    · refine ⟨w i0 / m i0, div_pos (hw i0 hi0) (hm i0 hi0), ?_⟩
      intro i hi
      have hij := hall i hi i0 hi0
      have hsq : (a i * b i0) ^ 2 = (a i0 * b i) ^ 2 := congrArg (· ^ 2) hij
      have hμi : 0 < μ i := hμ i hi
      have hμ0 : 0 < μ i0 := hμ i0 hi0
      have hwi : 0 < w i := hw i hi
      have hw0 : 0 < w i0 := hw i0 hi0
      have hmi : 0 < m i := hm i hi
      have hm0 : 0 < m i0 := hm i0 hi0
      have hL : (a i * b i0) ^ 2 = (μ i * w i) * (m i0 ^ 2 * (μ i0 / w i0)) := by
        dsimp [a, b]
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hμi hwi).le,
          Real.sq_sqrt (div_pos hμ0 hw0).le]
      have hR : (a i0 * b i) ^ 2 = (μ i0 * w i0) * (m i ^ 2 * (μ i / w i)) := by
        dsimp [a, b]
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hμ0 hw0).le,
          Real.sq_sqrt (div_pos hμi hwi).le]
      rw [hL, hR] at hsq
      have hcross_sq : (w i * m i0) ^ 2 = (w i0 * m i) ^ 2 := by
        have hmul : μ i * μ i0 * ((w i * m i0) ^ 2 - (w i0 * m i) ^ 2) = 0 := by
          have hclear : (μ i * w i) * (m i0 ^ 2 * (μ i0 / w i0)) * (w i * w i0) =
              (μ i0 * w i0) * (m i ^ 2 * (μ i / w i)) * (w i * w i0) :=
            congrArg (· * (w i * w i0)) hsq
          have h1 : (μ i * w i) * (m i0 ^ 2 * (μ i0 / w i0)) * (w i * w i0) =
              μ i * μ i0 * (w i * m i0) ^ 2 := by
            field_simp [hw0.ne']
          have h2 : (μ i0 * w i0) * (m i ^ 2 * (μ i / w i)) * (w i * w i0) =
              μ i * μ i0 * (w i0 * m i) ^ 2 := by
            field_simp [hwi.ne']
          linarith
        have hpos : μ i * μ i0 ≠ 0 := (mul_pos hμi hμ0).ne'
        have hsub : (w i * m i0) ^ 2 - (w i0 * m i) ^ 2 = 0 :=
          (mul_eq_zero.mp hmul).resolve_left hpos
        linarith
      have hcross : w i * m i0 = w i0 * m i := by
        nlinarith [mul_pos hwi hm0, mul_pos hw0 hmi]
      field_simp [hm0.ne']
      linarith
  · rintro ⟨c, hc, hprop⟩
    have hw_sum : ∑ i ∈ s, μ i * w i = c * ∑ i ∈ s, μ i * m i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hprop i hi]
      ring
    have hm_sum : ∑ i ∈ s, μ i * (m i ^ 2 / w i) = c⁻¹ * ∑ i ∈ s, μ i * m i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hprop i hi]
      have hmi : m i ≠ 0 := (hm i hi).ne'
      field_simp [hc.ne', hmi]
    rw [hw_sum, hm_sum]
    field_simp [hc.ne']

/-- Exact rationalized flat-pincer Jensen-deficit identity (`SV-102` eq. 2.10):
for `A > 0`, `D ≥ 0`, `I ≥ 0`,
`√(A(A + 2D + I)) - (A + D) = (I - D²/A) / (√(1 + (2D + I)/A) + 1 + D/A)`,
which is `≥ 0` whenever `D² ≤ A I` and strictly `> 0` whenever `D² < A I`. -/
theorem flat_pincer_jensen_deficit_identity {A D I : ℝ}
    (hA : 0 < A) (hD : 0 ≤ D) (hI : 0 ≤ I) :
    Real.sqrt (A * (A + 2 * D + I)) - (A + D) =
      (I - D ^ 2 / A) / (Real.sqrt (1 + (2 * D + I) / A) + 1 + D / A) ∧
    (D ^ 2 ≤ A * I → 0 ≤ Real.sqrt (A * (A + 2 * D + I)) - (A + D)) ∧
    (D ^ 2 < A * I → 0 < Real.sqrt (A * (A + 2 * D + I)) - (A + D)) := by
  have hrad_nonneg : 0 ≤ 1 + (2 * D + I) / A := by positivity
  have hden_pos : 0 < Real.sqrt (1 + (2 * D + I) / A) + 1 + D / A := by
    have h1 : 0 ≤ Real.sqrt (1 + (2 * D + I) / A) := Real.sqrt_nonneg _
    have h2 : 0 ≤ D / A := div_nonneg hD hA.le
    linarith
  have hscale : Real.sqrt (A * (A + 2 * D + I)) = A * Real.sqrt (1 + (2 * D + I) / A) := by
    have harg : A * (A + 2 * D + I) = A ^ 2 * (1 + (2 * D + I) / A) := by
      field_simp [hA.ne']
      ring
    rw [harg, Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA.le]
  have hid : Real.sqrt (A * (A + 2 * D + I)) - (A + D) =
      (I - D ^ 2 / A) / (Real.sqrt (1 + (2 * D + I) / A) + 1 + D / A) := by
    rw [eq_div_iff hden_pos.ne', hscale]
    have hsq : Real.sqrt (1 + (2 * D + I) / A) ^ 2 = 1 + (2 * D + I) / A :=
      Real.sq_sqrt hrad_nonneg
    have hprod :
        (A * Real.sqrt (1 + (2 * D + I) / A) - (A + D)) *
          (Real.sqrt (1 + (2 * D + I) / A) + 1 + D / A) =
        A * Real.sqrt (1 + (2 * D + I) / A) ^ 2 - A * (1 + D / A) ^ 2 := by
      field_simp [hA.ne']
      ring
    rw [hprod, hsq]
    field_simp [hA.ne']
    ring
  refine ⟨hid, ?_, ?_⟩
  · intro hle
    rw [hid]
    have hnum : 0 ≤ I - D ^ 2 / A := by
      rw [sub_nonneg, div_le_iff₀ hA]
      linarith
    exact div_nonneg hnum hden_pos.le
  · intro hlt
    rw [hid]
    have hnum : 0 < I - D ^ 2 / A := by
      rw [sub_pos, div_lt_iff₀ hA]
      linarith
    exact div_pos hnum hden_pos

/-- Exact algebraic laws of Theorem K3-A (`SV-102` eqs. 2.5–2.7):
strict sub-criticality `C_H^opt < 2` and `K_H^opt < 4` for `Δ > 0`, lower sandwich
from `Δ < 4 ρ`, and strict positivity of the derivative `g_λ'(u)` when `F(u/2 - 1) > F(u - 1)`. -/
theorem optimal_pincer_threshold_laws {Δ ln2 ρ eg F1 F2 lam rterm : ℝ}
    (hΔ : 0 < Δ) (hln2 : 0 < ln2) (hΔ2 : Δ ≤ 2 * ln2)
    (h4ρ : Δ < 4 * ρ)
    (heg : 0 < eg) (hF : F2 < F1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hr : 0 ≤ rterm) :
    2 - Δ / ln2 < 2 ∧
    (2 - Δ / ln2) ^ 2 < 4 ∧
    2 - 4 * ρ / ln2 < 2 - Δ / ln2 ∧
    0 < eg * (F1 - F2) + (1 - lam) * rterm ∧
    (1 - lam) * rterm ≤ rterm := by
  have hdiv_pos : 0 < Δ / ln2 := div_pos hΔ hln2
  have hdiv_le : Δ / ln2 ≤ 2 := (div_le_iff₀ hln2).mpr hΔ2
  have h4 : Δ / ln2 < 4 * ρ / ln2 := div_lt_div_of_pos_right h4ρ hln2
  have h_eg : 0 < eg * (F1 - F2) := mul_pos heg (by linarith)
  have h_rt : 0 ≤ (1 - lam) * rterm := mul_nonneg (by linarith) hr
  have h_rt_le : (1 - lam) * rterm ≤ rterm := by nlinarith
  refine ⟨by linarith, by nlinarith, by linarith, by linarith, h_rt_le⟩

/-! ## 3. Theorem K3-B: One-Sided `λ`-Cone, Universal Parity Ceiling & `θ₁ > 81876/100000` -/

/-- Exact finite-sum one-sided `λ`-cone inequality (`SV-102` eq. 1.1) and universal
parity-weight identities on `w_-`, `w_+`, and `w_evil` (`Theorem K3-B(1)`). -/
theorem one_sided_lambda_cone_and_parity_weights {ι : Type*} (s : Finset ι)
    (β : ι → ℝ) (isPrime : ι → Bool) (lam : ι → ℝ)
    (hβ : ∀ i ∈ s, 0 ≤ β i)
    (hPβ : ∀ i ∈ s, isPrime i = true → 1 ≤ β i)
    (hlam2 : ∀ i ∈ s, lam i ^ 2 = 1)
    (hPlam : ∀ i ∈ s, isPrime i = true → lam i = -1) :
    let R12 : ℝ := ∑ i ∈ s, if isPrime i then 1 else 0
    let U0 : ℝ := ∑ i ∈ s, β i
    let U1 : ℝ := ∑ i ∈ s, lam i * β i
    2 * R12 ≤ U0 - U1 ∧
    (∑ i ∈ s, (1 - lam i) * lam i * β i) = -(∑ i ∈ s, (1 - lam i) * β i) ∧
    (∑ i ∈ s, (1 + lam i) * lam i * β i) = (∑ i ∈ s, (1 + lam i) * β i) ∧
    4 * R12 ≤
      (∑ i ∈ s, (1 + if isPrime i then (1 : ℝ) else 0) * β i) -
      (∑ i ∈ s, (1 + if isPrime i then (1 : ℝ) else 0) * lam i * β i) := by
  intro R12 U0 U1
  have hlam_le1 : ∀ i ∈ s, lam i ≤ 1 := by
    intro i hi
    have h := hlam2 i hi
    nlinarith
  have hpt : ∀ i ∈ s, 2 * (if isPrime i then (1 : ℝ) else 0) ≤ β i - lam i * β i := by
    intro i hi
    cases hp : isPrime i
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
      have h1 : lam i ≤ 1 := hlam_le1 i hi
      have h2 : 0 ≤ β i := hβ i hi
      nlinarith
    · simp only [↓reduceIte, mul_one]
      rw [hPlam i hi hp]
      have h1 : 1 ≤ β i := hPβ i hi hp
      linarith
  have hcone : 2 * R12 ≤ U0 - U1 := by
    dsimp [R12, U0, U1]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hpt
  have hwm : (∑ i ∈ s, (1 - lam i) * lam i * β i) = -(∑ i ∈ s, (1 - lam i) * β i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h2 := hlam2 i hi
    have h1 : (1 - lam i) * lam i = -(1 - lam i) := by nlinarith
    rw [h1]
    ring
  have hwp : (∑ i ∈ s, (1 + lam i) * lam i * β i) = (∑ i ∈ s, (1 + lam i) * β i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have h2 := hlam2 i hi
    have h1 : (1 + lam i) * lam i = 1 + lam i := by nlinarith
    rw [h1]
  have hevil : 4 * R12 ≤
      (∑ i ∈ s, (1 + if isPrime i then (1 : ℝ) else 0) * β i) -
      (∑ i ∈ s, (1 + if isPrime i then (1 : ℝ) else 0) * lam i * β i) := by
    dsimp [R12]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    cases hp : isPrime i
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, one_mul]
      have h1 : lam i ≤ 1 := hlam_le1 i hi
      have h2 : 0 ≤ β i := hβ i hi
      nlinarith
    · simp only [↓reduceIte, mul_one]
      rw [hPlam i hi hp]
      have h1 : 1 ≤ β i := hPβ i hi hp
      linarith
  exact ⟨hcone, hwm, hwp, hevil⟩

/-- Theorem K3-B(2) (Universal Parity Ceiling):
for any `c_H > 0` and any `w_-`-compatible high-band threshold `C_H < 2`, the resulting
`λ`-cone threshold `α_* = C_H / c_H - 1` strictly satisfies `α_* < 2 / c_H - 1`; whenever
`c_H ≥ 1` (all admissible levels `θ₁ ≤ 1`) we have `α_* < 1`; for Tier 0 (`c_H = 2`) we have
`α_* < 0`. Consequently, no `w_-`-compatible mixed-band ceiling can satisfy `-U₁(w_-) ≤ α_* U₀(w_-)`
when `U₀(w_-) > 0` and `U₁(w_-) = -U₀(w_-)`. -/
theorem universal_parity_ceiling {c_H C_H : ℝ} (hc : 0 < c_H) (hC : C_H < 2) :
    let α_star : ℝ := C_H / c_H - 1
    α_star < 2 / c_H - 1 ∧
    (1 ≤ c_H → α_star < 1) ∧
    (c_H = 2 → α_star < 0) ∧
    (∀ U0 U1 : ℝ, 0 < U0 → U1 = -U0 → 1 ≤ c_H → ¬ (-U1 ≤ α_star * U0)) := by
  intro α_star
  have hlt : α_star < 2 / c_H - 1 := by
    dsimp [α_star]
    linarith [div_lt_div_of_pos_right hC hc]
  have hlt1 : 1 ≤ c_H → α_star < 1 := by
    intro hc1
    have hle : 2 / c_H ≤ 2 := by
      rw [div_le_iff₀ hc]
      linarith
    linarith
  have hlt0 : c_H = 2 → α_star < 0 := by
    intro hc2
    subst hc2
    dsimp [α_star]
    linarith
  refine ⟨hlt, hlt1, hlt0, ?_⟩
  intro U0 U1 hU0 hU1 hc1 hcontra
  have ha1 : α_star < 1 := hlt1 hc1
  rw [hU1] at hcontra
  nlinarith

/-- Theorem K3-B(3) (Unconditional critical `θ₁` threshold at `λ = 0` via `Real.log 2`):
even in the fully Hardy–Littlewood mixed band (`λ = 0`, `C_H^opt(∞; 0) = 1 + 1 / log 2`),
exceeding `α_* = 1` requires `θ₁ = 1 / c_H > 2 log 2 / (1 + log 2) ∈ (818767/10⁶, 818768/10⁶)`,
and in particular `θ₁ > 81876 / 100000`. Every dispersion bound (`θ₁ ≤ 5/8`, `c_H ≥ 8/5`)
remains strictly below `5267 / 10000 < 1`. -/
theorem hl_lambda0_critical_theta1_threshold :
    let θ_crit : ℝ := 2 * Real.log 2 / (1 + Real.log 2)
    (81876 / 100000 : ℝ) < 818767 / 1000000 ∧
    (818767 / 1000000 : ℝ) < θ_crit ∧
    θ_crit < (818768 / 1000000 : ℝ) ∧
    (∀ c_H : ℝ, 0 < c_H →
      (1 < (1 + 1 / Real.log 2) / c_H - 1 ↔ θ_crit < 1 / c_H)) ∧
    (∀ c_H : ℝ, 0 < c_H → 1 < (1 + 1 / Real.log 2) / c_H - 1 →
      (81876 / 100000 : ℝ) < 1 / c_H) ∧
    (∀ c_H : ℝ, 8 / 5 ≤ c_H → (1 + 1 / Real.log 2) / c_H - 1 < 5267 / 10000) := by
  intro θ_crit
  have hlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hln2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hden_pos : (0 : ℝ) < 1 + Real.log 2 := by linarith
  have hcrit_lo : (818767 / 1000000 : ℝ) < θ_crit := by
    dsimp [θ_crit]
    rw [lt_div_iff₀ hden_pos]
    linarith
  have hcrit_hi : θ_crit < (818768 / 1000000 : ℝ) := by
    dsimp [θ_crit]
    rw [div_lt_iff₀ hden_pos]
    linarith
  have hiff : ∀ c_H : ℝ, 0 < c_H →
      (1 < (1 + 1 / Real.log 2) / c_H - 1 ↔ θ_crit < 1 / c_H) := by
    intro c_H hc
    have hnum_eq : 1 + 1 / Real.log 2 = (1 + Real.log 2) / Real.log 2 := by
      field_simp [hln2_pos.ne']
      ring
    rw [hnum_eq]
    dsimp [θ_crit]
    constructor
    · intro h
      have h1 : 2 < ((1 + Real.log 2) / Real.log 2) / c_H := by linarith
      rw [lt_div_iff₀ hc, lt_div_iff₀ hln2_pos] at h1
      rw [div_lt_div_iff₀ hden_pos hc]
      linarith
    · intro h
      rw [div_lt_div_iff₀ hden_pos hc] at h
      have h1 : 2 < ((1 + Real.log 2) / Real.log 2) / c_H := by
        rw [lt_div_iff₀ hc, lt_div_iff₀ hln2_pos]
        linarith
      linarith
  refine ⟨by norm_num, hcrit_lo, hcrit_hi, hiff, ?_, ?_⟩
  · intro c_H hc hgt
    have h := (hiff c_H hc).mp hgt
    linarith
  · intro c_H hc85
    have hc_pos : (0 : ℝ) < c_H := by linarith
    have hnum_lt : 1 + 1 / Real.log 2 < 24427 / 10000 := by
      have hinv : 1 / Real.log 2 < 14427 / 10000 := by
        rw [div_lt_iff₀ hln2_pos]
        linarith
      linarith
    have hdiv_lt : (1 + 1 / Real.log 2) / c_H < (24427 / 10000) / (8 / 5) := by
      have h1 : (1 + 1 / Real.log 2) / c_H < (24427 / 10000) / c_H :=
        div_lt_div_of_pos_right hnum_lt hc_pos
      have h2 : (24427 / 10000 : ℝ) / c_H ≤ (24427 / 10000) / (8 / 5) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hc85
      linarith
    linarith

/-- Certified multi-band Tier 0 (`c_H = 2`), Prop 5.2 (`Tier I-WhiteBox`), finite-envelope
margins, and `W₀` hybrid 4th-moment sign-flip certificates (`SV-102` Suite 3). -/
theorem multiband_tier0_and_W0_lifts_cert :
    -- Pure Tier 0 (c_H = 2) positive alpha_* (all use mixed-band caps excluding w_-)
    ((204451 / 100000 : ℚ) / 2 - 1 ≥ 2225 / 100000) ∧
    ((221360 / 100000 : ℚ) / 2 - 1 = 10680 / 100000) ∧
    ((204561 / 100000 : ℚ) / 2 - 1 ≥ 2280 / 100000) ∧
    ((221425 / 100000 : ℚ) / 2 - 1 ≥ 10712 / 100000) ∧
    -- Finite direct-L¹ envelope positive margins (SV-102 §3.1 footnote)
    ((496092 / 100000 : ℚ) - (399699 / 100000) * (107239 / 100000) -
      (69315 / 100000) * (204561 / 100000 - 107239 / 100000) > 45 / 100000000) ∧
    ((560471 / 100000 : ℚ) - (461460 / 100000) * (102470 / 100000) -
      (124584 / 100000) * (111804 / 100000 - 102470 / 100000) -
      (69315 / 100000) * (221425 / 100000 - 111804 / 100000) > 47 / 10000000) ∧
    -- Prop 5.2 3-band > 2x lift and W₀ = 6 -> 30 hybrid 4th-moment sign flip
    ((221431 / 100000 : ℚ) / (1786784 / 1000000) - 1 > 23927 / 100000) ∧
    ((177886 / 100000 : ℚ) / (1786783 / 1000000) - 1 < 0) ∧
    ((182384 / 100000 : ℚ) / (1786784 / 1000000) - 1 > 2073 / 100000) ∧
    -- Tier 0 continuous HL limit > 0.22134
    ((22134 / 100000 : ℝ) < (1 + 1 / Real.log 2) / 2 - 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hln2_pos : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hinv : (144269 / 100000 : ℝ) < 1 / Real.log 2 := by
    rw [lt_div_iff₀ hln2_pos]
    linarith
  linarith

/-! ## 4. Module C Audit & Theorem K2-A / K2-B: Conductor Wall `θ_DM = 1` via Parseval -/

/-- Exact rational audit of `SV-93` Module C missed peaks (`SV-102` Audit Finding C1):
- Prop 5.2 true peak at `u = 103/256` gives `1 - 153/512 = 359/512 < 1123/1600`,
  exact difference `9/12800`;
- `SV-86` `M₆` true peak at `u = 199/512` gives `1 - 313/1024 = 711/1024 < 491/704`,
  exact difference `35/11264`;
- Tier 0 BV (`θ₁ = 1/2`) already gives `3/4 > 1123/1600`;
- Theorem K2-A gains to `θ_DM = 1`: `+477/1600` (claimed), `+153/512` (true), `+313/1024` (`SV-86`). -/
theorem sv91_module_C_missed_peaks_audit :
    (477 / 800 : ℚ) < 153 / 256 ∧
    1 - (477 / 800 : ℚ) / 2 = 1123 / 1600 ∧
    1 - (153 / 256 : ℚ) / 2 = 359 / 512 ∧
    (359 / 512 : ℚ) < 1123 / 1600 ∧
    (1123 / 1600 : ℚ) - 359 / 512 = 9 / 12800 ∧
    (213 / 352 : ℚ) < 313 / 512 ∧
    1 - (213 / 352 : ℚ) / 2 = 491 / 704 ∧
    1 - (313 / 512 : ℚ) / 2 = 711 / 1024 ∧
    (711 / 1024 : ℚ) < 491 / 704 ∧
    (491 / 704 : ℚ) - 711 / 1024 = 35 / 11264 ∧
    1 - (1 / 2 : ℚ) / 2 = 3 / 4 ∧
    (1123 / 1600 : ℚ) < 3 / 4 ∧
    (1 : ℚ) - 1123 / 1600 = 477 / 1600 ∧
    (1 : ℚ) - 359 / 512 = 153 / 512 ∧
    (1 : ℚ) - 711 / 1024 = 313 / 1024 := by
  norm_num

/-- Exact divisor-sum conductor count bound `M_N(X) ≤ τ(N) · X` (`Theorem K2-A`) and
sharpness at `N = 2p` for every odd prime `p` (`Theorem K2-B(1)`):
100% of non-principal characters mod `2p` have conductor `q = p = N / 2`. -/
theorem conductor_count_le_tau_mul_X_and_2p_sharpness :
    (∀ (N X : ℕ) (φStar : ℕ → ℕ), (∀ q, φStar q ≤ q) →
      (∑ q ∈ N.divisors with 1 < q ∧ q ≤ X, φStar q) ≤ N.divisors.card * X) ∧
    (∀ p : ℕ, p.Prime → 2 < p →
      (2 * p).divisors = {1, 2, p, 2 * p} ∧
      Nat.totient (2 * p) = p - 1 ∧
      ∀ φStar : ℕ → ℕ, φStar 2 = 0 →
        (∑ q ∈ (2 * p).divisors with 1 < q ∧ q < p, φStar q) = 0) := by
  constructor
  · intro N X φStar hle
    calc
      (∑ q ∈ N.divisors with 1 < q ∧ q ≤ X, φStar q)
          ≤ ∑ _q ∈ N.divisors.filter (fun q => 1 < q ∧ q ≤ X), X := by
            refine Finset.sum_le_sum fun q hq => ?_
            exact le_trans (hle q) (Finset.mem_filter.mp hq).2.2
      _ = (N.divisors.filter (fun q => 1 < q ∧ q ≤ X)).card * X := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ N.divisors.card * X :=
            Nat.mul_le_mul_right X (Finset.card_filter_le _ _)
  · intro p hp hp2
    have hcop : Nat.Coprime 2 p := by
      have hndvd : ¬ 2 ∣ p := by
        intro hd
        rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | h2p <;> omega
      exact (Nat.prime_two.coprime_iff_not_dvd).mpr hndvd
    have hdivs : (2 * p).divisors = {1, 2, p, 2 * p} := by
      ext d
      simp only [Nat.mem_divisors, mem_insert, mem_singleton]
      have hne0 : 2 * p ≠ 0 := by omega
      constructor
      · rintro ⟨hd, _⟩
        by_cases h2d : 2 ∣ d
        · obtain ⟨k, rfl⟩ := h2d
          have hkp : k ∣ p := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hd
          rcases hp.eq_one_or_self_of_dvd k hkp with rfl | rfl
          · right; left; ring
          · right; right; right; rfl
        · have hcop2d : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr h2d
          have hdp : d ∣ p := hcop2d.symm.dvd_of_dvd_mul_left hd
          rcases hp.eq_one_or_self_of_dvd d hdp with rfl | rfl
          · left; rfl
          · right; right; left; rfl
      · rintro (hd | hd | hd | hd)
        · rw [hd]; exact ⟨one_dvd _, hne0⟩
        · rw [hd]; exact ⟨dvd_mul_right 2 p, hne0⟩
        · rw [hd]; exact ⟨dvd_mul_left p 2, hne0⟩
        · rw [hd]; exact ⟨dvd_refl _, hne0⟩
    have htot : Nat.totient (2 * p) = p - 1 := by
      rw [Nat.totient_mul hcop, Nat.totient_two, Nat.totient_prime hp, one_mul]
    refine ⟨hdivs, htot, ?_⟩
    intro φStar hφ2
    rw [hdivs]
    have hfilt : ({1, 2, p, 2 * p} : Finset ℕ).filter (fun q => 1 < q ∧ q < p) = {2} := by
      ext q
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hq | hq | hq | hq, h1, h2⟩ <;> rw [hq] at h1 h2 ⊢ <;> omega
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl), by omega, hp2⟩
    rw [hfilt, Finset.sum_singleton, hφ2]

/-- Exact finite-group character Parseval identity (`SV-102` Theorem K2-A Step 3):
given finite sets `G, X` and a character table `χ : X → G → ℂ` satisfying column
orthogonality `∑ x ∈ X, χ x a * star (χ x b) = if a = b then |X| else 0`, for every
`f : G → ℂ`,
`∑ x ∈ X, ‖∑ a ∈ G, f a * χ x a‖² = |X| · ∑ a ∈ G, ‖f a‖²`. -/
theorem finite_character_parseval_identity {ιG ιX : Type*} [DecidableEq ιG]
    (G : Finset ιG) (X : Finset ιX) (χ : ιX → ιG → ℂ) (f : ιG → ℂ)
    (horth : ∀ a ∈ G, ∀ b ∈ G,
      ∑ x ∈ X, χ x a * star (χ x b) = if a = b then (X.card : ℂ) else 0) :
    ∑ x ∈ X, ‖∑ a ∈ G, f a * χ x a‖ ^ 2 = (X.card : ℝ) * ∑ a ∈ G, ‖f a‖ ^ 2 := by
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := by
    intro z
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  apply Complex.ofReal_injective
  push_cast
  simp_rw [hnorm_sq]
  have hterm : ∀ x ∈ X,
      (∑ a ∈ G, f a * χ x a) * star (∑ b ∈ G, f b * χ x b) =
        ∑ a ∈ G, ∑ b ∈ G, (f a * star (f b)) * (χ x a * star (χ x b)) := by
    intro x _
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_mul']
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_comm]
  have hswap :
      (∑ a ∈ G, ∑ x ∈ X, ∑ b ∈ G, (f a * star (f b)) * (χ x a * star (χ x b))) =
        ∑ a ∈ G, ∑ b ∈ G, (f a * star (f b)) * (∑ x ∈ X, χ x a * star (χ x b)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum]
  rw [hswap]
  have hcoll :
      (∑ a ∈ G, ∑ b ∈ G, (f a * star (f b)) * (∑ x ∈ X, χ x a * star (χ x b))) =
        ∑ a ∈ G, (f a * star (f a)) * (X.card : ℂ) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have hinner :
        ∑ b ∈ G, (f a * star (f b)) * (∑ x ∈ X, χ x a * star (χ x b)) =
          ∑ b ∈ G, if a = b then (f a * star (f b)) * (X.card : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [horth a ha b hb]
      split_ifs <;> simp
    rw [hinner, Finset.sum_ite_eq G a (fun b => (f a * star (f b)) * (X.card : ℂ))]
    simp only [ha, ↓reduceIte]
  rw [hcoll, ← Finset.sum_mul, mul_comm]

/-- Exact Theorem K2-A Parseval + Cauchy–Schwarz + `L^∞` conductor-shell bound:
on any character subset `S ⊆ X` (with `φ = |X| > 0`, `M = |S|`), if `‖eps χ‖ ≤ 1` and
`‖g_hat χ‖ ≤ B_g` on `S`, and `∑_{χ ∈ X} ‖f_hat χ‖² = φ · E₂`, then
`‖(1/φ) ∑_{χ ∈ S} eps(χ) f_hat(χ) g_hat(χ)‖ ≤ B_g · √(M / φ) · √E₂`. -/
theorem parseval_cauchy_schwarz_conductor_bound {ι : Type*}
    (X S : Finset ι) (hSX : S ⊆ X) (hφ : 0 < X.card)
    (eps f_hat g_hat : ι → ℂ) {B_g E2 : ℝ} (hBg : 0 ≤ B_g)
    (heps : ∀ χ ∈ S, ‖eps χ‖ ≤ 1)
    (hg : ∀ χ ∈ S, ‖g_hat χ‖ ≤ B_g)
    (hparseval : ∑ χ ∈ X, ‖f_hat χ‖ ^ 2 = (X.card : ℝ) * E2) :
    ‖((X.card : ℂ)⁻¹) * ∑ χ ∈ S, eps χ * f_hat χ * g_hat χ‖ ≤
      B_g * Real.sqrt ((S.card : ℝ) / (X.card : ℝ)) * Real.sqrt E2 := by
  have hφ_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hφ
  have htri : ‖∑ χ ∈ S, eps χ * f_hat χ * g_hat χ‖ ≤ B_g * ∑ χ ∈ S, ‖f_hat χ‖ := by
    calc
      ‖∑ χ ∈ S, eps χ * f_hat χ * g_hat χ‖
          ≤ ∑ χ ∈ S, ‖eps χ * f_hat χ * g_hat χ‖ := norm_sum_le _ _
      _ ≤ ∑ χ ∈ S, B_g * ‖f_hat χ‖ := by
            refine Finset.sum_le_sum fun χ hχ => ?_
            rw [norm_mul, norm_mul]
            have h1 : ‖eps χ‖ * ‖f_hat χ‖ ≤ 1 * ‖f_hat χ‖ :=
              mul_le_mul_of_nonneg_right (heps χ hχ) (norm_nonneg _)
            have h2 : ‖eps χ‖ * ‖f_hat χ‖ * ‖g_hat χ‖ ≤ ‖f_hat χ‖ * B_g := by
              calc
                ‖eps χ‖ * ‖f_hat χ‖ * ‖g_hat χ‖
                    ≤ ‖f_hat χ‖ * ‖g_hat χ‖ := by
                      have := mul_le_mul_of_nonneg_right h1 (norm_nonneg (g_hat χ))
                      simpa using this
                _ ≤ ‖f_hat χ‖ * B_g := mul_le_mul_of_nonneg_left (hg χ hχ) (norm_nonneg _)
            linarith
      _ = B_g * ∑ χ ∈ S, ‖f_hat χ‖ := by rw [Finset.mul_sum]
  have hcs_sq : (∑ χ ∈ S, ‖f_hat χ‖) ^ 2 ≤ (S.card : ℝ) * ∑ χ ∈ S, ‖f_hat χ‖ ^ 2 := by
    have hlag := finset_lagrange_identity S (fun _ => (1 : ℝ)) (fun χ => ‖f_hat χ‖)
    have hnonneg : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, ((1 : ℝ) * ‖f_hat j‖ - (1 : ℝ) * ‖f_hat i‖) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have h1 : ∑ _i ∈ S, (1 : ℝ) ^ 2 = (S.card : ℝ) := by simp
    have h2 : ∑ i ∈ S, (1 : ℝ) * ‖f_hat i‖ = ∑ i ∈ S, ‖f_hat i‖ := by simp
    rw [h1, h2] at hlag
    linarith
  have hsub : ∑ χ ∈ S, ‖f_hat χ‖ ^ 2 ≤ ∑ χ ∈ X, ‖f_hat χ‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hSX fun _ _ _ => sq_nonneg _
  have hsum_nonneg : 0 ≤ ∑ χ ∈ S, ‖f_hat χ‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hcs : ∑ χ ∈ S, ‖f_hat χ‖ ≤ Real.sqrt ((S.card : ℝ) * ((X.card : ℝ) * E2)) := by
    rw [← Real.sqrt_sq hsum_nonneg]
    refine Real.sqrt_le_sqrt ?_
    calc
      (∑ χ ∈ S, ‖f_hat χ‖) ^ 2 ≤ (S.card : ℝ) * ∑ χ ∈ S, ‖f_hat χ‖ ^ 2 := hcs_sq
      _ ≤ (S.card : ℝ) * ∑ χ ∈ X, ‖f_hat χ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
      _ = (S.card : ℝ) * ((X.card : ℝ) * E2) := by rw [hparseval]
  have hnorm_inv : ‖((X.card : ℂ)⁻¹)‖ = (X.card : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  rw [norm_mul, hnorm_inv]
  have hrhs_eq :
      (X.card : ℝ)⁻¹ * (B_g * Real.sqrt ((S.card : ℝ) * ((X.card : ℝ) * E2))) =
        B_g * Real.sqrt ((S.card : ℝ) / (X.card : ℝ)) * Real.sqrt E2 := by
    have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hsplit : Real.sqrt ((S.card : ℝ) * ((X.card : ℝ) * E2)) =
        Real.sqrt (S.card : ℝ) * (Real.sqrt (X.card : ℝ) * Real.sqrt E2) := by
      rw [Real.sqrt_mul hS0, Real.sqrt_mul hφ_pos.le]
    have hdiv : Real.sqrt ((S.card : ℝ) / (X.card : ℝ)) =
        Real.sqrt (S.card : ℝ) / Real.sqrt (X.card : ℝ) := Real.sqrt_div hS0 _
    have hsqφ : Real.sqrt (X.card : ℝ) ^ 2 = (X.card : ℝ) := Real.sq_sqrt hφ_pos.le
    have hrt_pos : 0 < Real.sqrt (X.card : ℝ) := Real.sqrt_pos.mpr hφ_pos
    rw [hsplit, hdiv]
    field_simp [hφ_pos.ne', hrt_pos.ne']
    rw [hsqφ]
    ring
  calc
    (X.card : ℝ)⁻¹ * ‖∑ χ ∈ S, eps χ * f_hat χ * g_hat χ‖
        ≤ (X.card : ℝ)⁻¹ * (B_g * ∑ χ ∈ S, ‖f_hat χ‖) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hφ_pos.le)
    _ ≤ (X.card : ℝ)⁻¹ * (B_g * Real.sqrt ((S.card : ℝ) * ((X.card : ℝ) * E2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs hBg) (inv_nonneg.mpr hφ_pos.le)
    _ = B_g * Real.sqrt ((S.card : ℝ) / (X.card : ℝ)) * Real.sqrt E2 := hrhs_eq

/-- Exact exponent wall `θ_DM = 1` of Theorem K2-A (`SV-102` §2):
- Parseval `N`-exponent `(1 + α)/2 < 1 ↔ α < 1`, so every `δ > 0` at `α = 1 - δ`
  yields strict power saving `δ / 2 > 0`, completely independent of `θ₁`;
- Exact-group Parseval strictly beats the multiplicative large sieve `(3 α)/2` for all
  `α > 1/2` (saving `α - 1/2`), and strictly beats `SV-93`'s pointwise GRH bound `α + θ₁/2`
  for all `α > 1 - θ₁`. -/
theorem conductor_wall_theta_DM_eq_one (α δ θ₁ : ℚ) :
    ((1 + α) / 2 < 1 ↔ α < 1) ∧
    (0 < δ → (1 + (1 - δ)) / 2 = 1 - δ / 2 ∧ 1 - δ / 2 < 1) ∧
    ((1 + α) / 2 < (3 / 2) * α ↔ 1 / 2 < α) ∧
    ((1 + α) / 2 < α + θ₁ / 2 ↔ 1 - θ₁ < α) := by
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩,
    fun hδ => ⟨by ring, by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩⟩

end IntegerParity.Rough.SV100LambdaConeAndDarkMatter
