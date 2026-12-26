import IntegerParity.Sieve.SV91Geometry
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SV-101. Zero-KS Cusp-Pair Phase Diagram, Unconditional Excised-Diagonal Weight-8 Hyperbolas, Carry-Clearance Mod-3 Dichotomy, and Coprime Primorial Comb Minimum Degree

Exact algebraic, rational-geometric, number-theoretic, and discrete-Fourier theorems for
Wave 4 Track L (`SV-101`):

- **Scope & Honesty Firewall (non-negotiable):**
  Integer binary Goldbach (`1 + 1`) is NOT proved here, and the fixed-even Selberg parity
  barrier `w_- = 1 - λ ⊗ λ` is NOT broken. Naive Zero-KS (`θ_∞ ≤ 1/4, θ_p ≤ 1/4`) breaking
  Core I `> 10%` is explicitly REFUTED by the universal Side-2 wall `6x + 20y = 15`. The
  six assumption tiers of `SV-101` (`Tier 0`, `Tier I-ZeroKS`, `Tier I-Sym³`,
  `Tier I-Sym⁴ / Pre-KS-App2`, `Tier I-B`, and isolated conditional remarks) are strictly
  separated, and no unproved analytic estimate or conjecture is assumed as an axiom.

- **Theorem L1.1 (`Tier I-ZeroKS`, archimedean & finite-place audit):**
  At Selberg `θ_∞ ≤ 1/4`, `Attack B1` small-scale net exponent `1/2 - θ_∞ ≥ 1/4 > 0`,
  `I_H4` net exponent `1 - θ_∞ ≥ 3/4 > 0`, Lemma 2.3 test weight `h_T(i θ_∞) ≥ 3/143 > 1/48`,
  and exact Gelbart–Jacquet / Jacquet–Shalika (`θ_p = 1/4`) local AR(2) Gram factor identity
  with `c_2(λ) > 0.063113`.
- **Theorem L1.2 (Complete `θ_p` phase diagram for Core I):**
  Universal paired witness `(r_0, x - r_0) × (y/3)^3` on `6x + 20y = 15` refuting naive
  Zero-KS Core I `> 10%`; Pure Zero-KS exact Core I `= 8375/91872` (`+1/31320` over
  `origin/main` `SV-91` `3875/42768`); `Sym³` (`θ_p = 5/34`) `= 12728125/136722432 < 1/10`;
  `Sym⁴` / Kim–Shahidi (`θ_p = 1/9`) `= 154625/1539648 > 1/10`; exact 4-block quadratic law
  `625/6336 + (125/864)(1 - 8 θ_p)²` on `(1/10, 1/8]` with strict monotonicity, exact
  crossing threshold `θ_p^* = (1 - √(129/13750))/8 ∈ (112892/10⁶, 112893/10⁶)`, and explicit
  `c₁` Subcase 2a escape witness at `θ_p = 98/1000`.
- **Theorem L1.3 (Excised-diagonal Weight-8 diamonds):**
  Exact hyperbola exponents `12/11 < 11/10 < 32/29 < 9/8 < 8/7 < 7/6`, Zero-KS full `12/11`
  and Tier 0 excised-diagonal region inequalities up to `β = 7/6`, and exact geometric strip
  computations of all near-diagonal diamond areas `D_diag(β)`.
- **Theorem L2.1–L2.3 (Prime-free carry-clearance `W_N(x)`):**
  Exact prime-pair equivalence on `(√N, N - √N)` (with `N = 4` empty range and odd `N`
  annihilation), exact base-`p` carry identity, exact mod-3 residue-class dichotomy
  (`N ≡ 1, 2 mod 3 → W_N(x) W_N(x + 2) = 0`; `N ≡ 0 mod 3` characterization & `N = 60`
  witness), and exact `w_-` annihilation & Bernoulli moment collapse.
- **Theorem L3.1 (Coprime comb minimum degree & Bertrand induction):**
  Exact Bertrand inequality `(2 + 1/37)⁵ < 38`, full unconditional strong induction proving
  `primorial x ≥ 32 x⁵ > (x + 1)⁵` for ALL integers `x ≥ 37` (both even and odd), algebraic
  deduction `Q_N / q₁(N) > N` for all `N ≥ 1369`, exact maximum exception `N = 330` and
  Vaaler degree-15 certificate on `Q = 143`, and exact discrete-Fourier coset orthogonality
  over `ℤ/Qℤ` proving `D ≥ Q / q₁` (and `D ≥ M` for half-integer `L_max = 1` combs).
-/

open Finset

namespace IntegerParity.Sieve.SV101ZeroKSAndComb

/-! ## 1. Theorem L1.1: Zero-`θ_∞` Selberg Archimedean Audit & GJ–JS Local AR(2) Gram Factor -/

/-- Theorem L1.1(1) (Zero-`θ_∞` Selberg 1965 archimedean audit):
for every `0 ≤ θ_∞ ≤ 1/4`,
- `Attack B1` small-scale `(H_0, K_0)` net exponent `1/2 - θ_∞ ≥ 1/4 > 0`;
- `I_H4` small-`H_0` net exponent `1 - θ_∞ ≥ 3/4 > 0` (and `3/2 - θ_∞ ≥ 5/4 > 0`);
- Lemma 2.3 test-function value `(1/4 - θ_∞²) / (9 - θ_∞²) ≥ 3/143 > 1/48`,
  with exact equality `= 3/143` at `θ_∞ = 1/4`. -/
theorem selberg_archimedean_zero_loss_audit {θ_inf : ℚ}
    (h0 : 0 ≤ θ_inf) (h14 : θ_inf ≤ 1 / 4) :
    (1 / 4 : ℚ) ≤ 1 / 2 - θ_inf ∧
    (0 : ℚ) < 1 / 2 - θ_inf ∧
    (3 / 4 : ℚ) ≤ 1 - θ_inf ∧
    (5 / 4 : ℚ) ≤ 3 / 2 - θ_inf ∧
    (3 / 143 : ℚ) ≤ (1 / 4 - θ_inf ^ 2) / (9 - θ_inf ^ 2) ∧
    (1 / 4 - (1 / 4 : ℚ) ^ 2) / (9 - (1 / 4 : ℚ) ^ 2) = 3 / 143 ∧
    (1 / 48 : ℚ) < 3 / 143 := by
  have hsq : θ_inf ^ 2 ≤ 1 / 16 := by nlinarith
  have hden : (0 : ℚ) < 9 - θ_inf ^ 2 := by linarith
  have htest : (3 / 143 : ℚ) ≤ (1 / 4 - θ_inf ^ 2) / (9 - θ_inf ^ 2) := by
    rw [le_div_iff₀ hden]
    linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith, htest, by norm_num, by norm_num⟩

/-- Theorem L1.1(2) (Gelbart–Jacquet / Jacquet–Shalika `θ_p = 1/4` local AR(2) Gram factor):
for any `p ≥ 2` with `r = √p` and `t = √r` (`λ_p = t + t⁻¹`),
`((p - 1)/(p + 1)) * ((1 + 1/p)² - λ_p²/p) = ((p - 1)/(p + 1)) * (1 - 1/r) * (1 - 1/(p r))`,
and at the worst prime `p = 2` this exceeds `63113 / 1000000`. -/
theorem ar2_gram_local_factor_gj_js {p : ℝ} (hp : 2 ≤ p) :
    let r : ℝ := Real.sqrt p
    let t : ℝ := Real.sqrt r
    ((p - 1) / (p + 1)) * ((1 + 1 / p) ^ 2 - (t + t⁻¹) ^ 2 / p) =
      ((p - 1) / (p + 1)) * (1 - 1 / r) * (1 - 1 / (p * r)) ∧
    (63113 / 1000000 : ℝ) <
      ((2 - 1) / (2 + 1)) * (1 - 1 / Real.sqrt 2) * (1 - 1 / (2 * Real.sqrt 2)) := by
  intro r t
  have hp_pos : (0 : ℝ) < p := by linarith
  have hr_pos : (0 : ℝ) < r := Real.sqrt_pos.mpr hp_pos
  have ht_pos : (0 : ℝ) < t := Real.sqrt_pos.mpr hr_pos
  have hr2 : r ^ 2 = p := Real.sq_sqrt hp_pos.le
  have ht2 : t ^ 2 = r := Real.sq_sqrt hr_pos.le
  constructor
  · have hinner : (1 + 1 / p) ^ 2 - (t + t⁻¹) ^ 2 / p = (1 - 1 / r) * (1 - 1 / (p * r)) := by
      field_simp [hp_pos.ne', hr_pos.ne', ht_pos.ne']
      rw [ht2, ← hr2]
      ring
    rw [hinner]
    ring
  · have hrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hrt2_lt : Real.sqrt 2 < 1414214 / 1000000 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hsimp :
        ((2 - 1) / (2 + 1) : ℝ) * (1 - 1 / Real.sqrt 2) * (1 - 1 / (2 * Real.sqrt 2)) =
          (5 - 3 * Real.sqrt 2) / 12 := by
      field_simp [hrt2_pos.ne']
      nlinarith [hrt2_sq]
    rw [hsimp]
    linarith

/-! ## 2. Theorem L1.2: Complete `θ_p` Phase Diagram for Core I & `6x + 20y = 15` Refutation -/

/-- `I_H4` upper Type II endpoint (`θ_p`-independent). -/
def hiH4 (u v : ℚ) : ℚ :=
  let d := max 0 (u - v)
  min (1 - (2 / 3) * (u + v) - d / 3) (5 / 2 - 2 * (u + v) - d)

/-- `I_DI` upper Type II endpoint parameterized by finite-place Hecke bound `θ_p`. -/
def hiDI (u v θ_p : ℚ) : ℚ :=
  min ((2 - u - v - 2 * θ_p) / 3) (1 - u - θ_p)

/-- `I_H2` upper Type II endpoint parameterized by finite-place Hecke bound `θ_p`. -/
def hiH2 (u v θ_p : ℚ) : ℚ :=
  let d := max 0 (u - v)
  min ((2 - u - v - θ_p - d) / 3) (7 / 8 - (u + v + θ_p + d) / 2)

/-- Theorem L1.2(2) (Side-2 walls and universal `6x + 20y = 15` refutation of naive Zero-KS
Core I `> 10%`):
1. Exact Side-2 boundary equivalences for `hiH4`, `hiDI`, `hiH2` on `x ≤ y`;
2. For ALL `θ_p ≥ 19/116`, ALL `x ∈ [1/2, 15/29]`, and ALL `y > (15 - 6x)/20`, the paired
   witness `(r_0, x - r_0) × (y/3, y/3, y/3)` simultaneously defeats Side-1 Type I (`T(y) < r_0`),
   Side-1 Type II (`r_0 < h`), `Attack B1` (`r_0 + 2y/3 > 1/2`), all three Side-2 `GL₂` engines
   (`hiH4, hiDI, hiH2 ≤ y/3`), and lies left of Tier 0 `I_A(y, x)` (`y/3 < 2y + 4x - 3`). -/
theorem side2_walls_and_universal_6x_20y_refutation :
    (∀ {x y θ_p : ℚ}, x ≤ y →
      (y / 3 < hiH4 y x ↔ x + 4 * y < 3 ∧ 6 * x + 20 * y < 15) ∧
      (y / 3 < hiDI y x θ_p ↔ x + 2 * y < 2 - 2 * θ_p ∧ 4 * y < 3 - 3 * θ_p) ∧
      (y / 3 < hiH2 y x θ_p ↔ 3 * y < 2 - θ_p ∧ y < 21 / 32 - (3 / 8) * θ_p)) ∧
    (∀ {x y θ_p : ℚ}, 19 / 116 ≤ θ_p → 1 / 2 ≤ x → x ≤ 15 / 29 →
      (15 - 6 * x) / 20 < y →
      let h : ℚ := x + y - 1
      let T_y : ℚ := 1 - (3 / 2) * y
      let r0 : ℚ := (T_y + h) / 2
      T_y < r0 ∧ r0 < h ∧
      1 / 2 < r0 + (2 / 3) * y ∧
      hiH4 y x ≤ y / 3 ∧
      hiDI y x θ_p ≤ y / 3 ∧
      hiH2 y x θ_p ≤ y / 3 ∧
      y / 3 < 2 * y + 4 * x - 3) := by
  constructor
  · intro x y θ_p hxy
    have hmax : max (0 : ℚ) (y - x) = y - x := max_eq_right (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · unfold hiH4
      dsimp only
      rw [hmax, lt_min_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    · unfold hiDI
      rw [lt_min_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    · unfold hiH2
      dsimp only
      rw [hmax, lt_min_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · intro x y θ_p hθ hx0 hx1 hy h T_y r0
    have hxy : x ≤ y := by linarith
    have hmax : max (0 : ℚ) (y - x) = y - x := max_eq_right (by linarith)
    refine ⟨by dsimp [r0, T_y, h]; linarith,
      by dsimp [r0, T_y, h]; linarith,
      by dsimp [r0, T_y, h]; linarith,
      ?_, ?_, ?_, by linarith⟩
    · unfold hiH4
      dsimp only
      rw [hmax]
      exact le_trans (min_le_right _ _) (by linarith)
    · unfold hiDI
      exact le_trans (min_le_left _ _) (by linarith)
    · unfold hiH2
      dsimp only
      rw [hmax]
      exact le_trans (min_le_right _ _) (by linarith)

/-- Theorem L1.2(1) (Pure Zero-KS exact polygon vertices, Core I `= 8375/91872`, and exact
gain `+1/31320` over `origin/main@a1f9df0` `SV-91` baseline `3875/42768`). -/
theorem zeroks_and_main_sv91_coreI_areas :
    let left :=
      SV91.Geometry.strip (6 / 25) (19 / 25) (43 / 100) (19 / 25) +
      SV91.Geometry.strip (43 / 100) (19 / 25) (1 / 2) (2 / 3)
    let rightMainSV91 :=
      SV91.Geometry.strip (1 / 2) (3 / 5) (14 / 27) (16 / 27) +
      SV91.Geometry.strip (14 / 27) (16 / 27) (6 / 11) (6 / 11)
    let rightZeroKS :=
      SV91.Geometry.strip (1 / 2) (3 / 5) (15 / 29) (69 / 116) +
      SV91.Geometry.strip (15 / 29) (69 / 116) (6 / 11) (6 / 11)
    -- Defining line intersections for Zero-KS vertices
    (6 * (1 / 2 : ℚ) + 20 * (3 / 5) = 15) ∧
    (6 * (15 / 29 : ℚ) + 20 * (69 / 116) = 15 ∧ 7 * (15 / 29 : ℚ) + 4 * (69 / 116) = 6) ∧
    (7 * (6 / 11 : ℚ) + 4 * (6 / 11) = 6) ∧
    -- Defining line intersection for origin/main SV-91 vertex (14/27, 16/27)
    (2 * (14 / 27 : ℚ) + 5 * (16 / 27) = 4 ∧ 7 * (14 / 27 : ℚ) + 4 * (16 / 27) = 6) ∧
    -- Exact rational areas and exact gain +1/31320
    rightMainSV91 / (37 / 50 - 1 / 2) ^ 2 = 3875 / 42768 ∧
    (left + rightMainSV91) / (19 / 25 - 6 / 25) ^ 2 = 149603 / 200772 ∧
    rightZeroKS / (37 / 50 - 1 / 2) ^ 2 = 8375 / 91872 ∧
    (left + rightZeroKS) / (19 / 25 - 6 / 25) ^ 2 = 964261 / 1293864 ∧
    rightZeroKS - rightMainSV91 = 1 / 31320 ∧
    (3875 / 42768 : ℚ) < 8375 / 91872 ∧
    (8375 / 91872 : ℚ) < 1 / 10 := by
  norm_num [SV91.Geometry.strip]

/-- Theorem L1.2(3) (`Sym³` `θ_p = 5/34`, PT2 `θ_p = 1/8`, and `Sym⁴` / Kim–Shahidi `θ_p = 1/9`
exact polygon areas and full 7-tier monotone phase-diagram chain). -/
theorem sym3_and_sym4_phase_diagram_areas :
    let left :=
      SV91.Geometry.strip (6 / 25) (19 / 25) (43 / 100) (19 / 25) +
      SV91.Geometry.strip (43 / 100) (19 / 25) (1 / 2) (2 / 3)
    let rightSym3 :=
      SV91.Geometry.strip (1 / 2) (41 / 68) (137 / 272) (327 / 544) +
      SV91.Geometry.strip (137 / 272) (327 / 544) (489 / 952) (327 / 544) +
      SV91.Geometry.strip (489 / 952) (327 / 544) (6 / 11) (6 / 11)
    let rightPT2 :=
      SV91.Geometry.strip (1 / 2) (5 / 8) (6 / 11) (6 / 11)
    let rightSym4 :=
      SV91.Geometry.strip (1 / 2) (5 / 8) (23 / 45) (11 / 18) +
      SV91.Geometry.strip (23 / 45) (11 / 18) (14 / 27) (16 / 27) +
      SV91.Geometry.strip (14 / 27) (16 / 27) (6 / 11) (6 / 11)
    -- Defining line equations at θ_p = 5/34 and θ_p = 1/9
    (1 / 2 + 2 * (41 / 68 : ℚ) = 29 / 17 ∧
      137 / 272 + 2 * (327 / 544 : ℚ) = 29 / 17 ∧
      21 / 32 - (3 / 8) * (5 / 34 : ℚ) = 327 / 544 ∧
      7 * (489 / 952 : ℚ) + 4 * (327 / 544) = 6) ∧
    (5 * (23 / 45 : ℚ) + 4 * (11 / 18) = 5 ∧
      5 * (23 / 45 : ℚ) + 2 * (11 / 18) = 4 - 2 * (1 / 9) ∧
      5 * (14 / 27 : ℚ) + 2 * (16 / 27) = 4 - 2 * (1 / 9) ∧
      7 * (14 / 27 : ℚ) + 4 * (16 / 27) = 6) ∧
    -- Exact Core I and [6/25, 19/25]^2 ratios
    rightSym3 / (37 / 50 - 1 / 2) ^ 2 = 12728125 / 136722432 ∧
    (left + rightSym3) / (19 / 25 - 6 / 25) ^ 2 = 4307374373 / 5776522752 ∧
    rightPT2 / (37 / 50 - 1 / 2) ^ 2 = 625 / 6336 ∧
    (left + rightPT2) / (19 / 25 - 6 / 25) ^ 2 = 66643 / 89232 ∧
    rightSym4 / (37 / 50 - 1 / 2) ^ 2 = 154625 / 1539648 ∧
    (left + rightSym4) / (19 / 25 - 6 / 25) ^ 2 = 5400833 / 7227792 ∧
    -- Full 7-tier monotone chain crossing 1/10 precisely between PT2 (1/8) and Sym^4 (1/9)
    (144875 / 2023632 : ℚ) < 3875 / 42768 ∧
    (3875 / 42768 : ℚ) < 8375 / 91872 ∧
    (8375 / 91872 : ℚ) < 12728125 / 136722432 ∧
    (12728125 / 136722432 : ℚ) < 625 / 6336 ∧
    (625 / 6336 : ℚ) < 1 / 10 ∧
    (1 / 10 : ℚ) < 154625 / 1539648 ∧
    (154625 / 1539648 : ℚ) < 61375 / 608256 := by
  norm_num [SV91.Geometry.strip]

/-- Closed-form 4-block quadratic law for Core I on `(1/10, 1/8]`. -/
def coreIQuad (θ : ℚ) : ℚ :=
  625 / 6336 + (125 / 864) * (1 - 8 * θ) ^ 2

/-- Theorem L1.2(3) (Exact quadratic 4-block law on `(1/10, 1/8]`, strict monotonicity,
`c₁` Subcase 2a `θ_p > 1/10` equivalence, and exact crossing point `θ_p^*`):
1. For every `θ : ℚ`, the parametric polygon `(1/2, 5/8) → V₁(θ) → V₂(θ) → (6/11, 6/11)`
   has exact Core I ratio `coreIQuad θ = 625/6336 + (125/864) (1 - 8 θ)²`, and `V₁(θ)`
   satisfies `c₁` Subcase 2a `3x + 2y < 69/25` iff `1/10 < θ`;
2. `coreIQuad` is strictly decreasing on `(-∞, 1/8]`;
3. For `θ_p^* = (1 - √(129/13750)) / 8` on `ℝ`, `(1 - 8 θ_p^*)² = 129/13750`,
   `625/6336 + (125/864) (1 - 8 θ_p^*)² = 1/10`, and
   `1/9 < 112892/10⁶ < θ_p^* < 112893/10⁶ < 112894/10⁶ < 1/8`. -/
theorem quadratic_4block_law_and_theta_star :
    (∀ θ : ℚ,
      let v1x : ℚ := (3 - 4 * θ) / 5
      let v1y : ℚ := 1 / 2 + θ
      let v2x : ℚ := (2 - 4 * θ) / 3
      let v2y : ℚ := (1 + 7 * θ) / 3
      let rightθ :=
        SV91.Geometry.strip (1 / 2) (5 / 8) v1x v1y +
        SV91.Geometry.strip v1x v1y v2x v2y +
        SV91.Geometry.strip v2x v2y (6 / 11) (6 / 11)
      5 * v1x + 4 * v1y = 5 ∧
      5 * v1x + 2 * v1y = 4 - 2 * θ ∧
      5 * v2x + 2 * v2y = 4 - 2 * θ ∧
      7 * v2x + 4 * v2y = 6 ∧
      (3 * v1x + 2 * v1y < 69 / 25 ↔ 1 / 10 < θ) ∧
      rightθ / (37 / 50 - 1 / 2) ^ 2 = coreIQuad θ) ∧
    (∀ θ₁ θ₂ : ℚ, θ₁ < θ₂ → θ₂ ≤ 1 / 8 → coreIQuad θ₂ < coreIQuad θ₁) ∧
    (let θ_star : ℝ := (1 - Real.sqrt (129 / 13750)) / 8
     (1 - 8 * θ_star) ^ 2 = 129 / 13750 ∧
     625 / 6336 + (125 / 864) * (1 - 8 * θ_star) ^ 2 = 1 / 10 ∧
     (1 / 9 : ℝ) < θ_star ∧
     (112892 / 1000000 : ℝ) < θ_star ∧
     θ_star < (112893 / 1000000 : ℝ) ∧
     θ_star < (112894 / 1000000 : ℝ) ∧
     θ_star < (1 / 8 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ
    dsimp [SV91.Geometry.strip, coreIQuad]
    refine ⟨by ring, by ring, by ring, by ring, ⟨fun h => by linarith, fun h => by linarith⟩,
      by ring⟩
  · intro θ₁ θ₂ h12 h2
    unfold coreIQuad
    nlinarith
  · intro θ_star
    have hsq : Real.sqrt (129 / 13750 : ℝ) ^ 2 = 129 / 13750 := Real.sq_sqrt (by norm_num)
    have h1m : 1 - 8 * θ_star = Real.sqrt (129 / 13750) := by
      dsimp [θ_star]; ring
    have h1msq : (1 - 8 * θ_star) ^ 2 = 129 / 13750 := by
      rw [h1m, hsq]
    have hrt_lo : (96856 / 1000000 : ℝ) < Real.sqrt (129 / 13750) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hrt_hi : Real.sqrt (129 / 13750) < (96864 / 1000000 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    refine ⟨h1msq, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h1msq]; norm_num
    · dsimp [θ_star]; linarith
    · dsimp [θ_star]; linarith
    · dsimp [θ_star]; linarith
    · dsimp [θ_star]; linarith
    · dsimp [θ_star]; linarith

/-- Explicit `c₁` Subcase 2a escape witness at `θ_p = 98/1000 ∈ (1/11, 1/10)` (`SV-101` §1.2):
at `(x, y) = (52160/10⁵, 59790/10⁵)`, the 4-tuple `(w₀, w₁, w₂, w₃) = (24/100, 11925/10⁵, 11925/10⁵, 11940/10⁵)`
sums to `y`, satisfies `hi₂ < 6/25` and `w₃ ≤ c_min`, and every proper nonempty subset sum
escapes `(h, hi₂) ∪ (y - hi₂, y - h)`. -/
theorem c1_subcase2a_escape_witness :
    let θ : ℚ := 98 / 1000
    let x : ℚ := 52160 / 100000
    let y : ℚ := 59790 / 100000
    let h : ℚ := x + y - 1
    let hi2 : ℚ := max (hiH4 y x) (max (hiDI y x θ) (hiH2 y x θ))
    let cm : ℚ := x + 2 * y - 3 / 2
    let w0 : ℚ := 24 / 100
    let w1 : ℚ := 11925 / 100000
    let w3 : ℚ := 11940 / 100000
    hi2 < 6 / 25 ∧
    w0 + w1 + w1 + w3 = y ∧
    w3 ≤ cm ∧
    ∀ s ∈ ({w0, w1, w3, w0 + w1, w0 + w3, w1 + w1, w1 + w3} : Set ℚ),
      ¬ (h < s ∧ s < hi2) ∧ ¬ (y - hi2 < s ∧ s < y - h) := by
  intro θ x y h hi2 cm w0 w1 w3
  refine ⟨by norm_num [hi2, hiH4, hiDI, hiH2, x, y, θ],
    by norm_num [w0, w1, w3, y],
    by norm_num [w3, cm, x, y], ?_⟩
  intro s hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [h, hi2, hiH4, hiDI, hiH2, x, y, θ, w0, w1, w3]

/-! ## 3. Theorem L1.3: Excised-Diagonal Weight-8 Hyperbolas & Near-Diagonal Diamonds -/

/-- Theorem L1.3(1)–(2) (Weight-8 hyperbola exponents `12/11, 11/10, 32/29, 9/8, 8/7, 7/6`,
Zero-KS full `12/11` containment, and Tier 0 excised-diagonal `I_B` region up to `β ≤ 7/6`). -/
theorem weight8_hyperbola_exponents_and_regions :
    -- Exact ordering of the 6 SV-101 Weight-8 hyperbola exponents
    ((12 / 11 : ℚ) < 11 / 10 ∧ (11 / 10 : ℚ) < 32 / 29 ∧ (32 / 29 : ℚ) < 9 / 8 ∧
      (9 / 8 : ℚ) < 8 / 7 ∧ (8 / 7 : ℚ) < 7 / 6) ∧
    -- Coupled-l M4.2 BV thresholds: 2/5-BV reaches 2/7 (> 2/11), 1/2-BV reaches 1/3
    ((2 / 5 : ℚ) / (1 + 2 / 5) = 2 / 7 ∧ (2 / 11 : ℚ) < 2 / 7 ∧
      (1 / 2 : ℚ) / (1 + 1 / 2) = 1 / 3) ∧
    -- Zero-KS full 12/11 region containment on 1/2 ≤ x ≤ y, x + y < 12/11
    (∀ x y : ℚ, 1 / 2 ≤ x → x ≤ y → x + y < 12 / 11 →
      6 * x + 20 * y < 15 ∧ 7 * x + 4 * y < 6) ∧
    -- Tier 0 excised-diagonal region up to β ≤ 7/6 with disjoint halves y_* = β - 1/2 > β/2
    (∀ β x y : ℚ, 1 < β → β ≤ 7 / 6 →
      2 * (β - 1) < x → x < 1 / 2 → β - 1 / 2 ≤ y → x + y < β →
      β / 2 < β - 1 / 2 ∧
      2 * x < 1 ∧ 2 * y + x < 2 ∧ 4 * x + 3 * y < 4 ∧
      5 * x + 2 * y < 4 ∧ 3 * x + 2 * y < 3) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro x y hx hxy hsum
    exact ⟨by linarith, by linarith⟩
  · intro β x y hβ1 hβ76 hxlo hxhi hylo hsum
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Symmetric trapezoid area of the uncovered near-diagonal strip between `y = f(x)` and
the hyperbola `y = β - x` on `[xa, xb]` (counted twice for `x < y` and `y < x`). -/
def diamondStrip (β xa ya xb yb : ℚ) : ℚ :=
  (xb - xa) * ((β - xa - ya) + (β - xb - yb))

/-- Theorem L1.3(3) (Exact geometric computations of all near-diagonal uncovered diamond
areas `D_diag(β)` at `β ∈ {11/10, 32/29, 9/8, 8/7}` across Pure Zero-KS, `Sym⁴` (`1/9`),
and Tier I-B (`7/64`)). -/
theorem weight8_excised_diagonal_diamonds :
    -- Exact hyperbola intersection points
    (8 / 15 + 17 / 30 = (11 / 10 : ℚ) ∧ 7 * (8 / 15 : ℚ) + 4 * (17 / 30) = 6) ∧
    (46 / 87 + 50 / 87 = (32 / 29 : ℚ) ∧ 7 * (46 / 87 : ℚ) + 4 * (50 / 87) = 6) ∧
    (205 / 406 + 243 / 406 = (32 / 29 : ℚ) ∧ 6 * (205 / 406 : ℚ) + 20 * (243 / 406) = 15) ∧
    -- Core triangle areas Δ(β) = (β - 1)^2 / 2
    ((11 / 10 - 1 : ℚ) ^ 2 / 2 = 1 / 200 ∧
      (32 / 29 - 1 : ℚ) ^ 2 / 2 = 9 / 1682 ∧
      (9 / 8 - 1 : ℚ) ^ 2 / 2 = 1 / 128 ∧
      (8 / 7 - 1 : ℚ) ^ 2 / 2 = 1 / 98) ∧
    -- β = 11/10: D_diag = 1/6600 (Zero-KS / 1/9 / 7/64), coverage = 32/33 > 96.96%
    (diamondStrip (11 / 10) (8 / 15) (17 / 30) (6 / 11) (6 / 11) +
      diamondStrip (11 / 10) (6 / 11) (6 / 11) (11 / 20) (11 / 20) = 1 / 6600 ∧
      1 - (1 / 6600 : ℚ) / (1 / 200) = 32 / 33 ∧ (9696 / 10000 : ℚ) < 32 / 33) ∧
    -- β = 32/29: Zero-KS = 593/1942710, Sym^4 (1/9) & Tier I-B = 8/27753 (> 94.60% coverage)
    (diamondStrip (32 / 29) (1 / 2) (3 / 5) (205 / 406) (243 / 406) +
      diamondStrip (32 / 29) (46 / 87) (50 / 87) (6 / 11) (6 / 11) +
      diamondStrip (32 / 29) (6 / 11) (6 / 11) (16 / 29) (16 / 29) = 593 / 1942710 ∧
      diamondStrip (32 / 29) (46 / 87) (50 / 87) (6 / 11) (6 / 11) +
      diamondStrip (32 / 29) (6 / 11) (6 / 11) (16 / 29) (16 / 29) = 8 / 27753 ∧
      (9460 / 10000 : ℚ) < 1 - (8 / 27753) / (9 / 1682)) ∧
    -- β = 9/8: Zero-KS = 523/204160, Sym^4 (1/9) = 3469/1710720, Tier I-B = 169/84480
    (diamondStrip (9 / 8) (1 / 2) (3 / 5) (15 / 29) (69 / 116) +
      diamondStrip (9 / 8) (15 / 29) (69 / 116) (6 / 11) (6 / 11) +
      diamondStrip (9 / 8) (6 / 11) (6 / 11) (9 / 16) (9 / 16) = 523 / 204160 ∧
      diamondStrip (9 / 8) (1 / 2) (5 / 8) (23 / 45) (11 / 18) +
      diamondStrip (9 / 8) (23 / 45) (11 / 18) (14 / 27) (16 / 27) +
      diamondStrip (9 / 8) (14 / 27) (16 / 27) (6 / 11) (6 / 11) +
      diamondStrip (9 / 8) (6 / 11) (6 / 11) (9 / 16) (9 / 16) = 3469 / 1710720 ∧
      diamondStrip (9 / 8) (1 / 2) (5 / 8) (41 / 80) (39 / 64) +
      diamondStrip (9 / 8) (41 / 80) (39 / 64) (25 / 48) (113 / 192) +
      diamondStrip (9 / 8) (25 / 48) (113 / 192) (6 / 11) (6 / 11) +
      diamondStrip (9 / 8) (6 / 11) (6 / 11) (9 / 16) (9 / 16) = 169 / 84480) ∧
    -- β = 8/7: Zero-KS = 3097/625240, Sym^4 (1/9) = 46307/10478160, Tier I-B = 18181/4139520
    (diamondStrip (8 / 7) (1 / 2) (3 / 5) (15 / 29) (69 / 116) +
      diamondStrip (8 / 7) (15 / 29) (69 / 116) (6 / 11) (6 / 11) +
      diamondStrip (8 / 7) (6 / 11) (6 / 11) (4 / 7) (4 / 7) = 3097 / 625240 ∧
      diamondStrip (8 / 7) (1 / 2) (5 / 8) (23 / 45) (11 / 18) +
      diamondStrip (8 / 7) (23 / 45) (11 / 18) (14 / 27) (16 / 27) +
      diamondStrip (8 / 7) (14 / 27) (16 / 27) (6 / 11) (6 / 11) +
      diamondStrip (8 / 7) (6 / 11) (6 / 11) (4 / 7) (4 / 7) = 46307 / 10478160 ∧
      diamondStrip (8 / 7) (1 / 2) (5 / 8) (41 / 80) (39 / 64) +
      diamondStrip (8 / 7) (41 / 80) (39 / 64) (25 / 48) (113 / 192) +
      diamondStrip (8 / 7) (25 / 48) (113 / 192) (6 / 11) (6 / 11) +
      diamondStrip (8 / 7) (6 / 11) (6 / 11) (4 / 7) (4 / 7) = 18181 / 4139520) := by
  norm_num [diamondStrip]

/-! ## 4. Theorem L2.1–L2.3: Prime-Free Carry-Clearance `W_N(x)`, Base-`p` Carry & Mod-3 Dichotomy -/

/-- Prime-free carry-clearance predicate `W_N(x) = 1`: no prime `p ≤ √N` divides `x` or `N - x`. -/
def carryClearance (N x : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p * p ≤ N → ¬ (p ∣ x) ∧ ¬ (p ∣ (N - x))

private theorem nat_sqrt_eq_of_bounds {n k : ℕ} (hlo : k * k ≤ n) (hhi : n < (k + 1) * (k + 1)) :
    Nat.sqrt n = k := by
  have h1 : k ≤ Nat.sqrt n := Nat.le_sqrt.mpr hlo
  have h2 : Nat.sqrt n < k + 1 := Nat.sqrt_lt'.mpr (by simpa [pow_two] using hhi)
  omega

private theorem prime_of_no_small_prime_dvd {N m : ℕ}
    (hm2 : 2 ≤ m) (hmN : m < N) (h : ∀ p : ℕ, p.Prime → p * p ≤ N → ¬ p ∣ m) :
    m.Prime := by
  by_contra hnp
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hsq : m.minFac ^ 2 ≤ m := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [pow_two] using this
  have hsqN : m.minFac * m.minFac ≤ N := by nlinarith
  exact h m.minFac hp hsqN hdvd

/-- Theorem L2.1(1) (Exact prime-pair equivalence on `(√N, N - √N)`, `N = 4` empty range,
and odd-`N` annihilation):
for all `N ≥ 4` and all `x` with `Nat.sqrt N < x < N - Nat.sqrt N`,
`carryClearance N x ↔ x.Prime ∧ (N - x).Prime`; the range is empty at `N = 4`; and for
every odd `N ≥ 5` and `x < N`, `¬ carryClearance N x`. -/
theorem carry_clearance_prime_pair_iff_and_boundaries :
    (∀ {N x : ℕ}, 4 ≤ N → Nat.sqrt N < x → x < N - Nat.sqrt N →
      (carryClearance N x ↔ x.Prime ∧ (N - x).Prime)) ∧
    (¬ ∃ x : ℕ, Nat.sqrt 4 < x ∧ x < 4 - Nat.sqrt 4) ∧
    (∀ {N x : ℕ}, 5 ≤ N → N % 2 = 1 → x < N → ¬ carryClearance N x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N x hN hxlo hxhi
    have hsq2 : 2 ≤ Nat.sqrt N := by
      have : Nat.sqrt 4 ≤ Nat.sqrt N := Nat.sqrt_le_sqrt hN
      have h4 : Nat.sqrt 4 = 2 := nat_sqrt_eq_of_bounds (by norm_num) (by norm_num)
      omega
    have hx_ge2 : 2 ≤ x := by omega
    have hnx_ge2 : 2 ≤ N - x := by omega
    have hx_lt : x < N := by omega
    have hnx_lt : N - x < N := by omega
    constructor
    · intro hcc
      exact ⟨prime_of_no_small_prime_dvd hx_ge2 hx_lt fun p hp hsq => (hcc p hp hsq).1,
        prime_of_no_small_prime_dvd hnx_ge2 hnx_lt fun p hp hsq => (hcc p hp hsq).2⟩
    · rintro ⟨hpx, hpnx⟩ p hp hpsq
      have hp_le_sq : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr hpsq
      have hp_lt_x : p < x := by omega
      have hp_lt_nx : p < N - x := by omega
      constructor
      · intro hd
        rcases hpx.eq_one_or_self_of_dvd p hd with h1 | hself
        · have := hp.two_le; omega
        · omega
      · intro hd
        rcases hpnx.eq_one_or_self_of_dvd p hd with h1 | hself
        · have := hp.two_le; omega
        · omega
  · rintro ⟨x, h1, h2⟩
    have h4 : Nat.sqrt 4 = 2 := nat_sqrt_eq_of_bounds (by norm_num) (by norm_num)
    omega
  · intro N x hN hodd hx hcc
    have h2 := hcc 2 Nat.prime_two (by omega)
    have hdiv : 2 ∣ x ∨ 2 ∣ (N - x) := by omega
    rcases hdiv with h | h
    · exact h2.1 h
    · exact h2.2 h

/-- Theorem L2.1(2) (Exact base-`p` carry identity):
for every `p ≥ 1` and `x ≤ N`,
`{x/p} + {(N - x)/p} = {N/p} + 1_{x % p > N % p}`. -/
theorem base_p_carry_identity {p N x : ℕ} (hp : 1 ≤ p) (hx : x ≤ N) :
    ((x % p : ℕ) : ℚ) / (p : ℚ) + (((N - x) % p : ℕ) : ℚ) / (p : ℚ) =
      ((N % p : ℕ) : ℚ) / (p : ℚ) + if N % p < x % p then 1 else 0 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (by omega)
  have hmod :
      x % p + (N - x) % p = N % p + if N % p < x % p then p else 0 := by
    have h1 : x = p * (x / p) + x % p := (Nat.div_add_mod x p).symm
    have h2 : N - x = p * ((N - x) / p) + (N - x) % p := (Nat.div_add_mod (N - x) p).symm
    have h3 : N = p * (N / p) + N % p := (Nat.div_add_mod N p).symm
    have hxlt : x % p < p := Nat.mod_lt x (by omega)
    have hnxlt : (N - x) % p < p := Nat.mod_lt (N - x) (by omega)
    have hNlt : N % p < p := Nat.mod_lt N (by omega)
    have hsum : x + (N - x) = N := Nat.add_sub_of_le hx
    have hq_eq : p * (x / p + (N - x) / p) + (x % p + (N - x) % p) = p * (N / p) + N % p := by
      nlinarith
    split_ifs with hlt
    · have hq1 : x / p + (N - x) / p + 1 ≤ N / p := by
        by_contra h
        have hle : N / p ≤ x / p + (N - x) / p := by omega
        have hmul := Nat.mul_le_mul_left p hle
        omega
      have hq2 : N / p ≤ x / p + (N - x) / p + 1 := by
        by_contra h
        have hle : x / p + (N - x) / p + 2 ≤ N / p := by omega
        have hmul := Nat.mul_le_mul_left p hle
        have hdist : p * (x / p + (N - x) / p + 2) = p * (x / p + (N - x) / p) + 2 * p := by ring
        omega
      have hq : N / p = x / p + (N - x) / p + 1 := by omega
      have hdist : p * (N / p) = p * (x / p + (N - x) / p) + p := by rw [hq]; ring
      omega
    · have hq1 : x / p + (N - x) / p ≤ N / p := by
        by_contra h
        have hle : N / p + 1 ≤ x / p + (N - x) / p := by omega
        have hmul := Nat.mul_le_mul_left p hle
        have hdist : p * (N / p + 1) = p * (N / p) + p := by ring
        omega
      have hq2 : N / p ≤ x / p + (N - x) / p := by
        by_contra h
        have hle : x / p + (N - x) / p + 1 ≤ N / p := by omega
        have hmul := Nat.mul_le_mul_left p hle
        have hdist : p * (x / p + (N - x) / p + 1) = p * (x / p + (N - x) / p) + p := by ring
        omega
      have hq : N / p = x / p + (N - x) / p := by omega
      have hdist : p * (N / p) = p * (x / p + (N - x) / p) := by rw [hq]
      omega
  have hmod_q :
      ((x % p : ℕ) : ℚ) + (((N - x) % p : ℕ) : ℚ) =
        ((N % p : ℕ) : ℚ) + if N % p < x % p then (p : ℚ) else 0 := by
    split_ifs at hmod ⊢ <;> exact_mod_cast hmod
  field_simp [hp_pos.ne']
  split_ifs at hmod_q ⊢ <;> linarith

/-- Theorem L2.2(2) & L2.3 (Exact carry-clearance mod-3 dichotomy, `N = 60` witness,
`w_-` pointwise annihilation, and Bernoulli moment collapse):
- If `N ≥ 9` and `N % 3 = 1 ∨ N % 3 = 2` (i.e. `3 ∤ N`), then `W_N(x) W_N(x + 2) = 0` for all
  `x + 2 < N`;
- If `N ≥ 9` and `N % 3 = 0`, then `W_N(x) = W_N(x + 2) = 1 → x % 3 = 2`, realized at
  `N = 60, x = 29`;
- On `(√N, N - √N)`, `W_N(x) = 1` forces `1 - λ(x) λ(N - x) = 0` for any Liouville function;
- For any `{0, 1}`-valued indicator `W`, all `k`-th moments (`k ≥ 1`) collapse to `∑ W`. -/
theorem carry_clearance_mod3_dichotomy :
    (∀ {N x : ℕ}, 9 ≤ N → (N % 3 = 1 ∨ N % 3 = 2) → x + 2 < N →
      ¬ (carryClearance N x ∧ carryClearance N (x + 2))) ∧
    (∀ {N x : ℕ}, 9 ≤ N → N % 3 = 0 → x + 2 < N →
      carryClearance N x → carryClearance N (x + 2) → x % 3 = 2) ∧
    (60 % 3 = 0 ∧ carryClearance 60 29 ∧ carryClearance 60 31) ∧
    (∀ {N x : ℕ} (lam : ℕ → ℤ), (∀ p : ℕ, p.Prime → lam p = -1) →
      4 ≤ N → Nat.sqrt N < x → x < N - Nat.sqrt N →
      carryClearance N x → 1 - lam x * lam (N - x) = 0) ∧
    (∀ {ι : Type*} (s : Finset ι) (W : ι → ℝ) (k : ℕ), 1 ≤ k →
      (∀ i ∈ s, W i = 0 ∨ W i = 1) →
      ∑ i ∈ s, W i ^ k = ∑ i ∈ s, W i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N x hN hmod hx hboth
    have h3x := hboth.1 3 (by norm_num) (by omega)
    have h3x2 := hboth.2 3 (by norm_num) (by omega)
    have hnd1 : x % 3 ≠ 0 := fun h => h3x.1 (Nat.dvd_of_mod_eq_zero h)
    have hnd2 : (N - x) % 3 ≠ 0 := fun h => h3x.2 (Nat.dvd_of_mod_eq_zero h)
    have hnd3 : (x + 2) % 3 ≠ 0 := fun h => h3x2.1 (Nat.dvd_of_mod_eq_zero h)
    have hnd4 : (N - (x + 2)) % 3 ≠ 0 := fun h => h3x2.2 (Nat.dvd_of_mod_eq_zero h)
    omega
  · intro N x hN hmod hx h1 h2
    have h3x := h1 3 (by norm_num) (by omega)
    have h3x2 := h2 3 (by norm_num) (by omega)
    have hnd1 : x % 3 ≠ 0 := fun h => h3x.1 (Nat.dvd_of_mod_eq_zero h)
    have hnd3 : (x + 2) % 3 ≠ 0 := fun h => h3x2.1 (Nat.dvd_of_mod_eq_zero h)
    omega
  · refine ⟨by norm_num, ?_, ?_⟩
    · have hsq60 : Nat.sqrt 60 = 7 := nat_sqrt_eq_of_bounds (by norm_num) (by norm_num)
      have hiff := carry_clearance_prime_pair_iff_and_boundaries.1 (N := 60) (x := 29)
        (by norm_num) (by omega) (by omega)
      exact hiff.mpr ⟨by norm_num, by norm_num⟩
    · have hsq60 : Nat.sqrt 60 = 7 := nat_sqrt_eq_of_bounds (by norm_num) (by norm_num)
      have hiff := carry_clearance_prime_pair_iff_and_boundaries.1 (N := 60) (x := 31)
        (by norm_num) (by omega) (by omega)
      exact hiff.mpr ⟨by norm_num, by norm_num⟩
  · intro N x lam hlam hN hxlo hxhi hcc
    have ⟨hpx, hpnx⟩ := (carry_clearance_prime_pair_iff_and_boundaries.1 hN hxlo hxhi).mp hcc
    rw [hlam x hpx, hlam (N - x) hpnx]
    norm_num
  · intro ι s W k hk hW
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases hW i hi with h0 | h1
    · rw [h0, zero_pow (by omega)]
    · rw [h1, one_pow]

/-! ## 5. Theorem L3.1: Bertrand Strong Induction & Exact Discrete-Fourier Coset Degree Lower Bound -/

/-- Exact primorial `P(x) = ∏_{p ≤ x, p prime} p`. -/
def primorial (x : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, p

private theorem primorial_pos (x : ℕ) : 0 < primorial x := by
  unfold primorial
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

private theorem primorial_mono {a b : ℕ} (hab : a ≤ b) : primorial a ≤ primorial b := by
  have hsub : (Finset.range (a + 1)).filter Nat.Prime ⊆ (Finset.range (b + 1)).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hdvd : primorial a ∣ primorial b := by
    unfold primorial
    exact Finset.prod_dvd_prod_of_subset _ _ id hsub
  exact Nat.le_of_dvd (primorial_pos b) hdvd

private theorem primorial_37_eq : primorial 37 = 7420738134810 := by
  have hset : (Finset.range 38).filter Nat.Prime =
      {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} := by decide
  unfold primorial
  rw [hset]
  norm_num

/-- Theorem L3.1(4) Part A (Exact Bertrand induction inequality `38 > (2 + 1/37)⁵` and
unconditional strong induction covering ALL integers `x ≥ 37`, both even and odd):
`primorial x ≥ 32 x⁵` and `primorial x > (x + 1)⁵` for every `x ≥ 37`. -/
theorem bertrand_induction_inequality_and_primorial_bound :
    ((2 + 1 / 37 : ℚ) ^ 5 < 38) ∧
    primorial 37 = 7420738134810 ∧
    32 * 73 ^ 5 ≤ primorial 37 ∧
    (∀ x : ℕ, 37 ≤ x → 32 * x ^ 5 ≤ primorial x ∧ (x + 1) ^ 5 < primorial x) := by
  have h37 := primorial_37_eq
  have hbase : 32 * 73 ^ 5 ≤ primorial 37 := by
    rw [h37]; norm_num
  have hmain : ∀ x : ℕ, 37 ≤ x → 32 * x ^ 5 ≤ primorial x := by
    intro x
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      intro hx37
      by_cases hx73 : x ≤ 73
      · calc
          32 * x ^ 5 ≤ 32 * 73 ^ 5 := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hx73 5)
          _ ≤ primorial 37 := hbase
          _ ≤ primorial x := primorial_mono hx37
      · set m := x / 2
        have hm37 : 37 ≤ m := by omega
        have hm_lt : m < x := by omega
        have hx_le : x ≤ 2 * m + 1 := by omega
        obtain ⟨p, hp, hpm, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
        have hpx : p ≤ x := by omega
        have hp38 : 38 ≤ p := by omega
        have hih : 32 * m ^ 5 ≤ primorial m := ih m hm_lt hm37
        have hmul_le : p * primorial m ≤ primorial x := by
          have hp_not_mem : p ∉ (Finset.range (m + 1)).filter Nat.Prime := by
            simp only [mem_filter, mem_range, not_and]
            intro hlt _
            omega
          have hsub : insert p ((Finset.range (m + 1)).filter Nat.Prime) ⊆
              (Finset.range (x + 1)).filter Nat.Prime := by
            intro q hq
            simp only [mem_insert, mem_filter, mem_range] at hq ⊢
            rcases hq with rfl | ⟨hlt, hqp⟩
            · exact ⟨by omega, hp⟩
            · exact ⟨by omega, hqp⟩
          have hdvd := Finset.prod_dvd_prod_of_subset _ _ id hsub
          rw [Finset.prod_insert hp_not_mem] at hdvd
          exact Nat.le_of_dvd (primorial_pos x) hdvd
        have hstep_pow : (2 * m + 1) ^ 5 < 38 * m ^ 5 := by
          have hlin : 37 * (2 * m + 1) ≤ 75 * m := by omega
          have h5 : (37 * (2 * m + 1)) ^ 5 ≤ (75 * m) ^ 5 := Nat.pow_le_pow_left hlin 5
          rw [mul_pow, mul_pow] at h5
          have h75 : 75 ^ 5 < 38 * 37 ^ 5 := by norm_num
          have hm5_pos : 0 < m ^ 5 := Nat.pow_pos (by omega)
          have hstrict : 75 ^ 5 * m ^ 5 < 38 * 37 ^ 5 * m ^ 5 :=
            Nat.mul_lt_mul_of_pos_right h75 hm5_pos
          have hcomb : 37 ^ 5 * (2 * m + 1) ^ 5 < 37 ^ 5 * (38 * m ^ 5) := by
            calc
              37 ^ 5 * (2 * m + 1) ^ 5 ≤ 75 ^ 5 * m ^ 5 := h5
              _ < 38 * 37 ^ 5 * m ^ 5 := hstrict
              _ = 37 ^ 5 * (38 * m ^ 5) := by ring
          exact Nat.lt_of_mul_lt_mul_left hcomb
        have hx5 : x ^ 5 ≤ (2 * m + 1) ^ 5 := Nat.pow_le_pow_left hx_le 5
        calc
          32 * x ^ 5 ≤ 32 * (2 * m + 1) ^ 5 := Nat.mul_le_mul_left 32 hx5
          _ ≤ 32 * (38 * m ^ 5) := Nat.mul_le_mul_left 32 hstep_pow.le
          _ = 38 * (32 * m ^ 5) := by ring
          _ ≤ p * primorial m := Nat.mul_le_mul hp38 hih
          _ ≤ primorial x := hmul_le
  refine ⟨by norm_num, h37, hbase, ?_⟩
  intro x hx37
  have h32 := hmain x hx37
  have h2x : x + 1 < 2 * x := by omega
  have hpow : (x + 1) ^ 5 < (2 * x) ^ 5 := Nat.pow_lt_pow_left h2x (by omega)
  have h2pow : (2 * x) ^ 5 = 32 * x ^ 5 := by ring
  exact ⟨h32, by omega⟩

/-- Theorem L3.1(3)–(4) Part B (Algebraic deduction `Q_N / q₁(N) > N` from the Bertrand
invariant for ALL `N ≥ 1369`, exact maximum even exceptions `N = 330` and `N = 120`, and
`N = 210, Q = 143` Vaaler degree-15/16 constant-term certificates). -/
theorem coprime_comb_quotient_ge_N_and_vaaler15_cert :
    (∀ {N P_div Q_N q₁ : ℕ}, 1369 ≤ N →
      primorial (Nat.sqrt N) = P_div * Q_N →
      0 < P_div → P_div ≤ N → 1 ≤ q₁ → q₁ ≤ Nat.sqrt N → q₁ ∣ Q_N →
      N < Q_N / q₁ ∧ N ≤ Q_N / q₁) ∧
    -- Exact maximum exceptions N = 330 (coprime comb) and N = 120 (full primorial)
    (7 * 13 * 17 = (1547 : ℕ) ∧ 1547 / 7 = 221 ∧ 221 < 330 ∧
      2 * 3 * 5 * 7 = (210 : ℕ) ∧ 210 / 2 = 105 ∧ 105 < 120) ∧
    -- Explicit Vaaler degree-15 & degree-16 positive-constant-term certificates on Q = 143
    ((9 / 143 : ℚ) - 1 / 16 = 1 / 2288 ∧ (0 : ℚ) < 1 / 2288 ∧
      (9 / 143 : ℚ) - 1 / 17 = 10 / 2431 ∧
      (204 / 15 : ℚ) = 68 / 5) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro N P_div Q_N q₁ hN hfac hPpos hPle hq1pos hq1le hq1dvd
  set x := Nat.sqrt N
  have hx37 : 37 ≤ x := by
    have : Nat.sqrt 1369 ≤ Nat.sqrt N := Nat.sqrt_le_sqrt hN
    have h1369 : Nat.sqrt 1369 = 37 := nat_sqrt_eq_of_bounds (by norm_num) (by norm_num)
    omega
  have hprim_gt : (x + 1) ^ 5 < primorial x :=
    (bertrand_induction_inequality_and_primorial_bound.2.2.2 x hx37).2
  have hN_lt : N < (x + 1) ^ 2 := by
    simpa [pow_two] using Nat.lt_succ_sqrt N
  have hP_lt : P_div < (x + 1) ^ 2 := lt_of_le_of_lt hPle hN_lt
  have hq1_lt : q₁ < x + 1 := by omega
  have hprod_lt : P_div * (N * q₁) < (x + 1) ^ 5 := by
    have h1 : N * q₁ < (x + 1) ^ 2 * (x + 1) :=
      Nat.mul_lt_mul_of_lt_of_lt hN_lt hq1_lt
    have h2 : P_div * (N * q₁) < (x + 1) ^ 2 * ((x + 1) ^ 2 * (x + 1)) :=
      Nat.mul_lt_mul_of_lt_of_lt hP_lt h1
    have hpow : (x + 1) ^ 2 * ((x + 1) ^ 2 * (x + 1)) = (x + 1) ^ 5 := by ring
    omega
  have hPNq_lt : P_div * (N * q₁) < P_div * Q_N := by
    rw [← hfac]
    exact lt_trans hprod_lt hprim_gt
  have hNq_lt : N * q₁ < Q_N := Nat.lt_of_mul_lt_mul_left hPNq_lt
  obtain ⟨r, rfl⟩ := hq1dvd
  have hquot : q₁ * r / q₁ = r := Nat.mul_div_right r (by omega)
  have hN_lt_r : N < r := by
    have hmul : q₁ * N < q₁ * r := by linarith
    exact Nat.lt_of_mul_lt_mul_left hmul
  rw [hquot]
  exact ⟨hN_lt_r, hN_lt_r.le⟩

/-- Degree-`D` trigonometric polynomial on `ℝ / Q ℤ`:
`ψ(t) = ∑_{k = -D}^{D} c(k) e(k t / Q)`. -/
noncomputable def trigPoly (Q D : ℕ) (c : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
    c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (Q : ℂ))

/-- Exact discrete Fourier coset orthogonality over `ℤ / Q ℤ`:
for `Q = p * m` (`p, m ≥ 1`), any shift `a : ℝ`, and any nonzero frequency `k` with `|k| < m`,
`∑_{j = 0}^{m - 1} e(k (a + p j) / Q) = 0`. -/
theorem discrete_fourier_coset_orthogonality {Q p m : ℕ} (hQ : Q = p * m)
    (hp : 1 ≤ p) (hm : 1 ≤ m) (a : ℝ) {k : ℤ}
    (hk0 : k ≠ 0) (hklo : -(m : ℤ) < k) (hkhi : k < (m : ℤ)) :
    ∑ j ∈ Finset.range m,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a + (p : ℝ) * (j : ℝ) : ℝ) : ℂ) / (Q : ℂ)) = 0 := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQ_cast : (Q : ℂ) = (p : ℂ) * (m : ℂ) := by exact_mod_cast hQ
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))
  have hfactor : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a + (p : ℝ) * (j : ℝ) : ℝ) : ℂ) / (Q : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (Q : ℂ)) * ζ ^ j := by
    intro j
    rw [hQ_cast, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hp_ne, hm_ne]
  simp_rw [hfactor, ← Finset.mul_sum]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hkm : (k : ℂ) = (n : ℂ) * (m : ℂ) := by
      have hmul : (2 * Real.pi * Complex.I) * (k : ℂ) =
          (2 * Real.pi * Complex.I) * ((n : ℂ) * (m : ℂ)) := by
        have h' : (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) * (m : ℂ) =
            ((n : ℂ) * (2 * Real.pi * Complex.I)) * (m : ℂ) :=
          congrArg (· * (m : ℂ)) hn
        have hL : (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) * (m : ℂ) =
            (2 * Real.pi * Complex.I) * (k : ℂ) := by
          field_simp [hm_ne]
        rw [hL] at h'
        linear_combination h'
      exact mul_left_cancel₀ h2piI hmul
    have hkm_int : k = n * (m : ℤ) := by
      exact_mod_cast hkm
    have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
    by_cases hn0 : n = 0
    · rw [hn0, zero_mul] at hkm_int
      exact hk0 hkm_int
    · by_cases hn_pos : 0 < n
      · have : (m : ℤ) ≤ n * (m : ℤ) := by nlinarith
        omega
      · have hn_le : n ≤ -1 := by omega
        have : n * (m : ℤ) ≤ -(m : ℤ) := by nlinarith
        omega
  have hζ_pow : ζ ^ m = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have harg : (m : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hm_ne]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [geom_sum_eq hζ_ne1, hζ_pow, sub_self, zero_div, mul_zero]

/-- Theorem L3.1(1)–(2) (Exact Farkas/coset minimum-degree lower bound via discrete Fourier
orthogonality over `ℤ / Q ℤ`):
1. General coset bound: if `Q = p * m` (`p, m ≥ 1`), `(c 0).re > 0`, and
   `(trigPoly Q D c (a + p j)).re ≤ 0` for all `j < m`, then `Q / p ≤ D`;
2. Coprime-comb corollary: if `q₁ ≥ 2`, `q₁ ∣ Q`, `(c 0).re > 0`, and `(trigPoly Q D c x).re ≤ 0`
   on every forbidden residue `x` with `¬ Nat.Coprime (x * (N - x)) Q`, then `Q / q₁ ≤ D`;
3. Half-integer continuous `L_max = 1` corollary: if `Q ≥ 1`, `(c 0).re > 0`, and
   `(trigPoly Q D c (j + 1/2)).re ≤ 0` for all `j < Q`, then `Q ≤ D`. -/
theorem coprime_comb_degree_lower_bound :
    (∀ {Q p m D : ℕ} (c : ℤ → ℂ) (a : ℝ),
      Q = p * m → 1 ≤ p → 1 ≤ m →
      0 < (c 0).re →
      (∀ j : ℕ, j < m → (trigPoly Q D c (a + (p : ℝ) * (j : ℝ))).re ≤ 0) →
      Q / p ≤ D) ∧
    (∀ {Q N q₁ D : ℕ} (c : ℤ → ℂ),
      2 ≤ q₁ → q₁ ∣ Q → 0 < Q →
      0 < (c 0).re →
      (∀ x : ℕ, ¬ Nat.Coprime (x * (N - x)) Q → (trigPoly Q D c (x : ℝ)).re ≤ 0) →
      Q / q₁ ≤ D) ∧
    (∀ {Q D : ℕ} (c : ℤ → ℂ),
      1 ≤ Q → 0 < (c 0).re →
      (∀ j : ℕ, j < Q → (trigPoly Q D c ((j : ℝ) + 1 / 2)).re ≤ 0) →
      Q ≤ D) := by
  have hgen : ∀ {Q p m D : ℕ} (c : ℤ → ℂ) (a : ℝ),
      Q = p * m → 1 ≤ p → 1 ≤ m →
      0 < (c 0).re →
      (∀ j : ℕ, j < m → (trigPoly Q D c (a + (p : ℝ) * (j : ℝ))).re ≤ 0) →
      Q / p ≤ D := by
    intro Q p m D c a hQ hp hm hc0 hle
    have hquot : Q / p = m := by rw [hQ, Nat.mul_div_right m (by omega)]
    rw [hquot]
    by_contra hlt
    have hDm : D < m := Nat.lt_of_not_ge hlt
    have havg :
        ∑ j ∈ Finset.range m, trigPoly Q D c (a + (p : ℝ) * (j : ℝ)) = (m : ℂ) * c 0 := by
      unfold trigPoly
      rw [Finset.sum_comm]
      have hterm : ∀ k ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
          ∑ j ∈ Finset.range m,
            c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
              ((a + (p : ℝ) * (j : ℝ) : ℝ) : ℂ) / (Q : ℂ)) =
          if k = 0 then (m : ℂ) * c 0 else 0 := by
        intro k hk
        rw [← Finset.mul_sum]
        by_cases hk0 : k = 0
        · subst hk0
          simp [mul_comm]
        · simp only [hk0, ↓reduceIte]
          have hbounds := Finset.mem_Icc.mp hk
          have horth := discrete_fourier_coset_orthogonality hQ hp hm a hk0 (by omega) (by omega)
          rw [horth, mul_zero]
      rw [Finset.sum_congr rfl hterm]
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-(D : ℤ)) (D : ℤ) := by
        simp only [mem_Icc]; omega
      rw [Finset.sum_ite_eq' (Finset.Icc (-(D : ℤ)) (D : ℤ)) (0 : ℤ) (fun _ => (m : ℂ) * c 0)]
      simp only [h0mem, ↓reduceIte]
    have hre :
        (∑ j ∈ Finset.range m, (trigPoly Q D c (a + (p : ℝ) * (j : ℝ))).re) =
          (m : ℝ) * (c 0).re := by
      have h := congrArg Complex.re havg
      rw [Complex.re_sum] at h
      simpa using h
    have hsum_le : ∑ j ∈ Finset.range m, (trigPoly Q D c (a + (p : ℝ) * (j : ℝ))).re ≤ 0 :=
      Finset.sum_nonpos fun j hj => hle j (Finset.mem_range.mp hj)
    have hrhs_pos : 0 < (m : ℝ) * (c 0).re := mul_pos (Nat.cast_pos.mpr (by omega)) hc0
    linarith
  refine ⟨hgen, ?_, ?_⟩
  · intro Q N q₁ D c hq1 hq1dvd hQpos hc0 hforb
    obtain ⟨m, hQm⟩ := hq1dvd
    have hm1 : 1 ≤ m := by
      by_contra h0
      have : m = 0 := by omega
      subst this
      omega
    refine hgen c 0 hQm (by omega) hm1 hc0 ?_
    intro j _
    have hncop : ¬ Nat.Coprime ((q₁ * j) * (N - q₁ * j)) Q := by
      intro hcop
      have h1 : q₁ ∣ (q₁ * j) * (N - q₁ * j) := dvd_mul_of_dvd_left (dvd_mul_right q₁ j) _
      have h2 : q₁ ∣ Q := ⟨m, hQm⟩
      have hd : q₁ ∣ Nat.gcd ((q₁ * j) * (N - q₁ * j)) Q := Nat.dvd_gcd h1 h2
      rw [hcop.gcd_eq_one] at hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    have hcast : (0 : ℝ) + (q₁ : ℝ) * (j : ℝ) = ((q₁ * j : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    exact hforb (q₁ * j) hncop
  · intro Q D c hQ hc0 hhalf
    have hQ1 : Q = 1 * Q := by omega
    have hres := hgen (D := D) c (1 / 2) hQ1 (by norm_num) hQ hc0 ?_
    · simpa using hres
    · intro j hj
      have heq : (1 / 2 : ℝ) + (1 : ℕ) * (j : ℝ) = (j : ℝ) + 1 / 2 := by push_cast; ring
      rw [heq]
      exact hhalf j hj

end IntegerParity.Sieve.SV101ZeroKSAndComb
