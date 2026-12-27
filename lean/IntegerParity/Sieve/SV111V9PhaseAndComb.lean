import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SV-111. Published Uniform-`N` `GL₂` V9 Closure, Complete Core I Phase Diagram & `10.2679%` Record, and Coprime Comb Constant `2`

Exact algebraic, matrix, rational-geometric, real-analytic, discrete-Fourier, and number-theoretic
theorems for Wave 5 Track P (`SV-111`):

- **Scope & Honesty Firewall (non-negotiable):**
  Integer binary Goldbach (`1 + 1`) is NOT proved here, and the fixed-even Selberg parity
  barrier `w_- = 1 - λ ⊗ λ` is NOT broken. Objective P1 operates strictly in the parity-insensitive
  V9 `B > A` half-plane and proves the sharp `(1/3, 1/6)` zero-overlap kissing barrier on rough
  `a`-rows; Objective P2 maps the exact continuous phase diagram of `SV-101` on `[0, 1/4]` and
  shatters `5 x + 4 y = 5` via `SV-102` M2 Dual-Order Side 2 (while leaving the diagonal wall
  `(6/11, 6/11)` and `[J, R]` untouched); Objective P3 proves the Tier 0 universal coprime comb
  degree theory and exact supremum constant `2` while quantifying the Vaaler spectral barriers.
  All seven assumption tiers (Tier 0, Tier I-ZeroKS, Tier I-`Sym³`, Tier I-`Sym⁴`, Published
  Tier I-B with zero preprints / zero `DI12`, isolated WhiteBox `DI12`, and isolated conditional
  `θ = 0`) are strictly separated, and no unproved estimate or conjecture is assumed as an axiom.

- **Objective P1 (100% Published Uniform-`N` `GL₂` Closure in V9 `B > A`):**
  * Lemma P1.A(2): exact non-squarefree cusp `1/w` Atkin–Lehner `2 × 2` integer matrix identity
    with `det γ = 1` and `r₁ ∣ γ 1 0`;
  * Theorem P1.1: symmetric published Type I upgrade across all 5 tiers (`2/3`, `143/204`,
    `77/108`, `137/192` beating `SV-91`'s `169/256` by `+41/768`, and isolated `θ = 0`: `3/4`);
  * Theorem P1.2 Engine 1 (balanced `w = 1/2`): exact areas across all tiers (`1/440`, `6/2023`,
    `7/1944`, `625/172032` `> 3.865×` Tier 0, closed-form `(1 - 2 θ_p)² / 168` on `[0, 3/20]`,
    isolated `θ = 0`: `1/168`);
  * Theorem P1.2 Engine 2 (unbalanced): exact pentagon `293/36960` (`> 27.52%` of `18/625`,
    `> 8.4348×` Tier 0), peak `u = 4/7`, exact `I_H2 / I_H4` transition `3/28 < 7/64`, and
    isolated `θ = 0` triangle `1/120` (`u = 7/12`);
  * Theorem P1.3: exact cubic `(1/3)³` threshold `a₀ > 11/36`, counterexample `(151/500, 199/1000)`
    failing at `w = 1/3`, and sharp kissing barrier at `(1/3, 1/6)`.
- **Objective P2 (Complete Exact Core I Phase Diagram on `[0, 1/4]` + Bonus Record `10.2679%`):**
  * Theorem P2.1: exact 5-line concurrence at `θ_p = 2/25, (x, y) = (13/25, 3/5)`, `c₁` notch
    witness at `9/100`, and exact `SV-101` L1.2 correction at `1/11` (`+125/6830208`, breaking at `7/76`);
  * Theorem P2.2: complete 12-piece `c₀`/M3 and 16-piece 4-block global `C¹([0, 1/4])` phase
    diagram with exact `lim_{θ_p → 0⁺} = 3125/16128`, `A'(0⁺) = -625/2016`, and unconditional `ℝ`
    algebraic roots & 6-digit brackets for ALL FOUR crossings (`10%`, `11%` splitting 4-block vs
    `c₀`/M3, `12%`, `15%`);
  * Bonus Theorem P2.3: NEW published M2 Dual-Order Side-2 records — Zero-KS `625/6336` (`9.8643%`,
    shattering `6 x + 20 y = 15`), `Sym⁴` `274375/2694384` (`10.1832%`), and Published Tier I-B
    NEW RECORD `874375/8515584` (`10.2679%`, `[6/25, 19/25]² = 29890439/39975936`, beating `SV-94`
    by `+15125/8515584 = +1375/774144` and shattering `5 x + 4 y = 5` at `y(1/2) = 281/448 > 5/8`),
    universal `c₁` Subcase 2a emptiness (`hi₂^{M2} > 6/25`), and sharpness escape witness.
- **Objective P3 (Universal Coprime Comb Degree Theory, Multi-Prime Laplacian Constant `2` & Vaaler Spectrum):**
  * Theorem P3.1: exact discrete Fourier pullback inequality `Q₀ ∣ Q → D_disc(Q)/Q ≥ D_disc(Q₀)/Q₀`,
    exact 1-residue Euler comb lower+upper identity `Q / p_min(Q)`, and universal 2-residue
    discrete Vaaler bound `⌊2 Q / (q₁ + 1)⌋ < 2 Q / q₁`;
  * Theorem P3.2: exact Dirichlet–Dirichlet Green's function norm `⌊(M + 1)² / 2⌋ ≤ 2 L(L + 1)`,
    exact Neumann–Dirichlet `T_L` inverse & column sum, unconditional `7 π / 2 < 11` and Neumann
    strict positivity under `11 L(L + 1) ≤ q₁`, exact algebraic 2-line PNT step for `sup = 2`,
    and concrete verified witnesses (`(67, 101), (71, 107), (137, 199)` and `N = 402, 2040, 3360`);
  * Theorem P3.3: exact unconditional `ℝ` Vaaler spectral cancellation `= sin(π t) / π` and
    certified `4 / π²` and `1 / π²` spectral bounds.
-/

open Finset

namespace IntegerParity.Sieve.SV111V9PhaseAndComb

/-! ## 1. Objective P1: 100% Published Uniform-`N` `GL₂` Closure in V9 `B > A` -/

/-- Lemma P1.A(2) (Exact non-squarefree cusp `1/w` Atkin–Lehner `2 × 2` integer matrix identity):
for ALL integers `v₁, w₁, e_v, e_w, l_v', l_w', x, y, s, k : ℤ` with Bézout identities
`v₁ * x - w₁ * y = 1` and `(w₁ * l_w') * s - 1 = (e_v * v₁) * k` (zero squarefreeness assumed on
`v = v₁ e_v l_v'` or `w = w₁ e_w l_w'`), setting `r₁ := v₁ * w₁`, `e₂ := e_v * e_w`,
`w_eff := w₁ * l_w'`, and
`γ := !![e_v * v₁ + s * w₁, -(e_v * y + s * x); r₁ * (l_w' + k), -(w_eff * y + x * v₁ * k)]`,
we have the exact `2 × 2` integer matrix identity
`diag(e₂, 1) * [[v v₁, 0], [w v v₁, v₁]] = γ * [[v₁ x, y], [r₁, v₁]] * [[v e_w, s], [0, e_v v₁]]`,
with `det γ = 1` and `r₁ ∣ γ 1 0` (so `γ ∈ Γ₀(r₁)` identically). -/
theorem non_squarefree_cusp_atkin_lehner_matrix_identity
    {v₁ w₁ e_v e_w l_v' l_w' x y s k : ℤ}
    (hbez1 : v₁ * x - w₁ * y = 1)
    (hbez2 : (w₁ * l_w') * s - 1 = (e_v * v₁) * k) :
    let r₁ : ℤ := v₁ * w₁
    let v : ℤ := v₁ * e_v * l_v'
    let w : ℤ := w₁ * e_w * l_w'
    let e₂ : ℤ := e_v * e_w
    let w_eff : ℤ := w₁ * l_w'
    let γ : Matrix (Fin 2) (Fin 2) ℤ :=
      !![e_v * v₁ + s * w₁, -(e_v * y + s * x);
         r₁ * (l_w' + k), -(w_eff * y + x * v₁ * k)]
    (!![e₂, (0 : ℤ); (0 : ℤ), 1] : Matrix (Fin 2) (Fin 2) ℤ) * !![v * v₁, 0; w * v * v₁, v₁] =
      γ * !![v₁ * x, y; r₁, v₁] * !![v * e_w, s; 0, e_v * v₁] ∧
    γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 ∧
    r₁ ∣ γ 1 0 := by
  intro r₁ v w e₂ w_eff γ
  refine ⟨?_, ?_, ⟨l_w' + k, rfl⟩⟩
  · ext i j
    match i, j with
    | 0, 0 =>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        r₁, v, w, e₂, w_eff, γ]
      have hmul : (e_v * v₁ + s * w₁) * (v₁ * x) + -(e_v * y + s * x) * (v₁ * w₁) =
          e_v * v₁ * (v₁ * x - w₁ * y) := by ring
      rw [hmul, hbez1]; ring
    | 0, 1 =>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        r₁, v, w, e₂, w_eff, γ]
      have h1 : (e_v * v₁ + s * w₁) * (v₁ * x) + -(e_v * y + s * x) * (v₁ * w₁) =
          e_v * v₁ * (v₁ * x - w₁ * y) := by ring
      have h2 : (e_v * v₁ + s * w₁) * y + -(e_v * y + s * x) * v₁ =
          -s * (v₁ * x - w₁ * y) := by ring
      rw [h1, h2, hbez1]; ring
    | 1, 0 =>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        r₁, v, w, e₂, w_eff, γ]
      have h1 : v₁ * w₁ * (l_w' + k) * (v₁ * x) + -(w₁ * l_w' * y + x * v₁ * k) * (v₁ * w₁) =
          v₁ * w₁ * l_w' * (v₁ * x - w₁ * y) := by ring
      rw [h1, hbez1]; ring
    | 1, 1 =>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        r₁, v, w, e₂, w_eff, γ]
      have h1 : v₁ * w₁ * (l_w' + k) * (v₁ * x) + -(w₁ * l_w' * y + x * v₁ * k) * (v₁ * w₁) =
          v₁ * w₁ * l_w' * (v₁ * x - w₁ * y) := by ring
      have h2 : v₁ * w₁ * (l_w' + k) * y + -(w₁ * l_w' * y + x * v₁ * k) * v₁ =
          -(v₁ * k) * (v₁ * x - w₁ * y) := by ring
      rw [h1, h2, hbez1]
      have h3 : (w₁ * l_w') * s = (e_v * v₁) * k + 1 := by linarith only [hbez2]
      calc
        0 * 0 + 1 * v₁ = v₁ * (w₁ * l_w' * s - e_v * v₁ * k) := by rw [h3]; ring
        _ = v₁ * w₁ * l_w' * 1 * s + -(v₁ * k) * 1 * (e_v * v₁) := by ring
  · dsimp only [γ, r₁, w_eff, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hkey :
        (e_v * v₁ + s * w₁) * -(w₁ * l_w' * y + x * v₁ * k) -
          -(e_v * y + s * x) * (v₁ * w₁ * (l_w' + k)) =
        (v₁ * x - w₁ * y) * (w₁ * l_w' * s - e_v * v₁ * k) := by ring
    rw [hkey, hbez1, show w₁ * l_w' * s - e_v * v₁ * k = 1 by linarith only [hbez2]]
    norm_num

/-- Published uniform-`N` symmetric Type I upper bound `hi_I^{pub}(u, v; θ_p)` (`SV-111` eq. (1.2)). -/
def hiTypeIPub (u v θ_p : ℚ) : ℚ :=
  max (min (1 - (2 / 3) * (u + v)) (5 / 2 - 2 * (u + v)))
    (max (min ((2 - u - v - θ_p) / 3) (7 / 8 - (u + v + θ_p) / 2))
      (min ((2 - u - v - 2 * θ_p) / 3) (1 - min u v - θ_p)))

/-- Theorem P1.1 (Published Type I symmetric upgrade across all 5 tiers):
- Exact `u ↔ v` symmetry `hiTypeIPub u v θ_p = hiTypeIPub v u θ_p`;
- Exact thresholds at `v = 1/2` (`u - 1/2 = hiTypeIPub u (1/2) θ_p`):
  * Zero-KS (`1/4`): `2/3` (`+1/24` over `SV-91`'s `5/8`);
  * `Sym³` (`5/34`): `143/204` (`+41/816` over `177/272`);
  * `Sym⁴` (`1/9`): `77/108` (`+23/432` over `95/144`);
  * Published Tier I-B (`7/64`): `137/192` (`+41/768` over `SV-91`'s `169/256`);
  * Isolated conditional `θ = 0`: `3/4` (`+1/20` over `7/10`);
- Strict interior feasibility `u - 1/2 < hiTypeIPub u (1/2) θ_p` for `1/2 ≤ u < 2/3` (Zero-KS)
  and `1/2 ≤ u < 137/192` (Tier I-B). -/
theorem published_type1_symmetric_upgrade :
    (∀ u v θ_p : ℚ, hiTypeIPub u v θ_p = hiTypeIPub v u θ_p) ∧
    (hiTypeIPub (2 / 3) (1 / 2) (1 / 4) = 2 / 3 - 1 / 2 ∧
      (2 / 3 : ℚ) - 5 / 8 = 1 / 24) ∧
    (hiTypeIPub (143 / 204) (1 / 2) (5 / 34) = 143 / 204 - 1 / 2 ∧
      (143 / 204 : ℚ) - 177 / 272 = 41 / 816) ∧
    (hiTypeIPub (77 / 108) (1 / 2) (1 / 9) = 77 / 108 - 1 / 2 ∧
      (77 / 108 : ℚ) - 95 / 144 = 23 / 432) ∧
    (hiTypeIPub (137 / 192) (1 / 2) (7 / 64) = 137 / 192 - 1 / 2 ∧
      (137 / 192 : ℚ) - 169 / 256 = 41 / 768) ∧
    (hiTypeIPub (3 / 4) (1 / 2) 0 = 3 / 4 - 1 / 2 ∧
      (3 / 4 : ℚ) - 7 / 10 = 1 / 20) ∧
    (∀ u : ℚ, 1 / 2 ≤ u → u < 2 / 3 → u - 1 / 2 < hiTypeIPub u (1 / 2) (1 / 4)) ∧
    (∀ u : ℚ, 1 / 2 ≤ u → u < 137 / 192 → u - 1 / 2 < hiTypeIPub u (1 / 2) (7 / 64)) := by
  refine ⟨?_, by norm_num [hiTypeIPub], by norm_num [hiTypeIPub], by norm_num [hiTypeIPub],
    by norm_num [hiTypeIPub], by norm_num [hiTypeIPub], ?_, ?_⟩
  · intro u v θ_p
    unfold hiTypeIPub
    rw [add_comm u v, min_comm u v]
    have h1 : 2 - u - v - θ_p = 2 - v - u - θ_p := by ring
    have h2 : 2 - u - v - 2 * θ_p = 2 - v - u - 2 * θ_p := by ring
    rw [h1, h2]
  · intro u hu0 hu1
    unfold hiTypeIPub
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    rw [lt_min_iff]
    exact ⟨by linarith only [hu1], by linarith only [hu1]⟩
  · intro u hu0 hu1
    unfold hiTypeIPub
    refine lt_of_lt_of_le ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [lt_min_iff]
    exact ⟨by linarith only [hu1], by linarith only [hu1]⟩

/-- Signed shoelace area of triangle `(p₁, p₂, p₃)` in `ℚ²`. -/
def triArea (p₁ p₂ p₃ : ℚ × ℚ) : ℚ :=
  ((p₂.1 - p₁.1) * (p₃.2 - p₁.2) - (p₃.1 - p₁.1) * (p₂.2 - p₁.2)) / 2

/-- Theorem P1.2 Engine 1 (Balanced `w = 1/2` V9 `B > A` exact triangles, closed-form area
`(1 - 2 θ_p)² / 168` on `[0, 3/20]`, and all 5 tiers):
- Exact closed-form triangle area `= (1 - 2 θ_p)² / 168` for ALL `θ_p : ℚ`, with boundary lines
  `a₀ + k₀ = 1/2`, `a₀ + 4 k₀ = 1 - θ_p`, `2 a₀ + k₀ = 1`;
- Zero-KS (`1/4`): vertices `(2/5, 1/10), (5/11, 1/11), (1/2, 0)`, area `1/440`, peak `u = 6/11`;
- `Sym³` (`5/34`): vertices `(13/34, 2/17), (107/238, 12/119), (1/2, 0)`, area `6/2023`, peak `u = 131/238`;
- `Sym⁴` (`1/9`): vertices `(10/27, 7/54), (4/9, 1/9), (1/2, 0)`, area `7/1944`, peak `u = 5/9`;
- Published Tier I-B (`7/64`): vertices `(71/192, 25/192), (199/448, 25/224), (1/2, 0)`,
  area `625/172032`, peak `u = 249/448`, strictly `> 3.865×` Tier 0 (`1/1064`) and `> 12.614%`
  of target triangle `18/625`;
- Isolated conditional `θ = 0`: vertices `(1/3, 1/6), (3/7, 1/7), (1/2, 0)`, area `1/168`, peak `u = 4/7`. -/
theorem v9_engine1_balanced_triangles_and_closed_form :
    (∀ θ_p : ℚ,
      let vL : ℚ × ℚ := ((1 + θ_p) / 3, (1 - 2 * θ_p) / 6)
      let vR : ℚ × ℚ := ((3 + θ_p) / 7, (1 - 2 * θ_p) / 7)
      let vB : ℚ × ℚ := (1 / 2, 0)
      triArea vB vR vL = (1 - 2 * θ_p) ^ 2 / 168 ∧
      vL.1 + vL.2 = 1 / 2 ∧ vL.1 + 4 * vL.2 = 1 - θ_p ∧
      vR.1 + 4 * vR.2 = 1 - θ_p ∧ 2 * vR.1 + vR.2 = 1 ∧
      vB.1 + vB.2 = 1 / 2 ∧ 2 * vB.1 + vB.2 = 1) ∧
    -- Zero-KS (1/4):
    (triArea (1 / 2, 0) (5 / 11, 1 / 11) (2 / 5, 1 / 10) = 1 / 440 ∧
      (5 / 11 : ℚ) + 1 / 11 = 6 / 11 ∧
      (2 / 5 : ℚ) + 6 * (1 / 10) = 1 ∧ (5 / 11 : ℚ) + 6 * (1 / 11) = 1) ∧
    -- Sym³ (5/34):
    (triArea (1 / 2, 0) (107 / 238, 12 / 119) (13 / 34, 2 / 17) = 6 / 2023 ∧
      (107 / 238 : ℚ) + 12 / 119 = 131 / 238 ∧
      (1 - 2 * (5 / 34 : ℚ)) ^ 2 / 168 = 6 / 2023) ∧
    -- Sym⁴ (1/9):
    (triArea (1 / 2, 0) (4 / 9, 1 / 9) (10 / 27, 7 / 54) = 7 / 1944 ∧
      (4 / 9 : ℚ) + 1 / 9 = 5 / 9 ∧
      (1 - 2 * (1 / 9 : ℚ)) ^ 2 / 168 = 7 / 1944) ∧
    -- Published Tier I-B (7/64):
    (triArea (1 / 2, 0) (199 / 448, 25 / 224) (71 / 192, 25 / 192) = 625 / 172032 ∧
      (199 / 448 : ℚ) + 25 / 224 = 249 / 448 ∧
      (1 - 2 * (7 / 64 : ℚ)) ^ 2 / 168 = 625 / 172032 ∧
      (3865 / 1000 : ℚ) < (625 / 172032) / (1 / 1064) ∧
      (12614 / 100000 : ℚ) < (625 / 172032) / (18 / 625)) ∧
    -- Isolated θ = 0:
    (triArea (1 / 2, 0) (3 / 7, 1 / 7) (1 / 3, 1 / 6) = 1 / 168 ∧
      (3 / 7 : ℚ) + 1 / 7 = 4 / 7 ∧
      (1 - 2 * (0 : ℚ)) ^ 2 / 168 = 1 / 168) := by
  refine ⟨?_, by norm_num [triArea], by norm_num [triArea], by norm_num [triArea],
    by norm_num [triArea], by norm_num [triArea]⟩
  intro θ_p vL vR vB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [vL, vR, vB, triArea] <;> ring

/-- Theorem P1.2 Engine 2 (Unbalanced prime / `L^{B₀}`-rough `k` pentagon `293/36960`, exact
`I_H2 / I_H4` transition `3/28 < 7/64`, and isolated `θ = 0` triangle `1/120`):
- Pentagon `conv{(3/10, 1/5), (4/11, 2/11), (19/48, 1/6), (3/7, 1/7), (1/2, 0)}` satisfies all 6
  defining inequalities (`2 a₀ + 7 k₀ ≤ 2`, `4 a₀ + 8 k₀ ≤ 3`, `8 a₀ + 17 k₀ ≤ 6`,
  `8 a₀ + 11 k₀ ≤ 5`, `2 a₀ + k₀ ≤ 1`, `a₀ + k₀ ≥ 1/2`) at all 5 vertices;
- Exact shoelace area `= 293/36960`, covering `> 27.526%` of V9 target `18/625` and
  `> 8.4348×` Tier 0 `1/1064` (exact ratio `8.434848...`), with global peak `u = 4/7` at `(3/7, 1/7)`;
- Exact `I_H2 / I_H4` transition at `(3/7, 1/7)`: `θ_p / 2 - 3/56 < 0 ↔ θ_p < 3/28`, and
  `3/28 < 7/64` with exact gap `7/64 - 3/28 = 1/448 > 0`;
- Isolated `θ = 0` triangle `conv{(3/10, 1/5), (5/12, 1/6), (1/2, 0)}`: exact area `1/120`, peak `7/12`. -/
theorem v9_engine2_unbalanced_pentagon_and_transition :
    let v1 : ℚ × ℚ := (3 / 10, 1 / 5)
    let v2 : ℚ × ℚ := (4 / 11, 2 / 11)
    let v3 : ℚ × ℚ := (19 / 48, 1 / 6)
    let v4 : ℚ × ℚ := (3 / 7, 1 / 7)
    let v5 : ℚ × ℚ := (1 / 2, 0)
    let pentArea : ℚ := triArea v5 v4 v3 + triArea v5 v3 v2 + triArea v5 v2 v1
    -- All 5 vertices satisfy the 6 defining inequalities:
    (∀ p ∈ ({v1, v2, v3, v4, v5} : Set (ℚ × ℚ)),
      2 * p.1 + 7 * p.2 ≤ 2 ∧ 4 * p.1 + 8 * p.2 ≤ 3 ∧
      8 * p.1 + 17 * p.2 ≤ 6 ∧ 8 * p.1 + 11 * p.2 ≤ 5 ∧
      2 * p.1 + p.2 ≤ 1 ∧ 1 / 2 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 4 / 7) ∧
    -- Exact shoelace area, target share, Tier 0 multiplier, and peak u = 4/7:
    (pentArea = 293 / 36960 ∧
      v4.1 + v4.2 = 4 / 7 ∧
      (27526 / 100000 : ℚ) < pentArea / (18 / 625) ∧
      (84348 / 10000 : ℚ) < pentArea / (1 / 1064) ∧
      pentArea / (1 / 1064) < (84349 / 10000 : ℚ)) ∧
    -- Exact I_H2 / I_H4 transition 3/28 < 7/64:
    ((∀ θ_p : ℚ, θ_p / 2 - 3 / 56 < 0 ↔ θ_p < 3 / 28) ∧
      (3 / 28 : ℚ) < 7 / 64 ∧ (7 / 64 : ℚ) - 3 / 28 = 1 / 448) ∧
    -- Isolated θ = 0 triangle:
    (triArea (1 / 2, 0) (5 / 12, 1 / 6) (3 / 10, 1 / 5) = 1 / 120 ∧
      (5 / 12 : ℚ) + 1 / 6 = 7 / 12 ∧ (293 / 36960 : ℚ) < 1 / 120) := by
  intro v1 v2 v3 v4 v5 pentArea
  refine ⟨?_, by norm_num [v1, v2, v3, v4, v5, pentArea, triArea],
    ⟨fun θ_p => by constructor <;> intro h <;> linarith only [h], by norm_num, by norm_num⟩,
    by norm_num [triArea]⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [v1, v2, v3, v4, v5]

/-- Engine 2 `I_H4` excess exponent `E2_H4(a₀, k₀, w)` (`SV-111` §1.4 Step 3). -/
def expE2H4 (a₀ k₀ w : ℚ) : ℚ :=
  let q := 3 * k₀
  let J := k₀ + w - a₀
  let H := a₀ + 2 * k₀ + w - 1
  let M'' := a₀ + 3 * k₀ + w - 1
  (1 / 2) * max 0 (1 / 2 - q) + (1 / 4) * max 0 (2 * J - q) + J / 2 +
    (1 / 4) * max 0 (2 * M'' - q) + H - (w - k₀)

/-- Theorem P1.3 (Rough-`a` cubic `(1/3)³` breakthrough threshold `a₀ > 11/36`, counterexample
`(151/500, 199/1000)` at `w = 1/3`, and sharp kissing barrier at `(1/3, 1/6)`):
1. Along the lower boundary `k₀ = 1/2 - a₀` at fixed cubic slice `w = 1/3` (`a₀ ∈ [3/10, 1/3]`),
   `expE2H4 a₀ (1/2 - a₀) (1/3) = 11/12 - 3 a₀`, which is `< 0` iff `a₀ > 11/36`;
2. Explicit counterexample `(151/500, 199/1000)`: strictly inside the `w = a₀` pentagon
   (`expE2H4 = -3/2000 < 0`), yet strictly fails at fixed cubic `w = 1/3` (`expE2H4 = 17/1200 > 0`);
3. Sharp kissing barrier: for ALL `θ_p ≥ 0`, `(1 + θ_p) / 3 ≥ 1/3` (exact gap `θ_p / 3 ≥ 0`), so
   the cubic interval `(11/36, 1/3)` and balanced interval `((1 + θ_p)/3, 1/2)` have EMPTY open
   overlap even at `θ_p = 0`, kissing only at the single boundary point `(1/3, 1/6)`. -/
theorem rough_a_cubic_threshold_and_kissing_barrier :
    (∀ a₀ : ℚ, 3 / 10 ≤ a₀ → a₀ ≤ 1 / 3 →
      expE2H4 a₀ (1 / 2 - a₀) (1 / 3) = 11 / 12 - 3 * a₀ ∧
      (expE2H4 a₀ (1 / 2 - a₀) (1 / 3) < 0 ↔ 11 / 36 < a₀)) ∧
    (expE2H4 (151 / 500) (199 / 1000) (151 / 500) = -3 / 2000 ∧
      expE2H4 (151 / 500) (199 / 1000) (1 / 3) = 17 / 1200 ∧
      (0 : ℚ) < expE2H4 (151 / 500) (199 / 1000) (1 / 3)) ∧
    (∀ θ_p : ℚ, 0 ≤ θ_p →
      (1 / 3 : ℚ) ≤ (1 + θ_p) / 3 ∧
      (1 + θ_p) / 3 - 1 / 3 = θ_p / 3 ∧
      ¬ ∃ a₀ : ℚ, a₀ < 1 / 3 ∧ (1 + θ_p) / 3 < a₀) ∧
    ((1 + (0 : ℚ)) / 3 = 1 / 3 ∧ (1 - 2 * (0 : ℚ)) / 6 = 1 / 6 ∧ (1 / 3 : ℚ) + 1 / 6 = 1 / 2) := by
  refine ⟨?_, by norm_num [expE2H4], ?_, by norm_num⟩
  · intro a₀ ha0 ha1
    have heq : expE2H4 a₀ (1 / 2 - a₀) (1 / 3) = 11 / 12 - 3 * a₀ := by
      unfold expE2H4
      have h1 : 1 / 2 - 3 * (1 / 2 - a₀) ≤ 0 := by linarith only [ha1]
      have h2 : 2 * (1 / 2 - a₀ + 1 / 3 - a₀) - 3 * (1 / 2 - a₀) ≤ 0 := by linarith only [ha0]
      have h3 : 2 * (a₀ + 3 * (1 / 2 - a₀) + 1 / 3 - 1) - 3 * (1 / 2 - a₀) ≤ 0 := by
        linarith only [ha0]
      dsimp only
      rw [max_eq_left h1, max_eq_left h2, max_eq_left h3]
      ring
    refine ⟨heq, ?_⟩
    rw [heq]
    constructor <;> intro h <;> linarith only [h]
  · intro θ_p hθ
    refine ⟨by linarith only [hθ], by ring, ?_⟩
    rintro ⟨a₀, h1, h2⟩
    linarith only [hθ, h1, h2]

/-! ## 2. Objective P2: Complete Exact Core I Phase Diagram & Bonus `10.2679%` Record -/

/-- Side 1 right endpoint `hi₁(x, y; t)` (`SV-94` / `SV-101` / `SV-111` §2.1, and identical to
`hi₂^{M2}(y, x; t)` under `SV-102` M2 Dual-Order Side 2). -/
def hi1SV101 (x y t : ℚ) : ℚ :=
  max (min (1 - (2 / 3) * (x + y)) (5 / 2 - 2 * (x + y)))
    (max (min ((2 - x - y - t) / 3) (7 / 8 - (x + y + t) / 2))
      (min ((2 - x - y - 2 * t) / 3) (1 - x - t)))

/-- Side 2 right endpoint `hi₂(y, x; t)` under fixed `SV-91` Side-2 order (`SV-101` / `SV-111` §2.1). -/
def hi2SV101 (y x t : ℚ) : ℚ :=
  max (min (1 - y - x / 3) (5 / 2 - 3 * y - x))
    (max (min ((2 - 2 * y - t) / 3) (7 / 8 - y - t / 2))
      (min ((2 - x - y - 2 * t) / 3) (1 - y - t)))

/-- Quadratic polynomial evaluation `c₀ + c₁ t + c₂ t²`. -/
def quadEval (c₀ c₁ c₂ t : ℚ) : ℚ :=
  c₀ + c₁ * t + c₂ * t ^ 2

/-- Quadratic derivative `c₁ + 2 c₂ t`. -/
def quadDeriv (c₁ c₂ t : ℚ) : ℚ :=
  c₁ + 2 * c₂ * t

/-- Theorem P2.1 (`c₁` Subcase 2a 5-line concurrence at `θ_p = 2/25`, explicit notch escape witness
at `9/100`, and exact `SV-101` L1.2 correction at `1/11` with true breakpoint `7/76`):
1. Exact 5-line concurrence at `θ_p = 2/25, (x, y) = (13/25, 3/5)`:
   `5 x + 4 y = 5`, `3 x + 2 y = 69/25`, `hi₂ = 6/25`, `2 h = 6/25`, `(2/5) y = 6/25`;
2. Explicit `c₁` Subcase 2a escape witness at `θ_p = 9/100 ∈ (2/25, 1/10)`, `(x, y) = (523/1000, 596/1000)`
   satisfying all 4 escape inequalities with `0 < y₁ ≤ h < c_min`;
3. Exact `SV-101` L1.2 correction: true breakpoint `7/76 > 1/11` (solving `5 x + 4 y = 5`,
   `5 x + 2 y = 4 - 2 t`, and `(2/5) y = 7/8 - y - t/2` — with exact 6-line concurrence at
   `(10/19, 45/76)` where `hi₂ = 9/38 = (2/5) y = 2 h` and `6 x + 20 y = 15` — uniquely yields
   `t = 7/76`), and at `θ_p = 1/11` true `c₀`/M3 `= 249125/2276736` strictly exceeds old quadratic
   `7625/69696` by `+125/6830208` (while 4-block drops by `529/4878720` to `933293/8537760`). -/
theorem core1_c1_notch_five_line_concurrence_and_sv101_correction :
    -- 1. Exact 5-line concurrence at (13/25, 3/5), t = 2/25:
    (let x : ℚ := 13 / 25
     let y : ℚ := 3 / 5
     let t : ℚ := 2 / 25
     let h : ℚ := x + y - 1
     5 * x + 4 * y = 5 ∧ 3 * x + 2 * y = 69 / 25 ∧
     hi2SV101 y x t = 6 / 25 ∧ 2 * h = 6 / 25 ∧ (2 / 5) * y = 6 / 25) ∧
    -- 2. Explicit c_1 Subcase 2a notch witness at t = 9/100, (523/1000, 596/1000):
    (let x : ℚ := 523 / 1000
     let y : ℚ := 596 / 1000
     let t : ℚ := 9 / 100
     let h : ℚ := x + y - 1
     let cmin : ℚ := x + 2 * y - 3 / 2
     let hi2 : ℚ := hi2SV101 y x t
     let y1 : ℚ := y - 6 / 25 - 2 * h
     hi2 < 6 / 25 ∧ 69 / 25 ≤ 3 * x + 2 * y ∧ hi2 ≤ 2 * h ∧ hi2 ≤ (2 / 5) * y ∧
     0 < y1 ∧ y1 ≤ h ∧ h < cmin) ∧
    -- 3. Exact SV-101 L1.2 correction at 1/11 & true breakpoint 7/76:
    ((1 / 11 : ℚ) < 7 / 76 ∧ (7 / 76 : ℚ) - 1 / 11 = 1 / 836 ∧
      (∀ x y t : ℚ, 5 * x + 4 * y = 5 → 5 * x + 2 * y = 4 - 2 * t →
        (2 / 5) * y = 7 / 8 - y - t / 2 → t = 7 / 76 ∧ x = 10 / 19 ∧ y = 45 / 76) ∧
      (hi2SV101 (45 / 76) (10 / 19) (7 / 76) = 9 / 38 ∧
        2 * ((10 / 19 : ℚ) + 45 / 76 - 1) = 9 / 38 ∧
        6 * (10 / 19 : ℚ) + 20 * (45 / 76) = 15) ∧
      quadEval (1625 / 8064) (-1375 / 1008) (13625 / 3528) (1 / 11) = 249125 / 2276736 ∧
      (625 / 6336 : ℚ) + (125 / 864) * (1 - 8 * (1 / 11)) ^ 2 = 7625 / 69696 ∧
      (249125 / 2276736 : ℚ) - 7625 / 69696 = 125 / 6830208 ∧
      quadEval (673 / 3360) (-335 / 252) (2125 / 588) (1 / 11) = 933293 / 8537760 ∧
      (249125 / 2276736 : ℚ) - 933293 / 8537760 = 529 / 4878720) := by
  refine ⟨by norm_num [hi2SV101], by norm_num [hi2SV101],
    by norm_num, by norm_num, ?_, by norm_num [hi2SV101], by norm_num [quadEval], by norm_num,
    by norm_num, by norm_num [quadEval], by norm_num⟩
  intro x y t h1 h2 h3
  exact ⟨by linarith only [h1, h2, h3], by linarith only [h1, h2, h3], by linarith only [h1, h2, h3]⟩

/-- Theorem P2.2(A) (Complete 12-piece `c₀`/M3 exact Core I phase diagram on `[0, 1/4]` with global
`C¹([0, 1/4])` smoothness and strict second-order phase transitions at ALL 11 breakpoints):
- Verifies exact `C⁰` continuity, exact `C¹` derivative matching, and strict `c₂a ≠ c₂b` jump at
  every single one of the 11 breakpoints `3/92, 1/16, 3/44, 21/268, 1/12, 1/11, 7/76, 1/8, 23/164, 3/20, 19/116`;
- Proves exact `θ_p → 0⁺` limit `3125/16128` with right derivative `-625/2016`, plateau `8375/91872`
  at `1/4`, and exact identity `4625/19008 - (125/54) t + (250/27) t² = 625/6336 + (125/864)(1 - 8 t)²`. -/
theorem core1_phase_diagram_c0_12piece_C1_smoothness :
    -- Endpoint values & SV-101 quadratic identity on [7/76, 1/8]:
    (quadEval (3125 / 16128) (-625 / 2016) (-11875 / 1008) 0 = 3125 / 16128 ∧
      quadDeriv (-625 / 2016) (-11875 / 1008) 0 = -625 / 2016 ∧
      quadEval (8375 / 91872) 0 0 (1 / 4) = 8375 / 91872 ∧
      (∀ t : ℚ, quadEval (4625 / 19008) (-125 / 54) (250 / 27) t =
        625 / 6336 + (125 / 864) * (1 - 8 * t) ^ 2)) ∧
    -- All 11 internal breakpoints: C⁰, C¹, and strict c₂a ≠ c₂b jump:
    -- 1. t = 3/92 (P01 -> P02)
    (quadEval (3125 / 16128) (-625 / 2016) (-11875 / 1008) (3 / 92) =
        quadEval (625 / 3024) (-625 / 567) (625 / 1701) (3 / 92) ∧
      quadDeriv (-625 / 2016) (-11875 / 1008) (3 / 92) =
        quadDeriv (-625 / 567) (625 / 1701) (3 / 92) ∧
      (-11875 / 1008 : ℚ) ≠ 625 / 1701) ∧
    -- 2. t = 1/16 (P02 -> P03)
    (quadEval (625 / 3024) (-625 / 567) (625 / 1701) (1 / 16) =
        quadEval (625 / 12096) (625 / 162) (-66875 / 1701) (1 / 16) ∧
      quadDeriv (-625 / 567) (625 / 1701) (1 / 16) =
        quadDeriv (625 / 162) (-66875 / 1701) (1 / 16) ∧
      (625 / 1701 : ℚ) ≠ -66875 / 1701) ∧
    -- 3. t = 3/44 (P03 -> P04)
    (quadEval (625 / 12096) (625 / 162) (-66875 / 1701) (3 / 44) =
        quadEval (1375 / 4032) (-125 / 27) (13000 / 567) (3 / 44) ∧
      quadDeriv (625 / 162) (-66875 / 1701) (3 / 44) =
        quadDeriv (-125 / 27) (13000 / 567) (3 / 44) ∧
      (-66875 / 1701 : ℚ) ≠ 13000 / 567) ∧
    -- 4. t = 21/268 (P04 -> C05)
    (quadEval (1375 / 4032) (-125 / 27) (13000 / 567) (21 / 268) =
        quadEval (2125 / 5376) (-12125 / 2016) (224125 / 7056) (21 / 268) ∧
      quadDeriv (-125 / 27) (13000 / 567) (21 / 268) =
        quadDeriv (-12125 / 2016) (224125 / 7056) (21 / 268) ∧
      (13000 / 567 : ℚ) ≠ 224125 / 7056) ∧
    -- 5. t = 1/12 (C05 -> C06)
    (quadEval (2125 / 5376) (-12125 / 2016) (224125 / 7056) (1 / 12) =
        quadEval (1625 / 8064) (-1375 / 1008) (13625 / 3528) (1 / 12) ∧
      quadDeriv (-12125 / 2016) (224125 / 7056) (1 / 12) =
        quadDeriv (-1375 / 1008) (13625 / 3528) (1 / 12) ∧
      (224125 / 7056 : ℚ) ≠ 13625 / 3528) ∧
    -- 6. t = 1/11 (C06 -> C07)
    (quadEval (1625 / 8064) (-1375 / 1008) (13625 / 3528) (1 / 11) =
        quadEval (13375 / 38016) (-14125 / 3024) (233375 / 10584) (1 / 11) ∧
      quadDeriv (-1375 / 1008) (13625 / 3528) (1 / 11) =
        quadDeriv (-14125 / 3024) (233375 / 10584) (1 / 11) ∧
      (13625 / 3528 : ℚ) ≠ 233375 / 10584) ∧
    -- 7. t = 7/76 (C07 -> C08)
    (quadEval (13375 / 38016) (-14125 / 3024) (233375 / 10584) (7 / 76) =
        quadEval (4625 / 19008) (-125 / 54) (250 / 27) (7 / 76) ∧
      quadDeriv (-14125 / 3024) (233375 / 10584) (7 / 76) =
        quadDeriv (-125 / 54) (250 / 27) (7 / 76) ∧
      (233375 / 10584 : ℚ) ≠ 250 / 27) ∧
    -- 8. t = 1/8 (C08 -> P13)
    (quadEval (4625 / 19008) (-125 / 54) (250 / 27) (1 / 8) =
        quadEval (-125 / 1056) (125 / 36) (-125 / 9) (1 / 8) ∧
      quadDeriv (-125 / 54) (250 / 27) (1 / 8) =
        quadDeriv (125 / 36) (-125 / 9) (1 / 8) ∧
      (250 / 27 : ℚ) ≠ -125 / 9) ∧
    -- 9. t = 23/164 (P13 -> P14)
    (quadEval (-125 / 1056) (125 / 36) (-125 / 9) (23 / 164) =
        quadEval (559375 / 1419264) (-6875 / 1792) (98125 / 8064) (23 / 164) ∧
      quadDeriv (125 / 36) (-125 / 9) (23 / 164) =
        quadDeriv (-6875 / 1792) (98125 / 8064) (23 / 164) ∧
      (-125 / 9 : ℚ) ≠ 98125 / 8064) ∧
    -- 10. t = 3/20 (P14 -> P15)
    (quadEval (559375 / 1419264) (-6875 / 1792) (98125 / 8064) (3 / 20) =
        quadEval (386125 / 1419264) (-11875 / 5376) (18125 / 2688) (3 / 20) ∧
      quadDeriv (-6875 / 1792) (98125 / 8064) (3 / 20) =
        quadDeriv (-11875 / 5376) (18125 / 2688) (3 / 20) ∧
      (98125 / 8064 : ℚ) ≠ 18125 / 2688) ∧
    -- 11. t = 19/116 (P15 -> P16)
    (quadEval (386125 / 1419264) (-11875 / 5376) (18125 / 2688) (19 / 116) =
        quadEval (8375 / 91872) 0 0 (19 / 116) ∧
      quadDeriv (-11875 / 5376) (18125 / 2688) (19 / 116) =
        quadDeriv 0 0 (19 / 116) ∧
      (18125 / 2688 : ℚ) ≠ 0) := by
  refine ⟨⟨by norm_num [quadEval], by norm_num [quadDeriv], by norm_num [quadEval],
      fun t => by unfold quadEval; ring⟩,
    by norm_num [quadEval, quadDeriv], by norm_num [quadEval, quadDeriv],
    by norm_num [quadEval, quadDeriv], by norm_num [quadEval, quadDeriv],
    by norm_num [quadEval, quadDeriv], by norm_num [quadEval, quadDeriv],
    by norm_num [quadEval, quadDeriv], by norm_num [quadEval, quadDeriv],
    by norm_num [quadEval, quadDeriv], by norm_num [quadEval, quadDeriv],
    by norm_num [quadEval, quadDeriv]⟩

/-- Theorem P2.2(B) (Complete 16-piece 4-block `c₁`-notch phase diagram on `(2/25, 1/10)` with global
`C¹([0, 1/4])` smoothness across ALL 7 inner notch transitions `2/25, 1/12, 111/1300, 1/11, 7/76, 19/200, 1/10`):
Together with `core1_phase_diagram_c0_12piece_C1_smoothness` (which establishes the remaining 8 outer
breakpoints), certifies exact `C⁰`, `C¹`, and strict `c₂a ≠ c₂b` second-order phase transitions at
ALL 15 internal breakpoints of the 16-piece 4-block curve. -/
theorem core1_phase_diagram_4blk_16piece_C1_smoothness :
    -- 1. t = 2/25 (P05 -> P06*)
    (quadEval (2125 / 5376) (-12125 / 2016) (224125 / 7056) (2 / 25) =
        quadEval (42577 / 112896) (-78475 / 14112) (204125 / 7056) (2 / 25) ∧
      quadDeriv (-12125 / 2016) (224125 / 7056) (2 / 25) =
        quadDeriv (-78475 / 14112) (204125 / 7056) (2 / 25) ∧
      (224125 / 7056 : ℚ) ≠ 204125 / 7056) ∧
    -- 2. t = 1/12 (P06* -> P07*)
    (quadEval (42577 / 112896) (-78475 / 14112) (204125 / 7056) (1 / 12) =
        quadEval (8359 / 37632) (-25975 / 14112) (46625 / 7056) (1 / 12) ∧
      quadDeriv (-78475 / 14112) (204125 / 7056) (1 / 12) =
        quadDeriv (-25975 / 14112) (46625 / 7056) (1 / 12) ∧
      (204125 / 7056 : ℚ) ≠ 46625 / 7056) ∧
    -- 3. t = 111/1300 (P07* -> P08*)
    (quadEval (8359 / 37632) (-25975 / 14112) (46625 / 7056) (111 / 1300) =
        quadEval (673 / 3360) (-335 / 252) (2125 / 588) (111 / 1300) ∧
      quadDeriv (-25975 / 14112) (46625 / 7056) (111 / 1300) =
        quadDeriv (-335 / 252) (2125 / 588) (111 / 1300) ∧
      (46625 / 7056 : ℚ) ≠ 2125 / 588) ∧
    -- 4. t = 1/11 (P08* -> P09*)
    (quadEval (673 / 3360) (-335 / 252) (2125 / 588) (1 / 11) =
        quadEval (16661 / 47520) (-3505 / 756) (115375 / 5292) (1 / 11) ∧
      quadDeriv (-335 / 252) (2125 / 588) (1 / 11) =
        quadDeriv (-3505 / 756) (115375 / 5292) (1 / 11) ∧
      (2125 / 588 : ℚ) ≠ 115375 / 5292) ∧
    -- 5. t = 7/76 (P09* -> P10*)
    (quadEval (16661 / 47520) (-3505 / 756) (115375 / 5292) (7 / 76) =
        quadEval (7393 / 23760) (-2245 / 594) (20375 / 1188) (7 / 76) ∧
      quadDeriv (-3505 / 756) (115375 / 5292) (7 / 76) =
        quadDeriv (-2245 / 594) (20375 / 1188) (7 / 76) ∧
      (115375 / 5292 : ℚ) ≠ 20375 / 1188) ∧
    -- 6. t = 19/200 (P10* -> P11*)
    (quadEval (7393 / 23760) (-2245 / 594) (20375 / 1188) (19 / 200) =
        quadEval (3965 / 19008) (-175 / 108) (625 / 108) (19 / 200) ∧
      quadDeriv (-2245 / 594) (20375 / 1188) (19 / 200) =
        quadDeriv (-175 / 108) (625 / 108) (19 / 200) ∧
      (20375 / 1188 : ℚ) ≠ 625 / 108) ∧
    -- 7. t = 1/10 (P11* -> P12)
    (quadEval (3965 / 19008) (-175 / 108) (625 / 108) (1 / 10) =
        quadEval (4625 / 19008) (-125 / 54) (250 / 27) (1 / 10) ∧
      quadDeriv (-175 / 108) (625 / 108) (1 / 10) =
        quadDeriv (-125 / 54) (250 / 27) (1 / 10) ∧
      (625 / 108 : ℚ) ≠ 250 / 27) := by
  norm_num [quadEval, quadDeriv]

/-- Theorem P2.2(C) (Unconditional `ℝ` exact algebraic roots and 6-digit brackets for ALL FOUR Core I
crossing thresholds `10%`, `11%` splitting 4-block vs `c₀`/M3, `12%`, and `15%`):
- `10%` (both): `r10 = (1 - √(129/13750))/8 ∈ (112892/10⁶, 112893/10⁶) ⊂ [1/10, 1/8]`;
- `11%` (4-block): `r11_4blk = (335/252 - √(410645/889056))/(2125/294) ∈ (89893/10⁶, 89894/10⁶) ⊂ [111/1300, 1/11]`;
- `11%` (`c₀`/M3): `r11_c0 = (1375/1008 - √(529945/1185408))/(13625/1764) ∈ (90040/10⁶, 90041/10⁶) ⊂ [1/12, 1/11]`;
- Strict `11%` splitting: `r11_4blk < r11_c0` with gap `> 146/10⁶`;
- `12%` (both): `r12 = (125/27 - √(9235/7938))/(26000/567) ∈ (77439/10⁶, 77440/10⁶) ⊂ [3/44, 21/268]`;
- `15%` (both): `r15 = (625/567 - √(485125/428652))/(1250/1701) ∈ (52332/10⁶, 52333/10⁶) ⊂ [3/92, 1/16]`. -/
theorem core1_phase_diagram_all_crossing_thresholds :
    let r10 : ℝ := (1 - Real.sqrt (129 / 13750)) / 8
    let r11_4blk : ℝ := (335 / 252 - Real.sqrt (410645 / 889056)) / (2125 / 294)
    let r11_c0 : ℝ := (1375 / 1008 - Real.sqrt (529945 / 1185408)) / (13625 / 1764)
    let r12 : ℝ := (125 / 27 - Real.sqrt (9235 / 7938)) / (26000 / 567)
    let r15 : ℝ := (625 / 567 - Real.sqrt (485125 / 428652)) / (1250 / 1701)
    -- Exact root equations:
    ((4625 / 19008 : ℝ) - (125 / 54) * r10 + (250 / 27) * r10 ^ 2 = 1 / 10 ∧
      (673 / 3360 : ℝ) - (335 / 252) * r11_4blk + (2125 / 588) * r11_4blk ^ 2 = 11 / 100 ∧
      (1625 / 8064 : ℝ) - (1375 / 1008) * r11_c0 + (13625 / 3528) * r11_c0 ^ 2 = 11 / 100 ∧
      (1375 / 4032 : ℝ) - (125 / 27) * r12 + (13000 / 567) * r12 ^ 2 = 12 / 100 ∧
      (625 / 3024 : ℝ) - (625 / 567) * r15 + (625 / 1701) * r15 ^ 2 = 15 / 100) ∧
    -- Certified 6-digit outward rational brackets & strict 11% splitting:
    ((112892 / 1000000 : ℝ) < r10 ∧ r10 < (112893 / 1000000 : ℝ)) ∧
    ((89893 / 1000000 : ℝ) < r11_4blk ∧ r11_4blk < (89894 / 1000000 : ℝ)) ∧
    ((90040 / 1000000 : ℝ) < r11_c0 ∧ r11_c0 < (90041 / 1000000 : ℝ)) ∧
    ((146 / 1000000 : ℝ) < r11_c0 - r11_4blk) ∧
    ((77439 / 1000000 : ℝ) < r12 ∧ r12 < (77440 / 1000000 : ℝ)) ∧
    ((52332 / 1000000 : ℝ) < r15 ∧ r15 < (52333 / 1000000 : ℝ)) := by
  intro r10 r11_4blk r11_c0 r12 r15
  have hs10 : Real.sqrt (129 / 13750) ^ 2 = 129 / 13750 := Real.sq_sqrt (by norm_num)
  have hs11a : Real.sqrt (410645 / 889056) ^ 2 = 410645 / 889056 := Real.sq_sqrt (by norm_num)
  have hs11b : Real.sqrt (529945 / 1185408) ^ 2 = 529945 / 1185408 := Real.sq_sqrt (by norm_num)
  have hs12 : Real.sqrt (9235 / 7938) ^ 2 = 9235 / 7938 := Real.sq_sqrt (by norm_num)
  have hs15 : Real.sqrt (485125 / 428652) ^ 2 = 485125 / 428652 := Real.sq_sqrt (by norm_num)
  have hb10 : (112892 / 1000000 : ℝ) < r10 ∧ r10 < (112893 / 1000000 : ℝ) := by
    have h1 : Real.sqrt (129 / 13750) < 1 - 8 * (112892 / 1000000) :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h2 : 1 - 8 * (112893 / 1000000) < Real.sqrt (129 / 13750) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    dsimp [r10]
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  have hb11a : (89893 / 1000000 : ℝ) < r11_4blk ∧ r11_4blk < (89894 / 1000000 : ℝ) := by
    have h1 : Real.sqrt (410645 / 889056) < 335 / 252 - (2125 / 294) * (89893 / 1000000) :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h2 : 335 / 252 - (2125 / 294) * (89894 / 1000000) < Real.sqrt (410645 / 889056) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    dsimp [r11_4blk]
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  have hb11b : (90040 / 1000000 : ℝ) < r11_c0 ∧ r11_c0 < (90041 / 1000000 : ℝ) := by
    have h1 : Real.sqrt (529945 / 1185408) < 1375 / 1008 - (13625 / 1764) * (90040 / 1000000) :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h2 : 1375 / 1008 - (13625 / 1764) * (90041 / 1000000) < Real.sqrt (529945 / 1185408) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    dsimp [r11_c0]
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  have hb12 : (77439 / 1000000 : ℝ) < r12 ∧ r12 < (77440 / 1000000 : ℝ) := by
    have h1 : Real.sqrt (9235 / 7938) < 125 / 27 - (26000 / 567) * (77439 / 1000000) :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h2 : 125 / 27 - (26000 / 567) * (77440 / 1000000) < Real.sqrt (9235 / 7938) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    dsimp [r12]
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  have hb15 : (52332 / 1000000 : ℝ) < r15 ∧ r15 < (52333 / 1000000 : ℝ) := by
    have h1 : Real.sqrt (485125 / 428652) < 625 / 567 - (1250 / 1701) * (52332 / 1000000) :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h2 : 625 / 567 - (1250 / 1701) * (52333 / 1000000) < Real.sqrt (485125 / 428652) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    dsimp [r15]
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hb10, hb11a, hb11b, by linarith only [hb11a.2, hb11b.1], hb12, hb15⟩
  · dsimp [r10]; nlinarith only [hs10]
  · dsimp [r11_4blk]; nlinarith only [hs11a]
  · dsimp [r11_c0]; nlinarith only [hs11b]
  · dsimp [r12]; nlinarith only [hs12]
  · dsimp [r15]; nlinarith only [hs15]

/-- Symmetric trapezoidal Core I area share of a 1-segment upper boundary `(x₀, y₀) → (x₁, y₁)`
above the diagonal `y = x`, divided by `Area([1/2, 37/50]²) = 36/625`. -/
def core1Trap1 (p₀ p₁ : ℚ × ℚ) : ℚ :=
  ((p₁.1 - p₀.1) * ((p₀.2 - p₀.1) + (p₁.2 - p₁.1))) / (36 / 625)

/-- Symmetric trapezoidal Core I area share of a 3-segment upper boundary
`(x₀, y₀) → (x₁, y₁) → (x₂, y₂) → (x₃, y₃)` above the diagonal `y = x`. -/
def core1Trap3 (p₀ p₁ p₂ p₃ : ℚ × ℚ) : ℚ :=
  core1Trap1 p₀ p₁ + core1Trap1 p₁ p₂ + core1Trap1 p₂ p₃

/-- Exact linear conversion from Core I share `c` to full `[6/25, 19/25]²` share
`368/507 + (36/169) * c`. -/
def fullSquareShare (c : ℚ) : ℚ :=
  368 / 507 + (36 / 169) * c

/-- Bonus Theorem P2.3(A) (NEW 100% Published Unconditional Core I Records via `SV-102` M2 Dual-Order
Side 2 — shattering BOTH `6 x + 20 y = 15` in Zero-KS AND `5 x + 4 y = 5` in `Sym⁴` & Tier I-B!):
1. **Pure Zero-KS (`1/4`) & `Sym³` (`5/34`):** segment `(1/2, 5/8) → (6/11, 6/11)`,
   Core I `= 625/6336` (`> 9.864%`, `[6/25, 19/25]² = 66643/89232`), beating `SV-101` `8375/91872`
   by exact `+125/16704`, and shattering `6 x + 20 y = 15` (`6(1/2) + 20(5/8) = 31/2 > 15`);
2. **`Sym⁴` (`1/9`, zero KS03 App. 2):** 4-vertex polygon `(1/2, 79/126) → (41/81, 101/162) →
   (14/27, 16/27) → (6/11, 6/11)`, Core I `= 274375/2694384` (`> 10.183%`,
   `[6/25, 19/25]² = 9455239/12648636`), already beating `SV-94` `61375/608256` by `+29125/31352832`;
3. **Published Tier I-B (`7/64`) NEW RECORD:** 4-vertex polygon `(1/2, 281/448) → (73/144, 359/576) →
   (25/48, 113/192) → (6/11, 6/11)`, Core I `= 874375/8515584` (`> 10.2679%`,
   `[6/25, 19/25]² = 29890439/39975936`), strictly beating `SV-94` `61375/608256` by exact
   `+15125/8515584 = +1375/774144`, and unconditionally shattering `5 x + 4 y = 5` at
   `y(1/2) = 281/448 > 5/8` (`5(1/2) + 4(281/448) = 561/112 > 5`). -/
theorem bonus_m2_core1_new_published_records :
    -- 1. Pure Zero-KS & Sym³ M2:
    (let cZKS := core1Trap1 (1 / 2, 5 / 8) (6 / 11, 6 / 11)
     cZKS = 625 / 6336 ∧
     fullSquareShare cZKS = 66643 / 89232 ∧
     (9864 / 100000 : ℚ) < cZKS ∧
     cZKS - 8375 / 91872 = 125 / 16704 ∧
     (15 : ℚ) < 6 * (1 / 2) + 20 * (5 / 8)) ∧
    -- 2. Sym⁴ M2:
    (let cS4 := core1Trap3 (1 / 2, 79 / 126) (41 / 81, 101 / 162) (14 / 27, 16 / 27) (6 / 11, 6 / 11)
     cS4 = 274375 / 2694384 ∧
     fullSquareShare cS4 = 9455239 / 12648636 ∧
     (10183 / 100000 : ℚ) < cS4 ∧
     cS4 - 61375 / 608256 = 29125 / 31352832 ∧
     (5 / 8 : ℚ) < 79 / 126) ∧
    -- 3. Published Tier I-B (7/64) NEW RECORD & vertex equations:
    (let v0 : ℚ × ℚ := (1 / 2, 281 / 448)
     let v1 : ℚ × ℚ := (73 / 144, 359 / 576)
     let v2 : ℚ × ℚ := (25 / 48, 113 / 192)
     let v3 : ℚ × ℚ := (6 / 11, 6 / 11)
     let cIB := core1Trap3 v0 v1 v2 v3
     cIB = 874375 / 8515584 ∧
     fullSquareShare cIB = 29890439 / 39975936 ∧
     (102679 / 1000000 : ℚ) < cIB ∧
     cIB - 61375 / 608256 = 15125 / 8515584 ∧
     (15125 / 8515584 : ℚ) = 1375 / 774144 ∧
     (5 / 8 : ℚ) < v0.2 ∧ (5 : ℚ) < 5 * v0.1 + 4 * v0.2 ∧
     8 * v0.1 + 14 * v0.2 = 13 - 2 * (7 / 64) ∧
     8 * v1.1 + 14 * v1.2 = 13 - 2 * (7 / 64) ∧
     5 * v1.1 + 2 * v1.2 = 4 - 2 * (7 / 64) ∧
     5 * v2.1 + 2 * v2.2 = 4 - 2 * (7 / 64) ∧
     7 * v2.1 + 4 * v2.2 = 6 ∧
     7 * v3.1 + 4 * v3.2 = 6) := by
  norm_num [core1Trap1, core1Trap3, fullSquareShare]

/-- Bonus Theorem P2.3(B) (Universal `c₁` Subcase 2a emptiness under M2 Dual-Order Side 2,
`I_H4^{M2}` `g`-series & weight-8 `λ`-convergence, and exact sharpness escape witness):
1. **Universal `hi₂^{M2} > 6/25` across ALL three M2 polygons** (proving `c₁` Subcase 2a is 100%
   EMPTY everywhere under M2 Dual-Order Side 2):
   - Zero-KS / `Sym³` polygon (`1/2 ≤ x`, `7 x + 4 y ≤ 6`): `x + y ≤ 9/8`, whence the `I_H4^{M2}`
     branch alone gives `6/25 < 1/4 ≤ hi1SV101 x y θ_p` for ALL `θ_p : ℚ`;
   - `Sym⁴` (`θ_p = 1/9`) & Tier I-B (`θ_p = 7/64`) polygons (`8 x + 14 y ≤ 13 - 2 θ_p`,
     `5 x + 2 y ≤ 4 - 2 θ_p`): `x + y ≤ 217/192` (maximized at Tier I-B vertex `(73/144, 359/576)`),
     whence for ALL `θ_p ≤ 1/9`, the `I_H2^{M2}` branch alone gives `6/25 < hi1SV101 x y θ_p`!
2. Exact `I_H4^{M2}` `g`-series exponent `-2 - 1/2 + 1/2 + 1/4 + 0 + 1/2 = -5/4 < -1` (`ζ(5/4)`
   convergence) and weight-8 `λ`-shell decay `-3 + 5/2 = -1/2 < 0`;
3. Sharpness escape witness at `(1/2, 281/448 + 1/1000)` just outside M2 Tier I-B: `hi₂^{M2} < c_min`,
   and with `s = (hi₂^{M2} + c_min) / 2`, `rem = y - 2 s`, we have `0 < rem ≤ h`, `hi₂^{M2} < s < c_min`,
   and `s + rem = y - s ∈ (y - c_min, y - hi₂^{M2})` avoiding `(h, hi₂^{M2}) ∪ (y - hi₂^{M2}, y - h)`. -/
theorem bonus_m2_c1_empty_and_sharpness_witness :
    (∀ x y θ_p : ℚ, x + y ≤ 9 / 8 → (6 / 25 : ℚ) < hi1SV101 x y θ_p) ∧
    (∀ x y : ℚ, 1 / 2 ≤ x → 7 * x + 4 * y ≤ 6 → x + y ≤ 9 / 8) ∧
    (∀ x y θ_p : ℚ, x + y ≤ 217 / 192 → θ_p ≤ 1 / 9 → (6 / 25 : ℚ) < hi1SV101 x y θ_p) ∧
    (∀ x y : ℚ, 8 * x + 14 * y ≤ 13 - 2 * (7 / 64) →
      5 * x + 2 * y ≤ 4 - 2 * (7 / 64) → x + y ≤ 217 / 192) ∧
    (∀ x y : ℚ, 8 * x + 14 * y ≤ 13 - 2 * (1 / 9) →
      5 * x + 2 * y ≤ 4 - 2 * (1 / 9) → x + y ≤ 217 / 192) ∧
    ((-2 : ℚ) - 1 / 2 + 1 / 2 + 1 / 4 + 0 + 1 / 2 = -5 / 4 ∧ (-5 / 4 : ℚ) < -1 ∧
      (-3 : ℚ) + 5 / 2 = -1 / 2) ∧
    (let x : ℚ := 1 / 2
     let y : ℚ := 281 / 448 + 1 / 1000
     let h : ℚ := x + y - 1
     let hi2 : ℚ := hi1SV101 x y (7 / 64)
     let cmin : ℚ := x + 2 * y - 3 / 2
     let s : ℚ := (hi2 + cmin) / 2
     let rem : ℚ := y - 2 * s
     hi2 < cmin ∧ 0 < rem ∧ rem ≤ h ∧ rem < cmin ∧ hi2 < s ∧ s < cmin ∧
     hi2 ≤ s ∧ s ≤ y - hi2 ∧ hi2 ≤ rem + s ∧ rem + s ≤ y - hi2 ∧
     y - h ≤ 2 * s) := by
  refine ⟨?_, fun x y hx h7 => by linarith only [hx, h7], ?_,
    fun x y h8 h5 => by linarith only [h8, h5], fun x y h8 h5 => by linarith only [h8, h5],
    by norm_num, by norm_num [hi1SV101]⟩
  · intro x y θ_p hxy
    unfold hi1SV101
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    rw [lt_min_iff]
    exact ⟨by linarith only [hxy], by linarith only [hxy]⟩
  · intro x y θ_p hxy hθ
    unfold hi1SV101
    refine lt_of_lt_of_le ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [lt_min_iff]
    exact ⟨by linarith only [hxy, hθ], by linarith only [hxy, hθ]⟩

/-! ## 3. Objective P3: Universal Coprime Comb Degree Theory, Laplacian Constant `2` & Vaaler Spectrum -/

private lemma geom_sum_mul_sub_one {ω : ℂ} (M : ℕ) :
    (ω - 1) * ∑ t ∈ Finset.range M, ω ^ t = ω ^ M - 1 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma sum_roots_of_unity_eq_zero {M k : ℕ} (hM : 0 < M) (hndvd : ¬ M ∣ k) :
    ∑ t ∈ Finset.range M,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (M : ℂ)) = 0 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ))
  have hterm : ∀ t : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (M : ℂ)) = ω ^ t := by
    intro t
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hsum_eq :
      ∑ t ∈ Finset.range M,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (M : ℂ)) =
      ∑ t ∈ Finset.range M, ω ^ t :=
    Finset.sum_congr rfl fun t _ => hterm t
  rw [hsum_eq]
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hωM : ω ^ M = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have harg : (M : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ)) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hMc]
    rw [harg]
    exact Complex.exp_nat_mul_two_pi_mul_I k
  have hω_ne1 : ω ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
    have hdiv : (k : ℂ) / (M : ℂ) = (n : ℂ) := by
      have hmul : (2 * Real.pi * Complex.I) * ((k : ℂ) / (M : ℂ)) =
          (2 * Real.pi * Complex.I) * (n : ℂ) := by
        calc
          (2 * Real.pi * Complex.I) * ((k : ℂ) / (M : ℂ))
              = 2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ) := by ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
      exact mul_left_cancel₀ h2piI hmul
    have hkc : ((k : ℤ) : ℂ) = ((n * (M : ℤ) : ℤ) : ℂ) := by
      push_cast
      have := (div_eq_iff hMc).mp hdiv
      exact this
    have hk_int : (k : ℤ) = n * (M : ℤ) := Int.cast_injective hkc
    have hdvd_int : (M : ℤ) ∣ (k : ℤ) := ⟨n, by linarith only [hk_int]⟩
    exact hndvd (Int.ofNat_dvd.mp hdvd_int)
  have hmul0 : (ω - 1) * ∑ t ∈ Finset.range M, ω ^ t = 0 := by
    rw [geom_sum_mul_sub_one M, hωM, sub_self]
  exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hω_ne1)

private lemma sum_range_mul_reindex {Q₀ M : ℕ} (hQ₀ : 0 < Q₀) (f : ℕ → ℂ) :
    ∑ y ∈ Finset.range (Q₀ * M), f y =
      ∑ y₀ ∈ Finset.range Q₀, ∑ t ∈ Finset.range M, f (y₀ + Q₀ * t) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p : ℕ × ℕ => p.1 + Q₀ * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rw [Finset.mem_range] at hp1 hp2 ⊢
    have hle : p.2 + 1 ≤ M := hp2
    have hmul : Q₀ * (p.2 + 1) ≤ Q₀ * M := Nat.mul_le_mul_left Q₀ hle
    have hstep : p.1 + Q₀ * p.2 < Q₀ * (p.2 + 1) := by nlinarith only [hp1]
    exact lt_of_lt_of_le hstep hmul
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨h11, _⟩
    rcases Finset.mem_product.mp hp₂ with ⟨h21, _⟩
    rw [Finset.mem_range] at h11 h21
    have hmod1 : (p₁.1 + Q₀ * p₁.2) % Q₀ = p₁.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h11]
    have hmod2 : (p₂.1 + Q₀ * p₂.2) % Q₀ = p₂.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h21]
    dsimp only at heq
    have h1eq : p₁.1 = p₂.1 := by rw [← hmod1, heq, hmod2]
    have h2eq : p₁.2 = p₂.2 := by nlinarith only [heq, h1eq, hQ₀]
    exact Prod.ext h1eq h2eq
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_range] at hy
    refine ⟨(y % Q₀, y / Q₀), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.mod_lt y hQ₀, Nat.div_lt_of_lt_mul hy⟩
    · exact Nat.mod_add_div y Q₀
  · intro _ _; rfl

/-- Theorem P3.1(3) (Exact Discrete Fourier Pullback Inequality `Q₀ ∣ Q → D_disc(Q)/Q ≥ D_disc(Q₀)/Q₀`):
For ANY `Q₀, M > 0` (`Q = Q₀ M`) and ANY measure `ν₀` on `range Q₀` with total mass `1` that
annihilates all Fourier frequencies `1 ≤ r ≤ D₀`, its uniform pullback `ν(y) := M⁻¹ ν₀(y % Q₀)`
on `range (Q₀ M)`:
1. Preserves forbidden-set support (`gcd(x, Q₀) > 1 → gcd(x, Q₀ M) > 1` for all `x`);
2. Has exact total mass `∑_{y < Q₀ M} ν(y) = 1`;
3. Annihilates EVERY Fourier frequency `1 ≤ k ≤ M (D₀ + 1) - 1` identically in `ℂ`;
4. Satisfies the exact normalized pullback ratio `(M (D₀ + 1)) / (Q₀ M) = (D₀ + 1) / Q₀`. -/
theorem coprime_comb_discrete_fourier_pullback {Q₀ M D₀ : ℕ} (hQ₀ : 0 < Q₀) (hM : 0 < M)
    (ν₀ : ℕ → ℂ) (hsum1 : ∑ y₀ ∈ Finset.range Q₀, ν₀ y₀ = 1)
    (hvanish : ∀ r : ℕ, 1 ≤ r → r ≤ D₀ →
      ∑ y₀ ∈ Finset.range Q₀,
        ν₀ y₀ * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (y₀ : ℂ) / (Q₀ : ℂ)) = 0) :
    let ν : ℕ → ℂ := fun y => (M : ℂ)⁻¹ * ν₀ (y % Q₀)
    (∀ x : ℕ, 1 < Nat.gcd x Q₀ → 1 < Nat.gcd x (Q₀ * M)) ∧
    (∑ y ∈ Finset.range (Q₀ * M), ν y = 1) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ M * (D₀ + 1) - 1 →
      ∑ y ∈ Finset.range (Q₀ * M),
        ν y * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ) / ((Q₀ * M : ℕ) : ℂ)) = 0) ∧
    (((M * (D₀ + 1) : ℕ) : ℚ) / ((Q₀ * M : ℕ) : ℚ) = ((D₀ + 1 : ℕ) : ℚ) / (Q₀ : ℚ)) := by
  intro ν
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hQ₀c : (Q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ₀.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hgt
    have hdvd : Nat.gcd x Q₀ ∣ Nat.gcd x (Q₀ * M) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left x Q₀) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right x Q₀) M)
    have hpos : 0 < Nat.gcd x (Q₀ * M) :=
      Nat.gcd_pos_of_pos_right x (Nat.mul_pos hQ₀ hM)
    exact lt_of_lt_of_le hgt (Nat.le_of_dvd hpos hdvd)
  · rw [sum_range_mul_reindex hQ₀ ν]
    have hinner : ∀ y₀ ∈ Finset.range Q₀, ∑ t ∈ Finset.range M, ν (y₀ + Q₀ * t) = ν₀ y₀ := by
      intro y₀ hy₀
      have hlt : y₀ < Q₀ := Finset.mem_range.mp hy₀
      have hconst : ∀ t ∈ Finset.range M, ν (y₀ + Q₀ * t) = (M : ℂ)⁻¹ * ν₀ y₀ := by
        intro t _
        dsimp [ν]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hMc, one_mul]
    rw [Finset.sum_congr rfl hinner, hsum1]
  · intro k hk1 hkmax
    rw [sum_range_mul_reindex hQ₀]
    have hfact : ∀ y₀ ∈ Finset.range Q₀,
        ∑ t ∈ Finset.range M,
          ν (y₀ + Q₀ * t) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((y₀ + Q₀ * t : ℕ) : ℂ) /
              ((Q₀ * M : ℕ) : ℂ)) =
        ((M : ℂ)⁻¹ * ν₀ y₀ *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y₀ : ℂ) / ((Q₀ * M : ℕ) : ℂ))) *
        ∑ t ∈ Finset.range M,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (M : ℂ)) := by
      intro y₀ hy₀
      have hlt : y₀ < Q₀ := Finset.mem_range.mp hy₀
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hν : ν (y₀ + Q₀ * t) = (M : ℂ)⁻¹ * ν₀ y₀ := by
        dsimp [ν]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      rw [hν, mul_assoc ((M : ℂ)⁻¹ * ν₀ y₀)]
      congr 1
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp [hQ₀c, hMc]
    rw [Finset.sum_congr rfl hfact]
    by_cases hdiv : M ∣ k
    · obtain ⟨r, rfl⟩ := hdiv
      have hr1 : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with rfl | hr0
        · simp at hk1
        · exact hr0
      have hrD : r ≤ D₀ := by
        have hlt : M * r < M * (D₀ + 1) := by
          have : 1 ≤ M * (D₀ + 1) := Nat.mul_pos hM (Nat.succ_pos D₀)
          omega
        exact Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_left hM).mp hlt)
      have htsum :
          ∑ t ∈ Finset.range M,
            Complex.exp (2 * Real.pi * Complex.I * ((M * r : ℕ) : ℂ) * (t : ℂ) / (M : ℂ)) =
          (M : ℂ) := by
        have h1 : ∀ t ∈ Finset.range M,
            Complex.exp (2 * Real.pi * Complex.I * ((M * r : ℕ) : ℂ) * (t : ℂ) / (M : ℂ)) = 1 := by
          intro t _
          have harg : 2 * Real.pi * Complex.I * ((M * r : ℕ) : ℂ) * (t : ℂ) / (M : ℂ) =
              ((r * t : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast
            field_simp [hMc]
          rw [harg]
          exact Complex.exp_nat_mul_two_pi_mul_I (r * t)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hsimp : ∀ y₀ ∈ Finset.range Q₀,
          ((M : ℂ)⁻¹ * ν₀ y₀ *
            Complex.exp (2 * Real.pi * Complex.I * ((M * r : ℕ) : ℂ) * (y₀ : ℂ) /
              ((Q₀ * M : ℕ) : ℂ))) *
            ∑ t ∈ Finset.range M,
              Complex.exp (2 * Real.pi * Complex.I * ((M * r : ℕ) : ℂ) * (t : ℂ) / (M : ℂ)) =
          ν₀ y₀ * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (y₀ : ℂ) / (Q₀ : ℂ)) := by
        intro y₀ _
        rw [htsum]
        have harg : 2 * Real.pi * Complex.I * ((M * r : ℕ) : ℂ) * (y₀ : ℂ) / ((Q₀ * M : ℕ) : ℂ) =
            2 * Real.pi * Complex.I * (r : ℂ) * (y₀ : ℂ) / (Q₀ : ℂ) := by
          push_cast
          field_simp [hQ₀c, hMc]
        rw [harg]
        calc
          (M : ℂ)⁻¹ * ν₀ y₀ *
              Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (y₀ : ℂ) / (Q₀ : ℂ)) * (M : ℂ)
              = ((M : ℂ)⁻¹ * (M : ℂ)) * (ν₀ y₀ *
                  Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (y₀ : ℂ) / (Q₀ : ℂ))) := by ring
          _ = ν₀ y₀ * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (y₀ : ℂ) / (Q₀ : ℂ)) := by
                rw [inv_mul_cancel₀ hMc, one_mul]
      rw [Finset.sum_congr rfl hsimp]
      exact hvanish r hr1 hrD
    · have h0 := sum_roots_of_unity_eq_zero hM hdiv
      have hzero : ∀ y₀ ∈ Finset.range Q₀,
          ((M : ℂ)⁻¹ * ν₀ y₀ *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y₀ : ℂ) / ((Q₀ * M : ℕ) : ℂ))) *
            ∑ t ∈ Finset.range M,
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (M : ℂ)) = 0 := by
        intro y₀ _
        rw [h0, mul_zero]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
  · have hQ₀q : (Q₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQ₀.ne'
    have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    push_cast
    field_simp [hQ₀q, hMq]

/-- Theorem P3.1(1)–(2) (Exact 1-residue Euler comb identity `D_disc(Q) = Q / p_min(Q)` and
universal 2-residue discrete Vaaler bound `⌊2 Q / (q₁ + 1)⌋ < 2 Q / q₁`):
1. For EVERY `Q ≥ 2` with `q₁ := Q.minFac`:
   - `q₁.Prime`, `q₁ ∣ Q`, every `1 ≤ x < q₁` satisfies `Nat.Coprime x Q` (`(0, q₁) ∩ ℤ ⊆ S_Q^{(1)}`);
   - Lower bound: the uniform measure on `q₁ ℤ / Q ℤ` annihilates all `1 ≤ k < Q / q₁` identically;
   - Upper bound: at `D = Q / q₁`, Vaaler zero-frequency equals `q₁² / (Q (Q + q₁)) > 0`;
2. For EVERY `Q ≥ 2`, `q₁ ≥ 3`, and `L_max` with `2 (L_max + 1) ≥ q₁ + 1`:
   - `Q / (L_max + 1) ≤ 2 * Q / (q₁ + 1)` in `ℕ`;
   - `((2 * Q / (q₁ + 1) : ℕ) : ℚ) < (2 * Q : ℚ) / q₁` (strict ratio `< 2` independent of `ω(Q)`!);
   - At `D := Q / (L_max + 1)`, exact Vaaler zero-frequency `(L_max + 1) / Q - 1 / (D + 1) > 0`. -/
theorem single_residue_euler_comb_and_vaaler_bounds :
    (∀ Q : ℕ, 2 ≤ Q →
      let q₁ := Q.minFac
      let M := Q / q₁
      q₁.Prime ∧ q₁ ∣ Q ∧
      (∀ x : ℕ, 1 ≤ x → x < q₁ → Nat.Coprime x Q) ∧
      (∀ k : ℕ, 1 ≤ k → k < M →
        ∑ t ∈ Finset.range M,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((q₁ * t : ℕ) : ℂ) / (Q : ℂ)) = 0) ∧
      ((q₁ : ℚ) / (Q : ℚ) - 1 / ((M : ℚ) + 1) =
        (q₁ : ℚ) ^ 2 / ((Q : ℚ) * ((Q : ℚ) + (q₁ : ℚ))) ∧
        (0 : ℚ) < (q₁ : ℚ) / (Q : ℚ) - 1 / ((M : ℚ) + 1))) ∧
    (∀ Q q₁ L_max : ℕ, 2 ≤ Q → 3 ≤ q₁ → q₁ + 1 ≤ 2 * (L_max + 1) →
      let D := Q / (L_max + 1)
      D ≤ 2 * Q / (q₁ + 1) ∧
      ((2 * Q / (q₁ + 1) : ℕ) : ℚ) < (2 * (Q : ℚ)) / (q₁ : ℚ) ∧
      (0 : ℚ) < ((L_max + 1 : ℕ) : ℚ) / (Q : ℚ) - 1 / ((D + 1 : ℕ) : ℚ)) := by
  constructor
  · intro Q hQ q₁ M
    have hQ1 : Q ≠ 1 := by omega
    have hq1_p : q₁.Prime := Nat.minFac_prime hQ1
    have hq1_dvd : q₁ ∣ Q := Nat.minFac_dvd Q
    have hQ_eq : Q = q₁ * M := (Nat.mul_div_cancel' hq1_dvd).symm
    have hM_pos : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h0 | hpos
      · rw [h0, mul_zero] at hQ_eq; omega
      · exact hpos
    refine ⟨hq1_p, hq1_dvd, ?_, ?_, ?_⟩
    · intro x hx1 hxq
      by_contra hnc
      set g := Nat.gcd x Q
      have hp : g.minFac.Prime := Nat.minFac_prime hnc
      have hpg : g.minFac ∣ g := Nat.minFac_dvd g
      have hpx : g.minFac ∣ x := dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hpQ : g.minFac ∣ Q := dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have hge : q₁ ≤ g.minFac := Nat.minFac_le_of_dvd hp.two_le hpQ
      have hle : g.minFac ≤ x := Nat.le_of_dvd (by omega) hpx
      omega
    · intro k hk1 hkM
      have hndvd : ¬ M ∣ k := fun hd => by
        have := Nat.le_of_dvd (by omega) hd
        omega
      have hq1c : (q₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq1_p.pos.ne'
      have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
      have hcongr :
          ∑ t ∈ Finset.range M,
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((q₁ * t : ℕ) : ℂ) / (Q : ℂ)) =
          ∑ t ∈ Finset.range M,
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (M : ℂ)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        congr 1
        rw [hQ_eq]
        push_cast
        field_simp [hq1c, hMc]
      rw [hcongr]
      exact sum_roots_of_unity_eq_zero hM_pos hndvd
    · have hQq : (Q : ℚ) = (q₁ : ℚ) * (M : ℚ) := by exact_mod_cast hQ_eq
      have hQpos : (0 : ℚ) < (Q : ℚ) := by positivity
      have hq1pos : (0 : ℚ) < (q₁ : ℚ) := Nat.cast_pos.mpr hq1_p.pos
      have hM1pos : (0 : ℚ) < (M : ℚ) + 1 := by positivity
      have hQp1 : (0 : ℚ) < (Q : ℚ) + (q₁ : ℚ) := by linarith only [hQpos, hq1pos]
      have hid : (q₁ : ℚ) / (Q : ℚ) - 1 / ((M : ℚ) + 1) =
          (q₁ : ℚ) ^ 2 / ((Q : ℚ) * ((Q : ℚ) + (q₁ : ℚ))) := by
        rw [hQq]
        have hM1_ne : (M : ℚ) + 1 ≠ 0 := hM1pos.ne'
        have hqM_ne : (q₁ : ℚ) * (M : ℚ) ≠ 0 := (mul_pos hq1pos (Nat.cast_pos.mpr hM_pos)).ne'
        have hsum_ne : (q₁ : ℚ) * (M : ℚ) + (q₁ : ℚ) ≠ 0 := by linarith only [hQq, hQp1]
        field_simp [hq1pos.ne', hM1_ne, hqM_ne, hsum_ne]
        ring
      refine ⟨hid, ?_⟩
      rw [hid]
      positivity
  · intro Q q₁ L_max hQ hq₁ hL D
    have hL1_pos : 0 < L_max + 1 := Nat.succ_pos L_max
    have hq1_pos : (0 : ℚ) < (q₁ : ℚ) := by positivity
    have hq1p1_pos : (0 : ℚ) < ((q₁ + 1 : ℕ) : ℚ) := by positivity
    have hQpos : (0 : ℚ) < (Q : ℚ) := by positivity
    have hD_le : D ≤ 2 * Q / (q₁ + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < q₁ + 1)]
      have h1 : D * (L_max + 1) ≤ Q := Nat.div_mul_le_self Q (L_max + 1)
      have h2 : D * (q₁ + 1) ≤ D * (2 * (L_max + 1)) := Nat.mul_le_mul_left D hL
      calc
        D * (q₁ + 1) ≤ D * (2 * (L_max + 1)) := h2
        _ = 2 * (D * (L_max + 1)) := by ring
        _ ≤ 2 * Q := Nat.mul_le_mul_left 2 h1
    have hfloor_lt : ((2 * Q / (q₁ + 1) : ℕ) : ℚ) < (2 * (Q : ℚ)) / (q₁ : ℚ) := by
      have hnat : (2 * Q / (q₁ + 1)) * (q₁ + 1) ≤ 2 * Q := Nat.div_mul_le_self (2 * Q) (q₁ + 1)
      have hrat : ((2 * Q / (q₁ + 1) : ℕ) : ℚ) * ((q₁ + 1 : ℕ) : ℚ) ≤ 2 * (Q : ℚ) := by
        exact_mod_cast hnat
      have hle_div : ((2 * Q / (q₁ + 1) : ℕ) : ℚ) ≤ (2 * (Q : ℚ)) / ((q₁ + 1 : ℕ) : ℚ) :=
        (le_div_iff₀ hq1p1_pos).mpr hrat
      have hstrict : (2 * (Q : ℚ)) / ((q₁ + 1 : ℕ) : ℚ) < (2 * (Q : ℚ)) / (q₁ : ℚ) := by
        rw [div_lt_div_iff₀ hq1p1_pos hq1_pos]
        push_cast
        nlinarith only [hQpos]
      exact lt_of_le_of_lt hle_div hstrict
    have hvaaler : (0 : ℚ) < ((L_max + 1 : ℕ) : ℚ) / (Q : ℚ) - 1 / ((D + 1 : ℕ) : ℚ) := by
      have hgt_nat : Q < (D + 1) * (L_max + 1) := by
        dsimp [D]
        have hrem := Nat.div_add_mod Q (L_max + 1)
        have hmlt := Nat.mod_lt Q hL1_pos
        nlinarith only [hrem, hmlt]
      have hgt_q : (Q : ℚ) < ((D + 1 : ℕ) : ℚ) * ((L_max + 1 : ℕ) : ℚ) := by
        exact_mod_cast hgt_nat
      have hD1_pos : (0 : ℚ) < ((D + 1 : ℕ) : ℚ) := by positivity
      rw [sub_pos, div_lt_div_iff₀ hD1_pos hQpos]
      linarith only [hgt_q]
    exact ⟨hD_le, hfloor_lt, hvaaler⟩

/-- Theorem P3.2(1) (Exact 1D Laplacian Green's function norm bounds, unconditional `7 π / 2 < 11`,
and Neumann-series strict positivity criterion under `11 L(L + 1) ≤ q₁`):
1. Dirichlet–Dirichlet norm: `(2 L + 1)² / 2 = 2 L(L + 1)` and `M ≤ 2 L → (M + 1)² / 2 ≤ 2 L(L + 1)`
   for ALL `M, L : ℕ`;
2. Neumann–Dirichlet column sum: `2 * ∑ i ∈ range L, (L - i) = L * (L + 1)` for ALL `L : ℕ`;
3. Unconditional `ℝ` analytic constant `7 * Real.pi / 2 < 11` (via `Real.pi_lt_d4`);
4. Exact Neumann-series strict positivity criterion: if `0 ≤ gInv < 2 L(L + 1)`, `0 ≤ nR, nr`,
   `nR + nr < 7 π / (4 q₁)`, `0 < q₁`, and `11 L(L + 1) ≤ q₁`, then `gInv * nR + gInv * nr < 1`,
   `gInv * nR < 1`, and `gInv * nr / (1 - gInv * nR) < 1` (yielding `1 - ‖c‖₁ > 0`!). -/
theorem laplacian_green_bound_and_neumann_positivity :
    (∀ L : ℕ, (2 * L + 1) ^ 2 / 2 = 2 * L * (L + 1)) ∧
    (∀ M L : ℕ, M ≤ 2 * L → (M + 1) ^ 2 / 2 ≤ 2 * L * (L + 1)) ∧
    (∀ L : ℕ, 2 * ∑ i ∈ Finset.range L, (L - i) = L * (L + 1)) ∧
    ((7 * Real.pi / 2 : ℝ) < 11) ∧
    (∀ (L : ℕ) (gInv nR nr q₁ : ℝ),
      0 ≤ gInv → gInv < 2 * (L : ℝ) * ((L : ℝ) + 1) →
      0 ≤ nR → 0 ≤ nr → nR + nr < 7 * Real.pi / (4 * q₁) →
      0 < q₁ → 11 * (L : ℝ) * ((L : ℝ) + 1) ≤ q₁ →
      gInv * nR + gInv * nr < 1 ∧ gInv * nR < 1 ∧ gInv * nr / (1 - gInv * nR) < 1) := by
  have hdd_eq : ∀ L : ℕ, (2 * L + 1) ^ 2 / 2 = 2 * L * (L + 1) := by
    intro L
    have hexp : (2 * L + 1) ^ 2 = 2 * (2 * L * (L + 1)) + 1 := by ring
    rw [hexp]
    omega
  have hpi7 : (7 * Real.pi / 2 : ℝ) < 11 := by
    have hlt : Real.pi < 3.1416 := Real.pi_lt_d4
    linarith only [hlt]
  refine ⟨hdd_eq, ?_, ?_, hpi7, ?_⟩
  · intro M L hML
    have hsq : (M + 1) ^ 2 ≤ (2 * L + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [← hdd_eq L]
    exact Nat.div_le_div_right hsq
  · intro L
    induction L with
    | zero => simp
    | succ n ih =>
      have hsplit : ∑ i ∈ Finset.range (n + 1), (n + 1 - i) =
          (n + 1) + ∑ i ∈ Finset.range n, (n - i) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ]
        omega
      rw [hsplit, mul_add, ih]
      ring
  · intro L gInv nR nr q₁ hg0 hgLt hR0 hr0 hRr hq0 h11
    have hsum_nonneg : 0 ≤ nR + nr := by linarith only [hR0, hr0]
    have hL_nonneg : (0 : ℝ) ≤ (L : ℝ) * ((L : ℝ) + 1) := by positivity
    have hprod1 : gInv * (nR + nr) < (2 * (L : ℝ) * ((L : ℝ) + 1)) * (7 * Real.pi / (4 * q₁)) := by
      have h1 : gInv * (nR + nr) ≤ (2 * (L : ℝ) * ((L : ℝ) + 1)) * (nR + nr) :=
        mul_le_mul_of_nonneg_right hgLt.le hsum_nonneg
      have h2Lpos : 0 < 2 * (L : ℝ) * ((L : ℝ) + 1) := lt_of_le_of_lt hg0 hgLt
      have h2 : (2 * (L : ℝ) * ((L : ℝ) + 1)) * (nR + nr) <
          (2 * (L : ℝ) * ((L : ℝ) + 1)) * (7 * Real.pi / (4 * q₁)) :=
        mul_lt_mul_of_pos_left hRr h2Lpos
      exact lt_of_le_of_lt h1 h2
    have hrhs_le : (2 * (L : ℝ) * ((L : ℝ) + 1)) * (7 * Real.pi / (4 * q₁)) ≤ 1 := by
      have heq : (2 * (L : ℝ) * ((L : ℝ) + 1)) * (7 * Real.pi / (4 * q₁)) =
          ((7 * Real.pi / 2) * ((L : ℝ) * ((L : ℝ) + 1))) / q₁ := by
        field_simp [hq0.ne']
        ring
      rw [heq, div_le_one hq0]
      nlinarith only [hpi7, hL_nonneg, h11]
    have htot : gInv * nR + gInv * nr < 1 := by linarith only [hprod1, hrhs_le]
    have hgnr : 0 ≤ gInv * nr := mul_nonneg hg0 hr0
    have hgR_lt : gInv * nR < 1 := by linarith only [htot, hgnr]
    have hden_pos : 0 < 1 - gInv * nR := by linarith only [hgR_lt]
    have hneum : gInv * nr / (1 - gInv * nR) < 1 := by
      rw [div_lt_one hden_pos]
      linarith only [htot]
    exact ⟨htot, hgR_lt, hneum⟩

/-- Theorem P3.2(2) (Exact algebraic step for the 2-line Tier 0 PNT proof of `sup = 2` and explicit
verified witnesses `(67, 101), (71, 107), (137, 199)` and `N = 402, 2040, 3360`):
1. For any `0 < ε < 1/4`, `X > 0`, `X ≤ q₁ ≤ (1 + ε/3) X`, `(1 + 2ε/3) X ≤ q₂ ≤ (1 + ε) X`:
   - `(ε/3) X ≤ q₂ - q₁ ≤ ε X`;
   - `(q₁ - 1) / (q₂ - q₁) + 1 ≤ 3 / ε + 2`;
   - Whenever `11 * (3 / ε + 2) * (3 / ε + 3) ≤ X`, every `0 ≤ L ≤ 3 / ε + 2` obeys `11 L(L + 1) ≤ q₁`;
   - `2 / (1 + ε) ≤ 2 * q₁ / q₂`;
2. Concrete verified prime pairs satisfying `11 L(L + 1) ≤ q₁`: `(67, 101)`, `(71, 107)`, `(137, 199)`;
3. Concrete Goldbach even witnesses `N = 402` (`Q₀ = 35`, `8/7`), `N = 2040` (`Q₀ = 77`, `14/11`),
   and `N = 3360` (`Q₀ = 143`, `21/13 > 1615/1000`). -/
theorem pnt_supremum_two_algebraic_step_and_witnesses :
    (∀ ε X q₁ q₂ : ℝ, 0 < ε → ε < 1 / 4 → 0 < X →
      X ≤ q₁ → q₁ ≤ (1 + ε / 3) * X →
      (1 + 2 * ε / 3) * X ≤ q₂ → q₂ ≤ (1 + ε) * X →
      (ε / 3) * X ≤ q₂ - q₁ ∧ q₂ - q₁ ≤ ε * X ∧
      (q₁ - 1) / (q₂ - q₁) + 1 ≤ 3 / ε + 2 ∧
      (∀ L : ℝ, 0 ≤ L → L ≤ 3 / ε + 2 → 11 * (3 / ε + 2) * (3 / ε + 3) ≤ X →
        11 * L * (L + 1) ≤ q₁) ∧
      2 / (1 + ε) ≤ 2 * q₁ / q₂) ∧
    (Nat.Prime 67 ∧ Nat.Prime 101 ∧ 11 * ((67 - 1) / (101 - 67) + 1) * ((67 - 1) / (101 - 67) + 2) ≤ 67 ∧
      Nat.Prime 71 ∧ Nat.Prime 107 ∧ 11 * ((71 - 1) / (107 - 71) + 1) * ((71 - 1) / (107 - 71) + 2) ≤ 71 ∧
      Nat.Prime 137 ∧ Nat.Prime 199 ∧ 11 * ((137 - 1) / (199 - 137) + 1) * ((137 - 1) / (199 - 137) + 2) ≤ 137) ∧
    (402 % 35 = 17 ∧ (1 : ℚ) < 8 / 7 ∧
      2040 % 77 = 38 ∧ (127 / 100 : ℚ) < 14 / 11 ∧
      3360 % 143 = 71 ∧ (1615 / 1000 : ℚ) < 21 / 13) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro ε X q₁ q₂ hε0 hε4 hX hq1lo hq1hi hq2lo hq2hi
  have hd_lo : (ε / 3) * X ≤ q₂ - q₁ := by nlinarith only [hq1hi, hq2lo]
  have hd_hi : q₂ - q₁ ≤ ε * X := by nlinarith only [hq1lo, hq2hi]
  have hd_pos : 0 < q₂ - q₁ := by nlinarith only [hε0, hX, hd_lo]
  have hq2_pos : 0 < q₂ := by nlinarith only [hε0, hX, hq2lo]
  have h1e_pos : 0 < 1 + ε := by linarith only [hε0]
  have hL_le : (q₁ - 1) / (q₂ - q₁) + 1 ≤ 3 / ε + 2 := by
    have hstep : (q₁ - 1) / (q₂ - q₁) ≤ 3 / ε + 1 := by
      rw [div_le_iff₀ hd_pos]
      have hmul : (3 / ε + 1) * ((ε / 3) * X) = (1 + ε / 3) * X := by
        field_simp [hε0.ne']
      have hpos3 : 0 < 3 / ε + 1 := by positivity
      have hle2 : (3 / ε + 1) * ((ε / 3) * X) ≤ (3 / ε + 1) * (q₂ - q₁) :=
        mul_le_mul_of_nonneg_left hd_lo hpos3.le
      linarith only [hq1hi, hmul, hle2]
    linarith only [hstep]
  have hrat : 2 / (1 + ε) ≤ 2 * q₁ / q₂ := by
    rw [div_le_div_iff₀ h1e_pos hq2_pos]
    nlinarith only [hq1lo, hq2hi, hε0]
  refine ⟨hd_lo, hd_hi, hL_le, ?_, hrat⟩
  intro L hL0 hL_ub hX_big
  have h1 : L * (L + 1) ≤ (3 / ε + 2) * (3 / ε + 3) := by nlinarith only [hL0, hL_ub]
  nlinarith only [h1, hX_big, hq1lo]

/-- Theorem P3.3 (Exact unconditional Vaaler spectral cancellation identity in `ℝ` and certified
`4 / π²` & `1 / π²` universal spectral limits):
1. For ALL `t : ℝ` with `t ≠ 0` and `Real.sin (Real.pi * t) ≠ 0` (in particular EVERY `t ∈ (0, 1)`!),
   `(sin(π t) / (π t)) * ((1 - t) * (π t) * cos(π t) / sin(π t) + t) - (1 - t) * cos(π t) = sin(π t) / π`;
2. Certified unconditional bounds via `Real.pi_gt_d6` & `Real.pi_lt_d6`:
   - `405284 / 10⁶ < 4 / Real.pi ^ 2 < 405285 / 10⁶`;
   - `101321 / 10⁶ < 1 / Real.pi ^ 2 < 101322 / 10⁶`;
   - `(4 / Real.pi ^ 2) / (1 / Real.pi ^ 2) = 4`. -/
theorem vaaler_spectral_cancellation_and_pi_sq_bounds :
    (∀ t : ℝ, t ≠ 0 → Real.sin (Real.pi * t) ≠ 0 →
      (Real.sin (Real.pi * t) / (Real.pi * t)) *
          ((1 - t) * (Real.pi * t) * Real.cos (Real.pi * t) / Real.sin (Real.pi * t) + t) -
        (1 - t) * Real.cos (Real.pi * t) = Real.sin (Real.pi * t) / Real.pi) ∧
    (∀ t : ℝ, 0 < t → t < 1 → t ≠ 0 ∧ Real.sin (Real.pi * t) ≠ 0) ∧
    ((405284 / 1000000 : ℝ) < 4 / Real.pi ^ 2 ∧ 4 / Real.pi ^ 2 < (405285 / 1000000 : ℝ)) ∧
    ((101321 / 1000000 : ℝ) < 1 / Real.pi ^ 2 ∧ 1 / Real.pi ^ 2 < (101322 / 1000000 : ℝ)) ∧
    ((4 / Real.pi ^ 2) / (1 / Real.pi ^ 2) = 4) := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi2_pos : (0 : ℝ) < Real.pi ^ 2 := pow_pos hpi_pos 2
  have hpi2_lo : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith only [hpi_lo]
  have hpi2_hi : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith only [hpi_hi, hpi_pos]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro t ht hsin
    have hpit : Real.pi * t ≠ 0 := mul_ne_zero Real.pi_ne_zero ht
    field_simp [hpit, hsin, Real.pi_ne_zero]
    ring
  · intro t ht0 ht1
    refine ⟨ht0.ne', ?_⟩
    have h0 : 0 < Real.pi * t := mul_pos hpi_pos ht0
    have hlt : Real.pi * t < Real.pi := by nlinarith only [hpi_pos, ht1]
    exact (Real.sin_pos_of_pos_of_lt_pi h0 hlt).ne'
  · rw [lt_div_iff₀ hpi2_pos]; linarith only [hpi2_hi]
  · rw [div_lt_iff₀ hpi2_pos]; linarith only [hpi2_lo]
  · rw [lt_div_iff₀ hpi2_pos]; linarith only [hpi2_hi]
  · rw [div_lt_iff₀ hpi2_pos]; linarith only [hpi2_lo]
  · field_simp [hpi2_pos.ne']

end IntegerParity.Sieve.SV111V9PhaseAndComb
