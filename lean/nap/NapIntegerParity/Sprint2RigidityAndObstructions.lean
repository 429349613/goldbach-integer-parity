import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# companion studies (SV-75/SV-76/IP-31/IP-32) Rigidity Thresholds, Multiplicative-Sidon Bridges & Parity Obstructions

Author: `nap`

Contents:
1. Theorem `IP-25+` (companion studies): Exact quadratic-to-linear collapse eliminating `r, r'` and
   `Q * Q'` whenever `2 * α * β = 1` (both scalar and `Fin K` vector forms), exact zero-Goldbach
   lock `p + q ≤ 1 → p*q - √(p(1-p)q(1-q)) ≤ 0`, exact Fréchet–Hoeffding pigeonhole domination
   `p*q - √(p(1-p)q(1-q)) ≤ max 0 (p + q - 1)`, strict domination on the open supercritical
   region, and weighted fiber lock.
2. Unified `(θ, α)` Boolean–GRH Rigidity Threshold & Circularity Metatheorem (companion studies Spark C):
   exact derivation of `M ≥ 4*α^2 / (4*α - θ)`, recovery of `IP-28` T2 at `α = 1` (`16/15, 8/7, 4/3`),
   Boolean `M = 1` threshold `4*α*(1-α) < θ`, exact GRH (`θ = 1/2`) threshold `(2 + √2)/4`, and
   Circularity Metatheorem `C4` (`4*α > θ*(1+α)` and `2*(1-α)*U > (1-α^2)/α^2 * R`).
3. Multiplicative-Sidon `C_4` Non-Degeneracy, Quadratic-Product Intersection & 7th Kill Adversary
   `A_del` (companion studies Wild Spark 2): strict non-degeneracy of bipartite `C_4`, prime
   quadratic-product equivalence `p * q = M^2 - t^2 ↔ {p, q} = {M - t, M + t}`, symmetric-difference
   Goldbach stability `|r_A(N) - r_P(N)| ≤ 2 |A △ P|`, prime Sidon vanishing `E_×^{off}(P) = 0`,
   and full construction + exact half-count deficit of `A_del(N)`.
4. Joint-Product Euler Totient, Dual-Torus Exponents, `SV-59` Non-Multiplicative Variational
   Identity, Asymmetric `P^-` Switching Dominance, and `SV-62` Parity Realization (companion studies,
   companion study, companion study).
-/

namespace NapIntegerParity

open scoped BigOperators

/-! ## Section 1: Theorem `IP-25+` Quadratic-to-Linear Collapse & Pigeonhole Domination -/

/-- Exact scalar elimination of `r, r'` and `Q * Q'` when `2 * α * β = 1`. -/
theorem ip25_plus_quadratic_collapse_general (Q Q' r r' α β c : ℝ) (hαβ : 2 * α * β = 1) :
    Q * Q' - (α * (r - 1 + Q) + β * (r' - 1 + Q') -
      (α * (r - 1) + β * (r' - 1) + c)) ^ 2 =
      -α ^ 2 * Q ^ 2 - β ^ 2 * Q' ^ 2 + 2 * α * c * Q + 2 * β * c * Q' - c ^ 2 := by
  have h1 : α * (r - 1 + Q) + β * (r' - 1 + Q') - (α * (r - 1) + β * (r' - 1) + c) =
      α * Q + β * Q' - c := by ring
  rw [h1]
  have h2 : Q * Q' - (α * Q + β * Q' - c) ^ 2 =
      (1 - 2 * α * β) * (Q * Q') - α ^ 2 * Q ^ 2 - β ^ 2 * Q' ^ 2 +
        2 * α * c * Q + 2 * β * c * Q' - c ^ 2 := by ring
  rw [h2, hαβ]
  ring

/-- For Boolean indicators `Q^2 = Q`, `Q'^2 = Q'`, the quadratic minorant collapses identically
to a purely linear functional of `(Q, Q')` independent of `r, r'`. -/
theorem ip25_plus_quadratic_to_linear_boolean (Q Q' r r' α β c : ℝ)
    (hαβ : 2 * α * β = 1) (hQ : Q ^ 2 = Q) (hQ' : Q' ^ 2 = Q') :
    Q * Q' - (α * (r - 1 + Q) + β * (r' - 1 + Q') -
      (α * (r - 1) + β * (r' - 1) + c)) ^ 2 =
      (2 * α * c - α ^ 2) * Q + (2 * β * c - β ^ 2) * Q' - c ^ 2 := by
  rw [ip25_plus_quadratic_collapse_general Q Q' r r' α β c hαβ, hQ, hQ']
  ring

/-- Multi-coordinate (`Fin K`) vector form of Theorem `IP-25+`: eliminating `r, r'` and `Q * Q'`
whenever `2 * ∑ i, α i * β i = 1` on Boolean `(Q, Q')`. -/
theorem ip25_plus_vector_collapse_boolean {K : ℕ} (Q Q' r r' : ℝ)
    (α β c : Fin K → ℝ) (hαβ : 2 * ∑ i, α i * β i = 1)
    (hQ : Q ^ 2 = Q) (hQ' : Q' ^ 2 = Q') :
    Q * Q' - ∑ i, (α i * (r - 1 + Q) + β i * (r' - 1 + Q') -
      (α i * (r - 1) + β i * (r' - 1) + c i)) ^ 2 =
      (2 * (∑ i, α i * c i) - ∑ i, α i ^ 2) * Q +
      (2 * (∑ i, β i * c i) - ∑ i, β i ^ 2) * Q' - ∑ i, c i ^ 2 := by
  have hterm : ∀ i : Fin K,
      (α i * (r - 1 + Q) + β i * (r' - 1 + Q') -
        (α i * (r - 1) + β i * (r' - 1) + c i)) ^ 2 =
      (α i ^ 2 * Q ^ 2 + β i ^ 2 * Q' ^ 2 + c i ^ 2) +
        (2 * (α i * β i) * (Q * Q') - 2 * (α i * c i) * Q - 2 * (β i * c i) * Q') := by
    intro i; ring
  simp_rw [hterm, hQ, hQ', Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  have hcross : 2 * (∑ i, α i * β i) * (Q * Q') = Q * Q' := by
    rw [hαβ, one_mul]
  linarith

/-- Exact zero-Goldbach lock: whenever `p + q ≤ 1` (`p, q ≥ 0`), the `IP-25+` fiber minorant
is non-positive. -/
theorem ip25_plus_zero_goldbach_lock {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    p * q - Real.sqrt (p * (1 - p) * q * (1 - q)) ≤ 0 := by
  have hdiff : p * (1 - p) * q * (1 - q) - (p * q) ^ 2 = p * q * (1 - p - q) := by ring
  have hnonneg : 0 ≤ p * q * (1 - p - q) := by
    have h1 : 0 ≤ p * q := mul_nonneg hp hq
    have h2 : 0 ≤ 1 - p - q := by linarith
    exact mul_nonneg h1 h2
  have hsq : (p * q) ^ 2 ≤ p * (1 - p) * q * (1 - q) := by linarith
  have hle : p * q ≤ Real.sqrt (p * (1 - p) * q * (1 - q)) := by
    calc
      p * q = Real.sqrt ((p * q) ^ 2) := (Real.sqrt_sq (mul_nonneg hp hq)).symm
      _ ≤ Real.sqrt (p * (1 - p) * q * (1 - q)) := Real.sqrt_le_sqrt hsq
  linarith

/-- Exact Fréchet–Hoeffding pigeonhole domination: for all `(p, q) ∈ [0, 1]^2`, the `IP-25+`
quadratic fiber minorant is bounded above by the linear pigeonhole bound `max 0 (p + q - 1)`. -/
theorem ip25_plus_pigeonhole_domination {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    p * q - Real.sqrt (p * (1 - p) * q * (1 - q)) ≤ max 0 (p + q - 1) := by
  by_cases hpq : p + q ≤ 1
  · exact (ip25_plus_zero_goldbach_lock hp0 hq0 hpq).trans (le_max_left _ _)
  · push Not at hpq
    have ha : 0 ≤ 1 - p := by linarith
    have hb : 0 ≤ 1 - q := by linarith
    have hdiff : p * (1 - p) * q * (1 - q) - ((1 - p) * (1 - q)) ^ 2 =
        (1 - p) * (1 - q) * (p + q - 1) := by ring
    have hpos : 0 ≤ (1 - p) * (1 - q) * (p + q - 1) := by
      have h1 : 0 ≤ (1 - p) * (1 - q) := mul_nonneg ha hb
      have h2 : 0 ≤ p + q - 1 := by linarith
      exact mul_nonneg h1 h2
    have hsq : ((1 - p) * (1 - q)) ^ 2 ≤ p * (1 - p) * q * (1 - q) := by linarith
    have hle : (1 - p) * (1 - q) ≤ Real.sqrt (p * (1 - p) * q * (1 - q)) := by
      calc
        (1 - p) * (1 - q) = Real.sqrt (((1 - p) * (1 - q)) ^ 2) :=
          (Real.sqrt_sq (mul_nonneg ha hb)).symm
        _ ≤ Real.sqrt (p * (1 - p) * q * (1 - q)) := Real.sqrt_le_sqrt hsq
    have hid : p * q - (1 - p) * (1 - q) = p + q - 1 := by ring
    have hbound : p * q - Real.sqrt (p * (1 - p) * q * (1 - q)) ≤ p + q - 1 := by linarith
    exact hbound.trans (le_max_right _ _)

/-- Strict pigeonhole domination on the open supercritical region: whenever `0 < p, q < 1`
and `p + q > 1`, the `IP-25+` minorant loses strictly positive margin to `p + q - 1`. -/
theorem ip25_plus_pigeonhole_domination_strict {p q : ℝ}
    (_hp0 : 0 < p) (hp1 : p < 1) (_hq0 : 0 < q) (hq1 : q < 1) (hpq : 1 < p + q) :
    p * q - Real.sqrt (p * (1 - p) * q * (1 - q)) < p + q - 1 := by
  have ha : 0 < 1 - p := by linarith
  have hb : 0 < 1 - q := by linarith
  have hdiff : p * (1 - p) * q * (1 - q) - ((1 - p) * (1 - q)) ^ 2 =
      (1 - p) * (1 - q) * (p + q - 1) := by ring
  have hpos : 0 < (1 - p) * (1 - q) * (p + q - 1) := by
    have h1 : 0 < (1 - p) * (1 - q) := mul_pos ha hb
    have h2 : 0 < p + q - 1 := by linarith
    exact mul_pos h1 h2
  have hsq : ((1 - p) * (1 - q)) ^ 2 < p * (1 - p) * q * (1 - q) := by linarith
  have hlt : (1 - p) * (1 - q) < Real.sqrt (p * (1 - p) * q * (1 - q)) := by
    have hab_nn : 0 ≤ (1 - p) * (1 - q) := le_of_lt (mul_pos ha hb)
    calc
      (1 - p) * (1 - q) = Real.sqrt (((1 - p) * (1 - q)) ^ 2) := (Real.sqrt_sq hab_nn).symm
      _ < Real.sqrt (p * (1 - p) * q * (1 - q)) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hid : p * q - (1 - p) * (1 - q) = p + q - 1 := by ring
  linarith

/-- Weighted fiber zero-Goldbach lock: on any finite fiber with nonnegative weight `w` and
total mass `W > 0`, if `Q(i) + Q'(i) ≤ 1` on `supp(w)`, then the fiber expectations satisfy
`p + q ≤ 1` and the `IP-25+` minorant is `≤ 0`. -/
theorem ip25_plus_weighted_fiber_zero_lock {ι : Type*} (s : Finset ι)
    (w Q Q' : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hQ0 : ∀ i ∈ s, 0 ≤ Q i)
    (hQ'0 : ∀ i ∈ s, 0 ≤ Q' i)
    (hzero : ∀ i ∈ s, w i * (Q i + Q' i) ≤ w i)
    (hW : 0 < ∑ i ∈ s, w i) :
    let W := ∑ i ∈ s, w i
    let p := (∑ i ∈ s, w i * Q i) / W
    let q := (∑ i ∈ s, w i * Q' i) / W
    p + q ≤ 1 ∧ p * q - Real.sqrt (p * (1 - p) * q * (1 - q)) ≤ 0 := by
  intro W p q
  have hp : 0 ≤ p := div_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hQ0 i hi))
    (le_of_lt hW)
  have hq : 0 ≤ q := div_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hQ'0 i hi))
    (le_of_lt hW)
  have hsum : ∑ i ∈ s, w i * Q i + ∑ i ∈ s, w i * Q' i ≤ W := by
    calc
      ∑ i ∈ s, w i * Q i + ∑ i ∈ s, w i * Q' i
          = ∑ i ∈ s, w i * (Q i + Q' i) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ s, w i := Finset.sum_le_sum hzero
  have hpq : p + q ≤ 1 := by
    show (∑ i ∈ s, w i * Q i) / W + (∑ i ∈ s, w i * Q' i) / W ≤ 1
    rw [← add_div, div_le_one hW]
    exact hsum
  exact ⟨hpq, ip25_plus_zero_goldbach_lock hp hq hpq⟩

/-! ## Section 2: Unified `(θ, α)` Boolean–GRH Rigidity Threshold & Circularity Metatheorem -/

/-- Theorem `C3` (companion studies Spark C): unified two-parameter rigidity lower bound
`M ≥ 4 * α^2 / (4 * α - θ)` from Selberg upper-sieve balance `α * U ≤ M * U - (M / 2) * Dz`. -/
theorem rigidity_threshold_unified {θ α M R U Dz : ℝ}
    (hθ : 0 < θ) (hα : 0 < α) (hR : 0 < R) (h4α : θ < 4 * α)
    (hU : U = (2 / (θ * α)) * R) (hDz : Dz = (1 / α ^ 2) * R)
    (hineq : α * U ≤ M * U - (M / 2) * Dz) :
    4 * α ^ 2 / (4 * α - θ) ≤ M := by
  have hden : 0 < 4 * α - θ := by linarith
  have hθα : 0 < θ * α := mul_pos hθ hα
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
  rw [hU, hDz] at hineq
  have hmul : 4 * α ^ 2 * R ≤ M * (4 * α - θ) * R := by
    have hscale : (α * ((2 / (θ * α)) * R)) * (2 * θ * α ^ 2) ≤
        (M * ((2 / (θ * α)) * R) - (M / 2) * ((1 / α ^ 2) * R)) * (2 * θ * α ^ 2) :=
      mul_le_mul_of_nonneg_right hineq (by positivity)
    have hL : (α * ((2 / (θ * α)) * R)) * (2 * θ * α ^ 2) = 4 * α ^ 2 * R := by
      field_simp [ne_of_gt hθ, ne_of_gt hα]
      ring
    have hR' : (M * ((2 / (θ * α)) * R) - (M / 2) * ((1 / α ^ 2) * R)) * (2 * θ * α ^ 2) =
        M * (4 * α - θ) * R := by
      field_simp [ne_of_gt hθ, ne_of_gt hα]
      ring
    linarith
  have hcancel : 4 * α ^ 2 ≤ M * (4 * α - θ) := by
    nlinarith
  exact (div_le_iff₀ hden).mpr hcancel

/-- Exact recovery of `IP-28` T2 at prime support `α = 1`: `4 / (4 - θ) = 1 + θ / (4 - θ)`. -/
theorem rigidity_threshold_alpha_one {θ : ℝ} (hθ4 : θ ≠ 4) :
    4 * (1 : ℝ) ^ 2 / (4 * 1 - θ) = 4 / (4 - θ) ∧
      4 / (4 - θ) = 1 + θ / (4 - θ) := by
  have hden : (4 : ℝ) - θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ4)
  constructor
  · ring
  · field_simp [hden]
    ring

/-- Exact rational values of `IP-28` T2 at `θ = 1/4` (`16/15`), GRH `θ = 1/2` (`8/7`),
and full EH `θ = 1` (`4/3`). -/
theorem rigidity_threshold_ip28_rational_values :
    (4 : ℚ) / (4 - 1 / 4) = 16 / 15 ∧
    (4 : ℚ) / (4 - 1 / 2) = 8 / 7 ∧
    (4 : ℚ) / (4 - 1) = 4 / 3 := by
  norm_num

/-- Boolean `M = 1` phase-transition equivalence: `4*α^2 / (4*α - θ) ≤ 1 ↔ θ ≤ 4*α*(1 - α)`. -/
theorem rigidity_boolean_threshold_iff {θ α : ℝ} (h4α : θ < 4 * α) :
    4 * α ^ 2 / (4 * α - θ) ≤ 1 ↔ θ ≤ 4 * α * (1 - α) := by
  have hden : 0 < 4 * α - θ := by linarith
  rw [div_le_one hden]
  constructor <;> intro h <;> nlinarith

/-- Whenever `4 * α * (1 - α) < θ`, strict Boolean weights (`M ≤ 1`) cannot satisfy the
zero-Goldbach upper-sieve balance inequality. -/
theorem rigidity_boolean_forbids_zero_goldbach {θ α M R U Dz : ℝ}
    (hθ : 0 < θ) (hα : 0 < α) (hR : 0 < R) (h4α : θ < 4 * α)
    (hcrit : 4 * α * (1 - α) < θ) (hM : M ≤ 1)
    (hU : U = (2 / (θ * α)) * R) (hDz : Dz = (1 / α ^ 2) * R) :
    ¬ (α * U ≤ M * U - (M / 2) * Dz) := by
  intro hineq
  have hlow : 4 * α ^ 2 / (4 * α - θ) ≤ M :=
    rigidity_threshold_unified hθ hα hR h4α hU hDz hineq
  have hle1 : 4 * α ^ 2 / (4 * α - θ) ≤ 1 := hlow.trans hM
  have hge : θ ≤ 4 * α * (1 - α) := (rigidity_boolean_threshold_iff h4α).mp hle1
  linarith

/-- At proved GL(1) Dirichlet GRH (`θ = 1/2`, Alpöge 2026), Boolean rigidity holds on `α > 1/2`
precisely above the exact quadratic threshold `α > (2 + √2) / 4`. -/
theorem rigidity_boolean_grh_half_iff {α : ℝ} (hα : (1 / 2 : ℝ) < α) :
    4 * α * (1 - α) < (1 / 2 : ℝ) ↔ (2 + Real.sqrt 2) / 4 < α := by
  have hpos : 0 < 4 * α - 2 := by linarith
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro h
    have hsq : (Real.sqrt 2) ^ 2 < (4 * α - 2) ^ 2 := by nlinarith
    have hlt : Real.sqrt 2 < 4 * α - 2 := by nlinarith
    linarith
  · intro h
    have hlt : Real.sqrt 2 < 4 * α - 2 := by linarith
    have hsq : (Real.sqrt 2) ^ 2 < (4 * α - 2) ^ 2 := by nlinarith
    nlinarith

/-- Circularity Metatheorem (`Theorem C4`, companion studies Spark C): throughout the Boolean rigidity
regime `0 < θ ≤ 1`, `1/2 < α ≤ 1`, `4 * α * (1 - α) < θ`, we have `θ * (1 + α) < 4 * α`;
consequently, for `α < 1`, the required lower bound `2 * (1 - α) * U` strictly exceeds the entire
non-Goldbach composite mass `((1 - α^2) / α^2) * R`. -/
theorem circularity_metatheorem_c4 {θ α : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hα_lo : (1 / 2 : ℝ) < α) (hα_hi : α < 1)
    (_hcrit : 4 * α * (1 - α) < θ) :
    θ * (1 + α) < 4 * α ∧
      (1 - α ^ 2) / α ^ 2 < 2 * (1 - α) * (2 / (θ * α)) := by
  have hα0 : 0 < α := by linarith
  have h1mα : 0 < 1 - α := by linarith
  have hmain : θ * (1 + α) < 4 * α := by nlinarith
  refine ⟨hmain, ?_⟩
  have hden1 : 0 < α ^ 2 := sq_pos_of_pos hα0
  have hden2 : 0 < θ * α := mul_pos hθ0 hα0
  have hrew : 2 * (1 - α) * (2 / (θ * α)) - (1 - α ^ 2) / α ^ 2 =
      (1 - α) * (4 * α - θ * (1 + α)) / (θ * α ^ 2) := by
    field_simp [ne_of_gt hθ0, ne_of_gt hα0]
    ring
  have hnum_pos : 0 < (1 - α) * (4 * α - θ * (1 + α)) :=
    mul_pos h1mα (by linarith)
  have hden_pos : 0 < θ * α ^ 2 := mul_pos hθ0 hden1
  have hpos : 0 < (1 - α) * (4 * α - θ * (1 + α)) / (θ * α ^ 2) :=
    div_pos hnum_pos hden_pos
  linarith

/-! ## Section 3: Multiplicative-Sidon `C_4`, Quadratic-Product Intersection & 7th Adversary `A_del` -/

/-- Strict non-degeneracy of every bipartite 4-cycle `(u₁, u₂; v₁, v₂)` in `ℕ`:
the diagonal products match while the unordered product pairs are strictly distinct. -/
theorem bipartite_c4_nondegenerate {u₁ u₂ v₁ v₂ : ℕ}
    (hu0 : 0 < u₁) (hu : u₁ < u₂) (hv0 : 0 < v₁) (hv : v₁ < v₂) :
    (u₁ * v₁) * (u₂ * v₂) = (u₁ * v₂) * (u₂ * v₁) ∧
    u₁ * v₁ < u₁ * v₂ ∧ u₁ * v₁ < u₂ * v₁ ∧
    u₁ * v₂ < u₂ * v₂ ∧ u₂ * v₁ < u₂ * v₂ ∧
    ({u₁ * v₁, u₂ * v₂} : Finset ℕ) ≠ {u₁ * v₂, u₂ * v₁} := by
  have h1 : u₁ * v₁ < u₁ * v₂ := Nat.mul_lt_mul_of_pos_left hv hu0
  have h2 : u₁ * v₁ < u₂ * v₁ := Nat.mul_lt_mul_of_pos_right hu hv0
  have h3 : u₁ * v₂ < u₂ * v₂ := Nat.mul_lt_mul_of_pos_right hu (lt_trans hv0 hv)
  have h4 : u₂ * v₁ < u₂ * v₂ := Nat.mul_lt_mul_of_pos_left hv (lt_trans hu0 hu)
  refine ⟨by ring, h1, h2, h3, h4, ?_⟩
  intro heq
  have hmem : u₁ * v₁ ∈ ({u₁ * v₂, u₂ * v₁} : Finset ℕ) := by
    rw [← heq]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hmem | hmem <;> omega

/-- Theorem `W2.2` (companion studies): exact quadratic-product intersection equivalence for primes.
For primes `p, q` and `t < M` with `M - t > 1`, `p * q = M^2 - t^2` holds if and only if
`(p, q)` is `(M - t, M + t)` up to order. -/
theorem quad_prod_intersection_prime_iff {p q M t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ht : t < M) (hgt : 1 < M - t) :
    p * q = M ^ 2 - t ^ 2 ↔
      (p = M - t ∧ q = M + t) ∨ (p = M + t ∧ q = M - t) := by
  have hdiff : M ^ 2 - t ^ 2 = (M - t) * (M + t) := by
    have hsq : M ^ 2 = M * M := sq M
    have hsqt : t ^ 2 = t * t := sq t
    rw [hsq, hsqt, Nat.mul_self_sub_mul_self_eq, mul_comm]
  constructor
  · intro heq
    rw [hdiff] at heq
    have hdvd : p ∣ (M - t) * (M + t) := ⟨q, heq.symm⟩
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · obtain ⟨k, hk⟩ := h1
      have hqk : q = k * (M + t) := by
        have hmul : p * q = p * (k * (M + t)) := by
          calc
            p * q = (M - t) * (M + t) := heq
            _ = (p * k) * (M + t) := by rw [hk]
            _ = p * (k * (M + t)) := by ring
        exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
      rcases hq.eq_one_or_self_of_dvd (M + t) ⟨k, by rw [hqk, mul_comm]⟩ with h1' | hself
      · omega
      · have hk1 : k = 1 := by
          have : 1 * (M + t) = k * (M + t) := by rw [one_mul]; exact hself.trans hqk
          exact (Nat.eq_of_mul_eq_mul_right (by omega) this).symm
        left
        exact ⟨by rw [hk, hk1, mul_one], hself.symm⟩
    · obtain ⟨k, hk⟩ := h2
      have hqk : q = k * (M - t) := by
        have hmul : p * q = p * (k * (M - t)) := by
          calc
            p * q = (M - t) * (M + t) := heq
            _ = (M - t) * (p * k) := by rw [hk]
            _ = p * (k * (M - t)) := by ring
        exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
      rcases hq.eq_one_or_self_of_dvd (M - t) ⟨k, by rw [hqk, mul_comm]⟩ with h1' | hself
      · omega
      · have hk1 : k = 1 := by
          have : 1 * (M - t) = k * (M - t) := by rw [one_mul]; exact hself.trans hqk
          exact (Nat.eq_of_mul_eq_mul_right (by omega) this).symm
        right
        exact ⟨by rw [hk, hk1, mul_one], hself.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [hdiff]
    · rw [hdiff, mul_comm]

/-- Corollary of Theorem `W2.2`: every prime solution to `p * q = M^2 - t^2` (`M - t > 1`)
is a Goldbach pair `p + q = 2 * M` with `{p, q} = {M - t, M + t}`. -/
theorem quad_prod_intersection_implies_goldbach {p q M t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ht : t < M) (hgt : 1 < M - t)
    (heq : p * q = M ^ 2 - t ^ 2) :
    p + q = 2 * M ∧ ({p, q} : Finset ℕ) = {M - t, M + t} := by
  rcases (quad_prod_intersection_prime_iff hp hq ht hgt).mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by omega, rfl⟩
  · exact ⟨by omega, Finset.pair_comm _ _⟩

/-- Ordered Goldbach representation count `r_S(N) = #{p ∈ S : p < N ∧ N - p ∈ S}`. -/
def goldbachCount (S : Finset ℕ) (N : ℕ) : ℕ :=
  (S.filter (fun p => p < N ∧ N - p ∈ S)).card

/-- Sharp one-sided Goldbach count bound under set replacement:
`r_A(N) ≤ r_P(N) + 2 * |A \ P|`. -/
theorem goldbachCount_le_add_two_sdiff (A P : Finset ℕ) (N : ℕ) :
    goldbachCount A N ≤ goldbachCount P N + 2 * (A \ P).card := by
  unfold goldbachCount
  have hsub : A.filter (fun p => p < N ∧ N - p ∈ A) ⊆
      (P.filter (fun p => p < N ∧ N - p ∈ P)) ∪
        ((A \ P) ∪ (A \ P).image (fun x => N - x)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image] at hp ⊢
    rcases hp with ⟨hpA, hpN, hNpA⟩
    by_cases hpP : p ∈ P
    · by_cases hNpP : N - p ∈ P
      · exact Or.inl ⟨hpP, hpN, hNpP⟩
      · exact Or.inr (Or.inr ⟨N - p, ⟨hNpA, hNpP⟩, by omega⟩)
    · exact Or.inr (Or.inl ⟨hpA, hpP⟩)
  calc
    (A.filter (fun p => p < N ∧ N - p ∈ A)).card
        ≤ ((P.filter (fun p => p < N ∧ N - p ∈ P)) ∪
            ((A \ P) ∪ (A \ P).image (fun x => N - x))).card := Finset.card_le_card hsub
    _ ≤ (P.filter (fun p => p < N ∧ N - p ∈ P)).card +
          ((A \ P) ∪ (A \ P).image (fun x => N - x)).card := Finset.card_union_le _ _
    _ ≤ (P.filter (fun p => p < N ∧ N - p ∈ P)).card +
          ((A \ P).card + ((A \ P).image (fun x => N - x)).card) := by
          gcongr
          exact Finset.card_union_le _ _
    _ ≤ (P.filter (fun p => p < N ∧ N - p ∈ P)).card + ((A \ P).card + (A \ P).card) := by
          have himg : ((A \ P).image (fun x => N - x)).card ≤ (A \ P).card := Finset.card_image_le
          omega
    _ = (P.filter (fun p => p < N ∧ N - p ∈ P)).card + 2 * (A \ P).card := by ring

/-- Exact symmetric-difference Goldbach stability bound:
`|r_A(N) - r_P(N)| ≤ 2 * |(A \ P) ∪ (P \ A)|`. -/
theorem goldbachCount_abs_sub_le_two_symmDiff (A P : Finset ℕ) (N : ℕ) :
    |(goldbachCount A N : ℤ) - (goldbachCount P N : ℤ)| ≤
      2 * (((A \ P) ∪ (P \ A)).card : ℤ) := by
  have h1 : goldbachCount A N ≤ goldbachCount P N + 2 * (A \ P).card :=
    goldbachCount_le_add_two_sdiff A P N
  have h2 : goldbachCount P N ≤ goldbachCount A N + 2 * (P \ A).card :=
    goldbachCount_le_add_two_sdiff P A N
  have hc1 : (A \ P).card ≤ ((A \ P) ∪ (P \ A)).card :=
    Finset.card_le_card Finset.subset_union_left
  have hc2 : (P \ A).card ≤ ((A \ P) ∪ (P \ A)).card :=
    Finset.card_le_card Finset.subset_union_right
  have hz1 : (goldbachCount A N : ℤ) - (goldbachCount P N : ℤ) ≤
      2 * (((A \ P) ∪ (P \ A)).card : ℤ) := by omega
  have hz2 : (goldbachCount P N : ℤ) - (goldbachCount A N : ℤ) ≤
      2 * (((A \ P) ∪ (P \ A)).card : ℤ) := by omega
  rw [abs_le]
  constructor <;> linarith

/-- Off-diagonal multiplicative energy `E_×^{off}(A)` of a finite set `A ⊆ ℕ`. -/
def offDiagMultEnergy (A : Finset ℕ) : ℕ :=
  (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun x =>
    x.1.1 * x.1.2 = x.2.1 * x.2.2 ∧ ({x.1.1, x.1.2} : Finset ℕ) ≠ {x.2.1, x.2.2})).card

/-- Monotonicity of off-diagonal multiplicative energy under subset inclusion. -/
theorem offDiagMultEnergy_mono {A P : Finset ℕ} (hsub : A ⊆ P) :
    offDiagMultEnergy A ≤ offDiagMultEnergy P := by
  unfold offDiagMultEnergy
  refine Finset.card_le_card ?_
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
  exact ⟨⟨⟨hsub hx.1.1.1, hsub hx.1.1.2⟩, ⟨hsub hx.1.2.1, hsub hx.1.2.2⟩⟩, hx.2⟩

/-- Every finite set of primes is strictly multiplicative-Sidon: `E_×^{off}(P) = 0`. -/
theorem offDiagMultEnergy_primes_eq_zero {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    offDiagMultEnergy P = 0 := by
  unfold offDiagMultEnergy
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩ hmem ⟨heq, hne⟩
  simp only [Finset.mem_product] at hmem
  have hp₁ : p₁.Prime := hP p₁ hmem.1.1
  have hp₂ : p₂.Prime := hP p₂ hmem.1.2
  have hq₁ : q₁.Prime := hP q₁ hmem.2.1
  have hq₂ : q₂.Prime := hP q₂ hmem.2.2
  have hdvd : p₁ ∣ q₁ * q₂ := ⟨p₂, heq.symm⟩
  rcases hp₁.dvd_mul.mp hdvd with h1 | h2
  · have hpq : p₁ = q₁ := (Nat.prime_dvd_prime_iff_eq hp₁ hq₁).mp h1
    subst hpq
    have hp2q2 : p₂ = q₂ := Nat.eq_of_mul_eq_mul_left hp₁.pos heq
    subst hp2q2
    exact hne rfl
  · have hpq : p₁ = q₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hq₂).mp h2
    subst hpq
    have hp2q1 : p₂ = q₁ := by
      have : p₁ * p₂ = p₁ * q₁ := by rw [heq, mul_comm]
      exact Nat.eq_of_mul_eq_mul_left hp₁.pos this
    subst hp2q1
    exact hne (Finset.pair_comm _ _)

/-- The 7th Kill Adversary `A_del(P, N)` (companion studies Wild Spark 2): deletes strictly the upper
half (`2 * p ≥ N`) of every Goldbach pair in `P`, preserving all unpaired elements of `P`. -/
def adelSet (P : Finset ℕ) (N : ℕ) : Finset ℕ :=
  P.filter (fun p => ¬ (p < N ∧ N - p ∈ P ∧ N ≤ 2 * p))

/-- Theorem `W2.3` (companion studies): `A_del(P, N) ⊆ P` has zero Goldbach pairs, inherits
`E_×^{off} = 0`, and (off the midpoint `2 * p ≠ N`) has exact deficit `|P \ A_del| = r_P(N) / 2`. -/
theorem adelSet_properties {P : Finset ℕ} {N : ℕ}
    (hpos : ∀ p ∈ P, 0 < p) (hmid : ∀ p ∈ P, 2 * p ≠ N) (hsidon : offDiagMultEnergy P = 0) :
    adelSet P N ⊆ P ∧
    goldbachCount (adelSet P N) N = 0 ∧
    offDiagMultEnergy (adelSet P N) = 0 ∧
    2 * (P \ adelSet P N).card = goldbachCount P N ∧
    (P \ adelSet P N).card = goldbachCount P N / 2 := by
  have hsub : adelSet P N ⊆ P := Finset.filter_subset _ _
  have hzero : goldbachCount (adelSet P N) N = 0 := by
    unfold goldbachCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp ⟨hpN, hNp⟩
    simp only [adelSet, Finset.mem_filter] at hp hNp
    by_cases hge : N ≤ 2 * p
    · exact hp.2 ⟨hpN, hNp.1, hge⟩
    · have hppos : 0 < p := hpos p hp.1
      have hqN : N - p < N := by omega
      have hNq : N - (N - p) = p := by omega
      have hNq_mem : N - (N - p) ∈ P := by rw [hNq]; exact hp.1
      have hqge : N ≤ 2 * (N - p) := by omega
      exact hNp.2 ⟨hqN, hNq_mem, hqge⟩
  have hE : offDiagMultEnergy (adelSet P N) = 0 :=
    Nat.eq_zero_of_le_zero ((offDiagMultEnergy_mono hsub).trans (le_of_eq hsidon))
  have hpair : 2 * (P \ adelSet P N).card = goldbachCount P N := by
    let G := P.filter (fun p => p < N ∧ N - p ∈ P)
    let Glo := G.filter (fun p => 2 * p < N)
    let Ghi := G.filter (fun p => N ≤ 2 * p)
    have hdiff_eq : P \ adelSet P N = Ghi := by
      ext p
      simp only [Finset.mem_sdiff, adelSet, Finset.mem_filter, G, Ghi]
      tauto
    have hpart : Glo ∪ Ghi = G := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Glo, Ghi]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        by_cases hlt : 2 * p < N
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨hp, by omega⟩
    have hdisj : Disjoint Glo Ghi := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter, Glo, Ghi] at h1 h2
      omega
    have hbij : Glo.card = Ghi.card := by
      refine Finset.card_bij (fun p _ => N - p) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, G, Glo, Ghi] at hp ⊢
        have hppos : 0 < p := hpos p hp.1.1
        refine ⟨⟨hp.1.2.2, by omega, ?_⟩, by omega⟩
        have hinv : N - (N - p) = p := by omega
        rw [hinv]
        exact hp.1.1
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, G, Glo] at hp₁ hp₂
        omega
      · intro q hq
        simp only [Finset.mem_filter, G, Glo, Ghi] at hq ⊢
        have hqpos : 0 < q := hpos q hq.1.1
        have hqne : 2 * q ≠ N := hmid q hq.1.1
        refine ⟨N - q, ⟨⟨hq.1.2.2, by omega, ?_⟩, by omega⟩, by omega⟩
        have hinv : N - (N - q) = q := by omega
        rw [hinv]
        exact hq.1.1
    have hcard : G.card = Glo.card + Ghi.card := by
      rw [← hpart, Finset.card_union_of_disjoint hdisj]
    rw [hdiff_eq]
    change 2 * Ghi.card = G.card
    omega
  refine ⟨hsub, hzero, hE, hpair, ?_⟩
  omega

/-! ## Section 4: Dual-Torus Totient, `SV-59` Variational Identity, Asymmetric `P^-` & `SV-62` -/

/-- Exact dual-torus split exponent identity `E_-(t) = (M - 1)^2 - t^2 = (M - t - 1)(M + t - 1)`. -/
theorem dual_torus_exponent_minus (M t : ℤ) :
    (M - 1) ^ 2 - t ^ 2 = (M - t - 1) * (M + t - 1) := by
  ring

/-- Exact dual-torus non-split exponent identity `E_+(t) = (M + 1)^2 - t^2 = (M - t + 1)(M + t + 1)`. -/
theorem dual_torus_exponent_plus (M t : ℤ) :
    (M + 1) ^ 2 - t ^ 2 = (M - t + 1) * (M + t + 1) := by
  ring

/-- Theorem `W1.1` (companion studies Wild Spark 1): for coprime integers `m, n > 1`, the joint Euler
totient equals `(m - 1)(n - 1)` if and only if both `m` and `n` are prime. -/
theorem coprime_totient_eq_mul_pred_iff {m n : ℕ}
    (hm : 1 < m) (hn : 1 < n) (hcop : Nat.Coprime m n) :
    Nat.totient (m * n) = (m - 1) * (n - 1) ↔ m.Prime ∧ n.Prime := by
  rw [Nat.totient_mul hcop]
  constructor
  · intro heq
    have hm_le : m.totient ≤ m - 1 := by
      have := Nat.totient_lt m hm
      omega
    have hn_le : n.totient ≤ n - 1 := by
      have := Nat.totient_lt n hn
      omega
    have hm_pos : 0 < m.totient := Nat.totient_pos.mpr (by omega)
    have hn_pos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
    have hm_eq : m.totient = m - 1 := by nlinarith
    have hn_eq : n.totient = n - 1 := by nlinarith
    exact ⟨(Nat.totient_eq_iff_prime (by omega)).mp hm_eq,
      (Nat.totient_eq_iff_prime (by omega)).mp hn_eq⟩
  · rintro ⟨hmp, hnp⟩
    rw [Nat.totient_prime hmp, Nat.totient_prime hnp]

/-- Nonnegativity of the joint-product totient deficit `(m - 1)(n - 1) - φ(mn)` on coprime `m, n > 1`. -/
theorem coprime_totient_le_mul_pred {m n : ℕ}
    (hm : 1 < m) (hn : 1 < n) (hcop : Nat.Coprime m n) :
    Nat.totient (m * n) ≤ (m - 1) * (n - 1) := by
  rw [Nat.totient_mul hcop]
  have hm_le : m.totient ≤ m - 1 := by
    have := Nat.totient_lt m hm
    omega
  have hn_le : n.totient ≤ n - 1 := by
    have := Nat.totient_lt n hn
    omega
  exact Nat.mul_le_mul hm_le hn_le

/-- `SV-59` normalized pair functionals (companion studies Theorem 3B) for general prime mass `P`,
odd-composite mass `a`, and even-composite mass `b`. -/
def sv59HL (P a b : ℝ) : ℝ := (P + a + b) ^ 2
def sv59WMinus (P a b : ℝ) : ℝ := 4 * (P + a) * b
def sv59WPlus (P a b : ℝ) : ℝ := 2 * ((P + a) ^ 2 + b ^ 2)
def sv59WEvil (P a b : ℝ) : ℝ := 4 * P * b + (a + b) ^ 2

/-- Theorem `3B` (companion studies): exact non-multiplicative/signed variational identity
`[W, W]_{w_evil} - [W, W]_{w_-} = (a - b)^2 ≥ 0` across all real weights `W`. -/
theorem sv59_w_evil_sub_w_minus_eq_sq (P a b : ℝ) :
    sv59WEvil P a b - sv59WMinus P a b = (a - b) ^ 2 := by
  unfold sv59WEvil sv59WMinus
  ring

/-- Universal domination `[W, W]_{w_-} ≤ [W, W]_{w_evil}` with equality iff `a = b`. -/
theorem sv59_w_minus_le_w_evil (P a b : ℝ) :
    sv59WMinus P a b ≤ sv59WEvil P a b := by
  have h := sv59_w_evil_sub_w_minus_eq_sq P a b
  nlinarith [sq_nonneg (a - b)]

/-- Exact `SV-59` parity balance identities for `w_-`, `w_+`, and HL main term. -/
theorem sv59_parity_sum_and_gap (P a b : ℝ) :
    sv59WMinus P a b + sv59WPlus P a b = 2 * sv59HL P a b ∧
    sv59HL P a b - sv59WMinus P a b = (P + a - b) ^ 2 := by
  unfold sv59WMinus sv59WPlus sv59HL
  constructor <;> ring

/-- Universal `SV-59` ratio ceiling `R(W) = κ_lo / κ_up ≤ 1` for every non-multiplicative
or arbitrarily signed weight `W` whenever `w_-` is admissible (`κ_lo ≤ [W, W]_{w_-} ≤ κ_up`). -/
theorem sv59_universal_ratio_le_one {P a b κ_lo κ_up : ℝ}
    (hup_pos : 0 < κ_up)
    (hlo : κ_lo ≤ sv59WMinus P a b)
    (hup : sv59WMinus P a b ≤ κ_up) :
    κ_lo / κ_up ≤ 1 := by
  rw [div_le_one hup_pos]
  exact hlo.trans hup

/-- Theorem `2A` (companion studies): strict positivity of the asymmetric `P^-` switching numerator
`2(1 - y)(1 - 2x) - (1 - x - y)^2 > 0` across 100% of the open triangle `0 < x ≤ y < 1/2`. -/
theorem asym_pminus_dominance_numerator {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1 / 2) :
    0 < 2 * (1 - y) * (1 - 2 * x) - (1 - x - y) ^ 2 := by
  set a := 1 - 2 * x
  set b := 1 - 2 * y
  have ha0 : 0 < a := by linarith
  have ha1 : a < 1 := by linarith
  have hb0 : 0 < b := by linarith
  have hba : b ≤ a := by linarith
  have hid : 2 * (1 - y) * (1 - 2 * x) - (1 - x - y) ^ 2 = a - (a - b) ^ 2 / 4 := by
    simp only [a, b]; ring
  rw [hid]
  have hab_lt : a - b < a := by linarith
  have hab_nn : 0 ≤ a - b := by linarith
  nlinarith

/-- Theorem `2A` (companion studies): BV asymmetric `P^-` switching `4(1 - x)/(1 - 2x)` strictly
dominates 2D Selberg `8(1 - x)(1 - y)/(1 - x - y)^2` across 100% of `0 < x ≤ y < 1/2`. -/
theorem asym_pminus_strictly_beats_2d_selberg {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1 / 2) :
    4 * (1 - x) / (1 - 2 * x) < 8 * (1 - x) * (1 - y) / (1 - x - y) ^ 2 := by
  have h1mx : 0 < 1 - x := by linarith
  have h1m2x : 0 < 1 - 2 * x := by linarith
  have h1mxy : 0 < 1 - x - y := by linarith
  have hnum : 0 < 2 * (1 - y) * (1 - 2 * x) - (1 - x - y) ^ 2 :=
    asym_pminus_dominance_numerator hx hxy hy
  have hdiff : 8 * (1 - x) * (1 - y) / (1 - x - y) ^ 2 - 4 * (1 - x) / (1 - 2 * x) =
      4 * (1 - x) * (2 * (1 - y) * (1 - 2 * x) - (1 - x - y) ^ 2) /
        ((1 - x - y) ^ 2 * (1 - 2 * x)) := by
    have hden1 : (1 - x - y) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt h1mxy)
    have hden2 : 1 - 2 * x ≠ 0 := ne_of_gt h1m2x
    rw [div_sub_div _ _ hden1 hden2]
    congr 1
    ring
  have hpos : 0 < 4 * (1 - x) * (2 * (1 - y) * (1 - 2 * x) - (1 - x - y) ^ 2) /
      ((1 - x - y) ^ 2 * (1 - 2 * x)) := by
    positivity
  linarith

/-- Theorem `2B` (companion studies): Lichtman-upgraded asymmetric `P^-` switching collapses identically
to the constant `4` plateau on `0 < x ≤ 25/128` (and beats BV switching strictly everywhere on
`0 < x < 1/2`). -/
theorem asym_pminus_lichtman_plateau {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    2 * (1 - x) / ((1 + x) / 2 - x) = 4 ∧
    (4 : ℝ) < 4 * (1 - x) / (1 - 2 * x) := by
  have h1mx : (1 : ℝ) - x ≠ 0 := by linarith
  have h1m2x : 0 < 1 - 2 * x := by linarith
  constructor
  · have hden : (1 + x) / 2 - x = (1 - x) / 2 := by ring
    rw [hden]
    field_simp [h1mx]
    ring
  · rw [lt_div_iff₀ h1m2x]
    linarith

/-- `SV-62` limit line `F_a(z) = e^z + a e^{-z}` (companion studies Theorem B1). -/
noncomputable def sv62Limit (a z : ℝ) : ℝ :=
  Real.exp z + a * Real.exp (-z)

/-- Exact realizations of `2 sinh z` (`a = -1`), `2 cosh z` (`a = +1`), and constant Hankel
determinant `F_a(z)^2 - (F_a'(z))^2 = 4 a` along the entire `SV-62` limit line. -/
theorem sv62_limit_realizations (a z : ℝ) :
    sv62Limit (-1) z = 2 * Real.sinh z ∧
    sv62Limit 1 z = 2 * Real.cosh z ∧
    sv62Limit a z ^ 2 - (Real.exp z - a * Real.exp (-z)) ^ 2 = 4 * a := by
  refine ⟨?_, ?_, ?_⟩
  · unfold sv62Limit
    rw [Real.sinh_eq]
    ring
  · unfold sv62Limit
    rw [Real.cosh_eq]
    ring
  · unfold sv62Limit
    have hexp : Real.exp z * Real.exp (-z) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      (Real.exp z + a * Real.exp (-z)) ^ 2 - (Real.exp z - a * Real.exp (-z)) ^ 2
          = 4 * a * (Real.exp z * Real.exp (-z)) := by ring
      _ = 4 * a := by rw [hexp, mul_one]

/-- Finite-sum `SV-62` generating function `F_N(z) = (1/A) ∑_{p ∈ I} (z/t)^{ω(p)}`. -/
noncomputable def sv62Gen (I : Finset ℕ) (ω : ℕ → ℕ) (A t z : ℝ) : ℝ :=
  (1 / A) * ∑ p ∈ I, (z / t) ^ (ω p)

/-- Convex parity-weighted finite-sum `SV-62` generating function
`F_N^{(w_a)}(z) = (1/A) ∑_{p ∈ I} (1 + a (-1)^{ω(p)}) (z/t)^{ω(p)}`. -/
noncomputable def sv62WeightedGen (I : Finset ℕ) (ω : ℕ → ℕ) (a A t z : ℝ) : ℝ :=
  (1 / A) * ∑ p ∈ I, (1 + a * ((-1 : ℝ) ^ (ω p))) * (z / t) ^ (ω p)

/-- Theorem `B1` (companion studies): exact finite-sum algebraic realization
`F_N^{(w_a)}(z) = F_N(z) + a F_N(-z)` for every `a, A, t, z ∈ ℝ` and every finite set `I`. -/
theorem sv62_finite_sum_parity_realization (I : Finset ℕ) (ω : ℕ → ℕ) (a A t z : ℝ) :
    sv62WeightedGen I ω a A t z = sv62Gen I ω A t z + a * sv62Gen I ω A t (-z) := by
  unfold sv62WeightedGen sv62Gen
  have hterm : ∀ p : ℕ,
      (1 + a * (-1 : ℝ) ^ (ω p)) * (z / t) ^ (ω p) =
        (z / t) ^ (ω p) + a * ((-z) / t) ^ (ω p) := by
    intro p
    have hneg : ((-z) / t) ^ (ω p) = (-1 : ℝ) ^ (ω p) * (z / t) ^ (ω p) := by
      rw [← mul_pow]
      congr 1
      ring
    rw [hneg]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Specializations of `sv62_finite_sum_parity_realization` to `w_- / w_evil` (`a = -1`)
and `w_+` (`a = +1`). -/
theorem sv62_finite_sum_wminus_and_wplus (I : Finset ℕ) (ω : ℕ → ℕ) (A t z : ℝ) :
    sv62WeightedGen I ω (-1) A t z = sv62Gen I ω A t z - sv62Gen I ω A t (-z) ∧
    sv62WeightedGen I ω 1 A t z = sv62Gen I ω A t z + sv62Gen I ω A t (-z) := by
  constructor
  · rw [sv62_finite_sum_parity_realization]
    ring
  · rw [sv62_finite_sum_parity_realization]
    ring

end NapIntegerParity
