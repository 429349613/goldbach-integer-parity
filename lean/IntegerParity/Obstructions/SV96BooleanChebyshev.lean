import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SV-96. Boolean-lattice Chebyshev obstruction, binomial inversion, and `SV-89` V9 `SV-91` margins

Exact algebraic, combinatorial, and rational-inequality certificates for Wave 2 Track G (`SV-96`):
- Non-negative short-divisor gap ceiling `g ≤ 1 / m` and exact uniform attainment
  (Theorem G1.1 backbone);
- Exact rational power-series certificate for Lemma 1.1(2) (`c₂ = -4/3`, `c₃ = -26/45`,
  `4 / (2k(2k - 1)) < 1` for `k ≥ 2`, polynomial bound `1 + u² - (4/3)u⁴ - (26/45)u⁶ ≤
  (1 - u⁴/2)(1 + u²)`, and Möbius monotonicity `(A - 1)/(A + 1) ≤ u²`);
- Exact `g = 1` binomial-inversion `ℓ¹` lower bound `∑_{t=1}^m choose(m, t) = 2^m - 1`
  and alternating inversion identity `∑_{t=1}^j (-1)^(t-1) choose(j, t) = 1`;
- Exact Theorem G3.3(2) prime-by-prime local cancellation identity for `w_-` row norms;
- Exact Theorem G3.2 `SV-91` `Q = N^(12/25)` margins for `SV-89` V9 on both `B > A`
  (all four margins `≥ 1/50 > 0`) and `A ≥ B` (Type I `S_Q` ceiling `2/5` at `b₀ = 6/25`
  and `13/50` at `b₀ = 1/2`).

No unproved analytic estimate is assumed as an axiom.
-/

open Finset

namespace SV96.BooleanChebyshev

/-! ## 1. Non-negative short-divisor gap ceiling (Theorem G1.1 backbone) -/

/-- Theorem G1.1 universal gap ceiling backbone: if `m ≥ 1` weights `w : Fin m → ℚ`
satisfy `g ≤ w i` for all `i` and `∑ i, w i ≤ 1`, then `g ≤ 1 / m`. -/
theorem nonneg_short_divisor_gap_ceiling {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℚ) (g : ℚ)
    (hg : ∀ i : Fin m, g ≤ w i) (hsum : ∑ i : Fin m, w i ≤ 1) :
    g ≤ 1 / (m : ℚ) := by
  have hm_pos : (0 : ℚ) < m := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hmg : (m : ℚ) * g ≤ 1 := by
    calc
      (m : ℚ) * g = ∑ _i : Fin m, g := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin m, w i := Finset.sum_le_sum fun i _ => hg i
      _ ≤ 1 := hsum
  exact (le_div_iff₀ hm_pos).mpr (by linarith)

/-- Exact attainment of the Theorem G1.1 ceiling by the uniform weight `w_unif(i) = 1 / m`. -/
theorem uniform_prime_gap_attainment {m : ℕ} (hm : 1 ≤ m) :
    let w : Fin m → ℚ := fun _ => 1 / (m : ℚ)
    (∀ i : Fin m, 1 / (m : ℚ) ≤ w i) ∧ (∑ i : Fin m, w i = 1) := by
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun _ => le_refl _, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm_ne]

/-! ## 2. Exact rational power-series certificate for Lemma 1.1(2) -/

/-- Exact first two negative power-series coefficients of `cosh(2u)(1 - u²)`:
`c₂ = (4/2!)(4/(4·3) - 1) = -4/3 < -1/2` and `c₃ = (16/4!)(4/(6·5) - 1) = -26/45 < -1/2`. -/
theorem lemma11_power_series_coeffs :
    (4 / (Nat.factorial 2 : ℚ)) * (4 / (4 * 3) - 1) = -4 / 3 ∧
    (-4 / 3 : ℚ) < -1 / 2 ∧
    (16 / (Nat.factorial 4 : ℚ)) * (4 / (6 * 5) - 1) = -26 / 45 ∧
    (-26 / 45 : ℚ) < -1 / 2 := by
  norm_num [Nat.factorial]

/-- General term negativity for `cosh(2u)(1 - u²)`: for all `k ≥ 2`, `4 / (2k(2k - 1)) < 1`. -/
theorem lemma11_general_term_lt_one {k : ℕ} (hk : 2 ≤ k) :
    (4 : ℚ) / ((2 * (k : ℚ)) * (2 * (k : ℚ) - 1)) < 1 := by
  have hk' : (2 : ℚ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hden : (0 : ℚ) < (2 * (k : ℚ)) * (2 * (k : ℚ) - 1) := by nlinarith
  rw [div_lt_iff₀ hden]
  nlinarith

/-- Exact polynomial inequality closing Lemma 1.1(2):
`1 + u² - (4/3)u⁴ - (26/45)u⁶ ≤ (1 - u⁴/2)(1 + u²)` for all `u ∈ ℚ`. -/
theorem lemma11_poly_certificate (u : ℚ) :
    1 + u ^ 2 - (4 / 3) * u ^ 4 - (26 / 45) * u ^ 6 ≤ (1 - (1 / 2) * u ^ 4) * (1 + u ^ 2) := by
  have h4 : (0 : ℚ) ≤ u ^ 4 := by
    have : u ^ 4 = (u ^ 2) ^ 2 := by ring
    rw [this]
    exact sq_nonneg _
  have h6 : (0 : ℚ) ≤ u ^ 6 := by
    have : u ^ 6 = (u ^ 3) ^ 2 := by ring
    rw [this]
    exact sq_nonneg _
  linarith

/-- Monotonicity step of Lemma 1.1(2): if `u² < 1`, `0 ≤ A`, and `A ≤ (1 + u²)/(1 - u²)`,
then `(A - 1)/(A + 1) ≤ u²`. -/
theorem lemma11_mobius_monotone {u A : ℚ} (hu1 : u ^ 2 < 1) (hA0 : 0 ≤ A)
    (hA : A ≤ (1 + u ^ 2) / (1 - u ^ 2)) :
    (A - 1) / (A + 1) ≤ u ^ 2 := by
  have h1mu : 0 < 1 - u ^ 2 := by linarith
  have hAp : 0 < A + 1 := by linarith
  have hA' : A * (1 - u ^ 2) ≤ 1 + u ^ 2 := (le_div_iff₀ h1mu).mp hA
  rw [div_le_iff₀ hAp]
  nlinarith

/-! ## 3. Exact `g = 1` binomial-inversion `ℓ¹` lower bound -/

/-- Exact `g = 1` binomial-inversion `ℓ¹` lower bound (Theorem G1.2(b)):
`∑_{t = 1}^m choose(m, t) = 2^m - 1` for all `m : ℕ`. -/
theorem binomial_inversion_l1_lower (m : ℕ) :
    ∑ t ∈ Finset.Icc 1 m, Nat.choose m t = 2 ^ m - 1 := by
  have hsum : ∑ t ∈ Finset.range (m + 1), Nat.choose m t = 2 ^ m := Nat.sum_range_choose m
  have hsplit : ∑ t ∈ Finset.range (m + 1), Nat.choose m t =
      Nat.choose m 0 + ∑ t ∈ Finset.Icc 1 m, Nat.choose m t := by
    rw [Finset.sum_range_succ']
    have hbij : ∑ k ∈ Finset.range m, Nat.choose m (k + 1) =
        ∑ t ∈ Finset.Icc 1 m, Nat.choose m t := by
      refine Finset.sum_nbij' (fun k => k + 1) (fun t => t - 1) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro k hk
        rw [Finset.mem_range] at hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro t ht
        rw [Finset.mem_Icc] at ht
        exact Finset.mem_range.mpr (by omega)
      · intro k _
        omega
      · intro t ht
        rw [Finset.mem_Icc] at ht
        omega
    rw [hbij, add_comm]
  rw [Nat.choose_zero_right] at hsplit
  omega

/-- Exact binomial inversion witness for `g = 1`: `P(j) = ∑_{t = 1}^j (-1)^(t - 1) choose(j, t) = 1`
for every `j ≥ 1`. -/
theorem alternating_binomial_sum_eq_one {j : ℕ} (hj : 1 ≤ j) :
    ∑ t ∈ Finset.Icc 1 j, (-1 : ℤ) ^ (t - 1) * (Nat.choose j t : ℤ) = 1 := by
  have hpow : ((-1 : ℤ) + 1) ^ j = 0 := by
    rw [neg_add_cancel, zero_pow (by omega : j ≠ 0)]
  rw [add_pow] at hpow
  simp only [one_pow, mul_one] at hpow
  rw [Finset.sum_range_succ'] at hpow
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul] at hpow
  have hbij : ∑ k ∈ Finset.range j, (-1 : ℤ) ^ (k + 1) * (Nat.choose j (k + 1) : ℤ) =
      -(∑ t ∈ Finset.Icc 1 j, (-1 : ℤ) ^ (t - 1) * (Nat.choose j t : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun k => k + 1) (fun t => t - 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro t ht
      rw [Finset.mem_Icc] at ht
      exact Finset.mem_range.mpr (by omega)
    · intro k _
      omega
    · intro t ht
      rw [Finset.mem_Icc] at ht
      omega
    · intro k _
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  rw [hbij] at hpow
  linarith

/-! ## 4. Exact Theorem G3.3(2) prime-by-prime local cancellation identity -/

/-- Exact Theorem G3.3(2) prime-by-prime local cancellation identity (caught in Red-Team M1):
`(1/p) * (p/(p - 1)) * (1 - p⁻²) + (1 - 1/p) * (1 - (p(p - 1))⁻¹) = 1` for all `p ≠ 0, 1`. -/
theorem g33_local_cancellation {p : ℚ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    (1 / p) * (p / (p - 1)) * (1 - 1 / p ^ 2) +
      (1 - 1 / p) * (1 - 1 / (p * (p - 1))) = 1 := by
  have hp1' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  field_simp
  ring

/-! ## 5. Exact Theorem G3.2 `SV-91` `Q = N^(12/25)` margins for `SV-89` V9 -/

/-- Exact Theorem G3.2 `B > A` margins at `v = 12/25` (`Q = N^(12/25)`): for all
`a0 ∈ [6/25, 1/2]` and `k0 ∈ [0, 6/25]`, all four `SV-91` Theorem 1.2 / `SV-89` V4 eq. (9)
margins are at least `1/50 > 0` (attained at `a0 = 1/2`). -/
theorem g32_B_gt_A_margins {a0 k0 : ℚ}
    (ha0 : 6 / 25 ≤ a0) (ha1 : a0 ≤ 1 / 2)
    (hk0 : 0 ≤ k0) (hk1 : k0 ≤ 6 / 25) :
    let v : ℚ := 12 / 25
    1 / 50 ≤ 1 - 2 * v ∧
    1 / 50 ≤ 1 - (a0 + v) ∧
    1 / 50 ≤ 2 - (a0 + 2 * k0 + 2 * v) ∧
    1 / 50 ≤ 2 - (2 * (a0 + k0) + v) ∧
    1 - (1 / 2 + v) = 1 / 50 := by
  have _ := ha0
  have _ := hk0
  refine ⟨by norm_num, by linarith, by linarith, by linarith, by norm_num⟩

/-- Type I `S_Q` exponent ceiling on `A ≥ B` at `v = 12/25`:
`k0 < min(13/25 - b0/2, 19/25 - b0)`. -/
def typeI_SQ_ceiling (b0 : ℚ) : ℚ :=
  min (13 / 25 - b0 / 2) (19 / 25 - b0)

/-- Exact equivalence for Theorem G3.2(2) on `A ≥ B` (`b0 ∈ [6/25, 1/2]`, `v = 12/25`):
all four `SV-89` V4 eq. (9) exponents are strictly negative iff `k0 < typeI_SQ_ceiling b0`. -/
theorem g32_A_ge_B_typeI_SQ_iff {b0 k0 : ℚ}
    (hb0 : 6 / 25 ≤ b0) (hb1 : b0 ≤ 1 / 2) :
    let v : ℚ := 12 / 25
    (2 * v - 1 < 0 ∧ b0 + v - 1 < 0 ∧
      b0 + 2 * k0 + 2 * v - 2 < 0 ∧ 2 * (b0 + k0) + v - 2 < 0) ↔
    k0 < typeI_SQ_ceiling b0 := by
  have _ := hb0
  dsimp only
  rw [typeI_SQ_ceiling, lt_min_iff]
  constructor
  · rintro ⟨_, _, h3, h4⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by norm_num, by linarith, by linarith, by linarith⟩

/-- Exact endpoint evaluations of `typeI_SQ_ceiling`: `2/5` at `b0 = 6/25` and `13/50` at `b0 = 1/2`. -/
theorem g32_A_ge_B_typeI_SQ_endpoints :
    typeI_SQ_ceiling (6 / 25) = 2 / 5 ∧ typeI_SQ_ceiling (1 / 2) = 13 / 50 := by
  norm_num [typeI_SQ_ceiling]

end SV96.BooleanChebyshev
