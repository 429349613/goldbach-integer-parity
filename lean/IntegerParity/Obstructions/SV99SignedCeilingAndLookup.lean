import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SV-101. Universal signed short-divisor `1/3` ceiling, sharp `N = 231` witness, constant-gap tower, and `J1` bounds

Exact arithmetic, combinatorial, and rational-certificate theorems for Wave 3 Track J (`SV-101`):
- Universal signed short-divisor gap ceiling `g ≤ 1/3` (Theorem J2.1): algebraic backbone,
  exact divisor-sum reduction for any prime triple `(q₁, q₂, q₃)` with `q₁ < q₂ < q₃`,
  `q₁ q₂ q₃ < N`, `q₃² < N < (q₁ q₂)²`, the explicit 8-triple chain covering `[232, 54567768]`
  (`≥ 68⁴`), Bertrand ratio `64 * (69/68)³ < 68`, and full unconditional closure for ALL `N ≥ 232`;
- Exact sharpness at `N = 231`: explicit rational weight `w231` verified exhaustively over
  all `2 ≤ n < 231` (`Z_{w231}(p) = 0` for primes, `3/7 ≤ Z_{w231}(n) ≤ 1` for composites,
  with `Z_{w231}(4) = 3/7 > 1/3`);
- Exact tower top-band & total gap certificates (Theorem J2.2: `sum(1/g_i) = 65/7`,
  `g_top = 7/65`, combined with `g_bot = 5/38` giving `35/591 > 1/17` via `35 * 17 = 595 > 591`),
  plus real-number tower norm exponent bound `√(6 + 2√6) < 331/100`;
- Exact `SV-90` eq. (20) 2D Selberg remainder (`3/10 + (7/5) η < 1 ↔ η < 1/2`) and
  `SV-101` Schur off-diagonal bound (`< 273936/10^6 < 1/2`).

No unproved analytic estimate is assumed as an axiom.
-/

open Finset

namespace SV99.SignedCeilingAndLookup

/-! ## 1. Universal signed short-divisor gap ceiling `g ≤ 1/3` (Theorem J2.1) -/

/-- Short-divisor witness sum `Z_w(n) = ∑_{d ∣ n, 2 ≤ d ≤ √N, d < n} w(d)`
with exact integer threshold `d * d ≤ N`. -/
def shortDivisorSum (N : ℕ) (w : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ d ∈ n.divisors with 2 ≤ d ∧ d * d ≤ N ∧ d < n, w d

/-- Theorem J2.1 algebraic backbone: for any signed weight `w : ℕ → ℚ`, gap `g : ℚ`,
and three indices `q₁, q₂, q₃` with `w qᵢ ≥ g` and `w q₁ + w q₂ + w q₃ ≤ 1`,
we have `g ≤ 1 / 3`. -/
theorem signed_short_divisor_gap_ceiling (w : ℕ → ℚ) (g : ℚ) (q₁ q₂ q₃ : ℕ)
    (h1 : g ≤ w q₁) (h2 : g ≤ w q₂) (h3 : g ≤ w q₃)
    (hsum : w q₁ + w q₂ + w q₃ ≤ 1) :
    g ≤ 1 / 3 := by
  linarith

private theorem not_prime_sq {q : ℕ} (hq : q.Prime) : ¬ (q ^ 2).Prime := by
  intro hp
  have hdvd : q ∣ q ^ 2 := ⟨q, by ring⟩
  rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hself
  · have := hq.two_le; omega
  · have h2 : 2 ≤ q := hq.two_le
    nlinarith

private theorem shortDivisorSum_prime_sq {N q : ℕ} (w : ℕ → ℚ)
    (hq : q.Prime) (hqN : q ^ 2 < N) :
    shortDivisorSum N w (q ^ 2) = w q := by
  have h2 : 2 ≤ q := hq.two_le
  have hfilt :
      (q ^ 2).divisors.filter (fun d => 2 ≤ d ∧ d * d ≤ N ∧ d < q ^ 2) = {q} := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hd2, _, hdlt⟩
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hq).mp hdvd
      have hi0 : i ≠ 0 := by
        intro h0
        subst h0
        simp at hd2
      have hi2 : i ≠ 2 := by
        intro h2eq
        subst h2eq
        exact lt_irrefl _ hdlt
      have hi1 : i = 1 := by omega
      subst hi1
      simp
    · rintro rfl
      refine ⟨⟨⟨d, by ring⟩, pow_ne_zero 2 hq.ne_zero⟩, h2, ?_, ?_⟩
      · nlinarith
      · nlinarith
  unfold shortDivisorSum
  rw [hfilt, Finset.sum_singleton]

private theorem shortDivisorSum_triple_prod {N q₁ q₂ q₃ : ℕ} (w : ℕ → ℚ)
    (hp1 : q₁.Prime) (hp2 : q₂.Prime) (hp3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃)
    (hsq3 : q₃ ^ 2 < N) (hcut : N < (q₁ * q₂) ^ 2) :
    shortDivisorSum N w (q₁ * q₂ * q₃) = w q₁ + w q₂ + w q₃ := by
  have hne0 : q₁ * q₂ * q₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hp1.ne_zero hp2.ne_zero) hp3.ne_zero
  have h21 : 2 ≤ q₁ := hp1.two_le
  have h22 : 2 ≤ q₂ := hp2.two_le
  have h23' : 2 ≤ q₃ := hp3.two_le
  have hfilt :
      (q₁ * q₂ * q₃).divisors.filter (fun d => 2 ≤ d ∧ d * d ≤ N ∧ d < q₁ * q₂ * q₃) =
        {q₁, q₂, q₃} := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hd2, hdN, _⟩
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      have hp_mem : p = q₁ ∨ p = q₂ ∨ p = q₃ := by
        have hpm : p ∣ q₁ * q₂ * q₃ := dvd_trans hpd hdvd
        rcases hp.dvd_mul.mp hpm with h12' | h3'
        · rcases hp.dvd_mul.mp h12' with h1' | h2'
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hp1).mp h1')
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hp2).mp h2'))
        · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp hp3).mp h3'))
      obtain ⟨k, rfl⟩ := hpd
      by_cases hk1 : k = 1
      · subst hk1
        simpa using hp_mem
      · have hk0 : k ≠ 0 := by
          intro h0
          subst h0
          simp at hd2
        obtain ⟨r, hr, hrk⟩ := Nat.exists_prime_and_dvd hk1
        have hpr_dvd : p * r ∣ q₁ * q₂ * q₃ :=
          dvd_trans (mul_dvd_mul_left p hrk) hdvd
        have hr_mem : r = q₁ ∨ r = q₂ ∨ r = q₃ := by
          have hrm : r ∣ q₁ * q₂ * q₃ := dvd_trans (dvd_mul_left r p) hpr_dvd
          rcases hr.dvd_mul.mp hrm with h12' | h3'
          · rcases hr.dvd_mul.mp h12' with h1' | h2'
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp1).mp h1')
            · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp2).mp h2'))
          · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr hp3).mp h3'))
        have hpr_ne : p ≠ r := by
          intro heq
          rw [← heq] at hpr_dvd
          rcases hp_mem with hpeq | hpeq | hpeq
          · rw [hpeq] at hpr_dvd
            have hq1_dvd : q₁ ∣ q₂ * q₃ := by
              have h' : q₁ * q₁ ∣ q₁ * (q₂ * q₃) := by
                simpa [mul_assoc] using hpr_dvd
              exact (Nat.mul_dvd_mul_iff_left hp1.pos).mp h'
            rcases hp1.dvd_mul.mp hq1_dvd with h | h
            · have := (Nat.prime_dvd_prime_iff_eq hp1 hp2).mp h; omega
            · have := (Nat.prime_dvd_prime_iff_eq hp1 hp3).mp h; omega
          · rw [hpeq] at hpr_dvd
            have hq2_dvd : q₂ ∣ q₁ * q₃ := by
              have h' : q₂ * q₂ ∣ q₂ * (q₁ * q₃) := by
                have hmul : q₁ * q₂ * q₃ = q₂ * (q₁ * q₃) := by ring
                rwa [hmul] at hpr_dvd
              exact (Nat.mul_dvd_mul_iff_left hp2.pos).mp h'
            rcases hp2.dvd_mul.mp hq2_dvd with h | h
            · have := (Nat.prime_dvd_prime_iff_eq hp2 hp1).mp h; omega
            · have := (Nat.prime_dvd_prime_iff_eq hp2 hp3).mp h; omega
          · rw [hpeq] at hpr_dvd
            have hq3_dvd : q₃ ∣ q₁ * q₂ := by
              have h' : q₃ * q₃ ∣ q₃ * (q₁ * q₂) := by
                have hmul : q₁ * q₂ * q₃ = q₃ * (q₁ * q₂) := by ring
                rwa [hmul] at hpr_dvd
              exact (Nat.mul_dvd_mul_iff_left hp3.pos).mp h'
            rcases hp3.dvd_mul.mp hq3_dvd with h | h
            · have := (Nat.prime_dvd_prime_iff_eq hp3 hp1).mp h; omega
            · have := (Nat.prime_dvd_prime_iff_eq hp3 hp2).mp h; omega
        have hge : q₁ * q₂ ≤ p * r := by
          rcases hp_mem with hpeq | hpeq | hpeq <;> rcases hr_mem with hreq | hreq | hreq
          · exact False.elim (hpr_ne (hpeq.trans hreq.symm))
          · rw [hpeq, hreq]
          · rw [hpeq, hreq]; exact Nat.mul_le_mul_left q₁ h23.le
          · rw [hpeq, hreq, mul_comm]
          · exact False.elim (hpr_ne (hpeq.trans hreq.symm))
          · rw [hpeq, hreq]; exact Nat.mul_le_mul h12.le h23.le
          · rw [hpeq, hreq, mul_comm q₃ q₁]; exact Nat.mul_le_mul_left q₁ h23.le
          · rw [hpeq, hreq]; exact Nat.mul_le_mul_right q₂ (le_trans h12.le h23.le)
          · exact False.elim (hpr_ne (hpeq.trans hreq.symm))
        have hle_d : p * r ≤ p * k :=
          Nat.mul_le_mul_left p (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hrk)
        have hle_pk : q₁ * q₂ ≤ p * k := le_trans hge hle_d
        have hbig : (q₁ * q₂) ^ 2 ≤ (p * k) * (p * k) := by
          rw [pow_two]
          exact Nat.mul_le_mul hle_pk hle_pk
        omega
    · rintro (hd | hd | hd)
      · rw [hd]
        refine ⟨⟨⟨q₂ * q₃, by ring⟩, hne0⟩, h21, ?_, ?_⟩
        · have h13 : q₁ ≤ q₃ := le_trans h12.le h23.le
          have hsq : q₁ * q₁ ≤ q₃ ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul h13 h13
          omega
        · have h23_ge : 4 ≤ q₂ * q₃ := Nat.mul_le_mul h22 h23'
          have hlt : q₁ < q₁ * (q₂ * q₃) := lt_mul_of_one_lt_right hp1.pos (by omega)
          simpa [mul_assoc] using hlt
      · rw [hd]
        refine ⟨⟨⟨q₁ * q₃, by ring⟩, hne0⟩, h22, ?_, ?_⟩
        · have hsq : q₂ * q₂ ≤ q₃ ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul h23.le h23.le
          omega
        · have h13_ge : 4 ≤ q₁ * q₃ := Nat.mul_le_mul h21 h23'
          have hlt : q₂ < q₂ * (q₁ * q₃) := lt_mul_of_one_lt_right hp2.pos (by omega)
          have hmul : q₁ * q₂ * q₃ = q₂ * (q₁ * q₃) := by ring
          rwa [hmul]
      · rw [hd]
        refine ⟨⟨⟨q₁ * q₂, by ring⟩, hne0⟩, h23', ?_, ?_⟩
        · rw [← pow_two]; exact hsq3.le
        · have h12_ge : 4 ≤ q₁ * q₂ := Nat.mul_le_mul h21 h22
          have hlt : q₃ < q₃ * (q₁ * q₂) := lt_mul_of_one_lt_right hp3.pos (by omega)
          have hmul : q₁ * q₂ * q₃ = q₃ * (q₁ * q₂) := by ring
          rwa [hmul]
  unfold shortDivisorSum
  rw [hfilt]
  have h12ne : q₁ ≠ q₂ := ne_of_lt h12
  have h13ne : q₁ ≠ q₃ := ne_of_lt (lt_trans h12 h23)
  have h23ne : q₂ ≠ q₃ := ne_of_lt h23
  rw [Finset.sum_insert (by simp [h12ne, h13ne]),
      Finset.sum_insert (by simp [h23ne]),
      Finset.sum_singleton]
  ring

/-- Complete divisor-sum deduction of Theorem J2.1 from any valid prime triple `(q₁, q₂, q₃)`:
if `g ≤ Z_w(n) ≤ 1` for all composites `4 ≤ n < N`, then `g ≤ 1 / 3`. -/
theorem signed_gap_ceiling_from_prime_triple {N q₁ q₂ q₃ : ℕ} (w : ℕ → ℚ) (g : ℚ)
    (hp1 : q₁.Prime) (hp2 : q₂.Prime) (hp3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃)
    (hsq3 : q₃ ^ 2 < N) (hprod : q₁ * q₂ * q₃ < N) (hcut : N < (q₁ * q₂) ^ 2)
    (hlo : ∀ n, 4 ≤ n → n < N → ¬ n.Prime → g ≤ shortDivisorSum N w n)
    (hhi : ∀ n, 4 ≤ n → n < N → ¬ n.Prime → shortDivisorSum N w n ≤ 1) :
    g ≤ 1 / 3 := by
  have h21 : 2 ≤ q₁ := hp1.two_le
  have h22 : 2 ≤ q₂ := hp2.two_le
  have h23' : 2 ≤ q₃ := hp3.two_le
  have h12_ge4 : 4 ≤ q₁ * q₂ := Nat.mul_le_mul h21 h22
  have hprod_ge4 : 4 ≤ q₁ * q₂ * q₃ := by
    have : 4 * 2 ≤ (q₁ * q₂) * q₃ := Nat.mul_le_mul h12_ge4 h23'
    omega
  have hq1_sq_lt : q₁ ^ 2 < N := by
    have h13 : q₁ ≤ q₃ := le_trans h12.le h23.le
    have : q₁ ^ 2 ≤ q₃ ^ 2 := Nat.pow_le_pow_left h13 2
    omega
  have hq2_sq_lt : q₂ ^ 2 < N := by
    have : q₂ ^ 2 ≤ q₃ ^ 2 := Nat.pow_le_pow_left h23.le 2
    omega
  have hnp1 : ¬ (q₁ ^ 2).Prime := not_prime_sq hp1
  have hnp2 : ¬ (q₂ ^ 2).Prime := not_prime_sq hp2
  have hnp3 : ¬ (q₃ ^ 2).Prime := not_prime_sq hp3
  have hnp_prod : ¬ (q₁ * q₂ * q₃).Prime := by
    intro hp
    rcases Nat.prime_mul_iff.mp hp with ⟨_, h3_eq⟩ | ⟨h12_eq, _⟩
    · omega
    · omega
  have hw1 : g ≤ w q₁ := by
    rw [← shortDivisorSum_prime_sq w hp1 hq1_sq_lt]
    exact hlo (q₁ ^ 2) (by nlinarith) hq1_sq_lt hnp1
  have hw2 : g ≤ w q₂ := by
    rw [← shortDivisorSum_prime_sq w hp2 hq2_sq_lt]
    exact hlo (q₂ ^ 2) (by nlinarith) hq2_sq_lt hnp2
  have hw3 : g ≤ w q₃ := by
    rw [← shortDivisorSum_prime_sq w hp3 hsq3]
    exact hlo (q₃ ^ 2) (by nlinarith) hsq3 hnp3
  have hsum : w q₁ + w q₂ + w q₃ ≤ 1 := by
    rw [← shortDivisorSum_triple_prod w hp1 hp2 hp3 h12 h23 hsq3 hcut]
    exact hhi (q₁ * q₂ * q₃) hprod_ge4 hprod hnp_prod
  exact signed_short_divisor_gap_ceiling w g q₁ q₂ q₃ hw1 hw2 hw3 hsum

/-! ## 2. Exact 8-triple Bertrand chain certificate & unconditional `∀ N ≥ 232` closure -/

/-- Exact Bertrand-triple chain certificate for Theorem J2.1:
all 8 explicit prime triples cover `[232, 54567768]` with `q₁ q₂ q₃ < N_min`, `q₃² < N_min`,
and `(q₁ q₂)² > N_max`, `54567768 ≥ 68⁴`, and Bertrand ratio `64 * (69/68)³ < 68`. -/
theorem bertrand_triple_chain_cert :
    (Nat.Prime 3 ∧ Nat.Prime 7 ∧ Nat.Prime 11 ∧
      3 * 7 * 11 < 232 ∧ 11 ^ 2 < 232 ∧ 440 < (3 * 7) ^ 2) ∧
    (Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 11 ∧
      5 * 7 * 11 < 441 ∧ 11 ^ 2 < 441 ∧ 1224 < (5 * 7) ^ 2) ∧
    (Nat.Prime 7 ∧ Nat.Prime 11 ∧ Nat.Prime 13 ∧
      7 * 11 * 13 < 1225 ∧ 13 ^ 2 < 1225 ∧ 5928 < (7 * 11) ^ 2) ∧
    (Nat.Prime 11 ∧ Nat.Prime 13 ∧ Nat.Prime 17 ∧
      11 * 13 * 17 < 5929 ∧ 17 ^ 2 < 5929 ∧ 20448 < (11 * 13) ^ 2) ∧
    (Nat.Prime 17 ∧ Nat.Prime 19 ∧ Nat.Prime 23 ∧
      17 * 19 * 23 < 20449 ∧ 23 ^ 2 < 20449 ∧ 104328 < (17 * 19) ^ 2) ∧
    (Nat.Prime 29 ∧ Nat.Prime 31 ∧ Nat.Prime 37 ∧
      29 * 31 * 37 < 104329 ∧ 37 ^ 2 < 104329 ∧ 808200 < (29 * 31) ^ 2) ∧
    (Nat.Prime 47 ∧ Nat.Prime 53 ∧ Nat.Prime 59 ∧
      47 * 53 * 59 < 808201 ∧ 59 ^ 2 < 808201 ∧ 6205080 < (47 * 53) ^ 2) ∧
    (Nat.Prime 83 ∧ Nat.Prime 89 ∧ Nat.Prime 97 ∧
      83 * 89 * 97 < 6205081 ∧ 97 ^ 2 < 6205081 ∧ 54567768 < (83 * 89) ^ 2) ∧
    68 ^ 4 ≤ 54567768 ∧
    (64 : ℚ) * (69 / 68) ^ 3 < 68 := by
  norm_num

/-- Every integer `N ≥ 232` admits a prime triple `q₁ < q₂ < q₃` satisfying
`q₁ q₂ q₃ < N`, `q₃² < N`, and `N < (q₁ q₂)²` (8-triple chain up to `54567768 ≥ 68⁴`,
and 3 applications of Bertrand's postulate for `N ≥ 68⁴`). -/
theorem exists_valid_prime_triple_all_N {N : ℕ} (hN : 232 ≤ N) :
    ∃ q₁ q₂ q₃ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧
      q₁ < q₂ ∧ q₂ < q₃ ∧ q₁ * q₂ * q₃ < N ∧ q₃ ^ 2 < N ∧ N < (q₁ * q₂) ^ 2 := by
  have hc := bertrand_triple_chain_cert
  by_cases h1 : N ≤ 440
  · exact ⟨3, 7, 11, hc.1.1, hc.1.2.1, hc.1.2.2.1, by omega, by omega,
      by omega, by omega, by omega⟩
  by_cases h2 : N ≤ 1224
  · exact ⟨5, 7, 11, hc.2.1.1, hc.2.1.2.1, hc.2.1.2.2.1, by omega, by omega,
      by omega, by omega, by omega⟩
  by_cases h3 : N ≤ 5928
  · exact ⟨7, 11, 13, hc.2.2.1.1, hc.2.2.1.2.1, hc.2.2.1.2.2.1, by omega, by omega,
      by omega, by omega, by omega⟩
  by_cases h4 : N ≤ 20448
  · exact ⟨11, 13, 17, hc.2.2.2.1.1, hc.2.2.2.1.2.1, hc.2.2.2.1.2.2.1, by omega, by omega,
      by omega, by omega, by omega⟩
  by_cases h5 : N ≤ 104328
  · exact ⟨17, 19, 23, hc.2.2.2.2.1.1, hc.2.2.2.2.1.2.1, hc.2.2.2.2.1.2.2.1, by omega, by omega,
      by omega, by omega, by omega⟩
  by_cases h6 : N ≤ 808200
  · exact ⟨29, 31, 37, hc.2.2.2.2.2.1.1, hc.2.2.2.2.2.1.2.1, hc.2.2.2.2.2.1.2.2.1,
      by omega, by omega, by omega, by omega, by omega⟩
  by_cases h7 : N ≤ 6205080
  · exact ⟨47, 53, 59, hc.2.2.2.2.2.2.1.1, hc.2.2.2.2.2.2.1.2.1, hc.2.2.2.2.2.2.1.2.2.1,
      by omega, by omega, by omega, by omega, by omega⟩
  by_cases h8 : N ≤ 54567768
  · exact ⟨83, 89, 97, hc.2.2.2.2.2.2.2.1.1, hc.2.2.2.2.2.2.2.1.2.1, hc.2.2.2.2.2.2.2.1.2.2.1,
      by omega, by omega, by omega, by omega, by omega⟩
  -- For N > 54567768 ≥ 68⁴: let m = ⌊N^{1/4}⌋ ≥ 68 and apply Bertrand's postulate three times.
  set s := Nat.sqrt N
  set m := Nat.sqrt s
  have hs_le : s ^ 2 ≤ N := by
    simpa [pow_two] using Nat.sqrt_le N
  have hN_lt_s : N < (s + 1) ^ 2 := by
    simpa [pow_two] using Nat.lt_succ_sqrt N
  have hm_le : m ^ 2 ≤ s := by
    simpa [pow_two] using Nat.sqrt_le s
  have hs_lt_m : s < (m + 1) ^ 2 := by
    simpa [pow_two] using Nat.lt_succ_sqrt s
  have hm4_le : m ^ 4 ≤ N := by
    have hsq : (m ^ 2) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hm_le 2
    have h4 : (m ^ 2) ^ 2 = m ^ 4 := by ring
    omega
  have hN_lt_m4 : N < (m + 1) ^ 4 := by
    have hs1 : s + 1 ≤ (m + 1) ^ 2 := hs_lt_m
    have hsq : (s + 1) ^ 2 ≤ ((m + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hs1 2
    have h4 : ((m + 1) ^ 2) ^ 2 = (m + 1) ^ 4 := by ring
    omega
  have hm68 : 68 ≤ m := by
    by_contra hlt
    have hm67 : m + 1 ≤ 68 := by omega
    have hpow : (m + 1) ^ 4 ≤ 68 ^ 4 := Nat.pow_le_pow_left hm67 4
    omega
  obtain ⟨q₁, hp1, hq1_gt, hq1_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (m + 1) (by omega)
  obtain ⟨q₂, hp2, hq2_gt, hq2_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul q₁ hp1.ne_zero
  obtain ⟨q₃, hp3, hq3_gt, hq3_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul q₂ hp2.ne_zero
  have h64 : 64 * (m + 1) ^ 3 < m ^ 4 := by
    set k := m - 68
    have hmk : m = 68 + k := by omega
    rw [hmk]
    have hid : (68 + k) ^ 4 = 64 * (68 + k + 1) ^ 3 +
        (k ^ 4 + 208 * k ^ 3 + 14496 * k ^ 2 + 343616 * k + 356800) := by
      ring
    omega
  have hq2_le' : q₂ ≤ 4 * (m + 1) := by omega
  have hq3_le' : q₃ ≤ 8 * (m + 1) := by omega
  have hprod_le : q₁ * q₂ * q₃ ≤ 64 * (m + 1) ^ 3 := by
    have h12_le : q₁ * q₂ ≤ (2 * (m + 1)) * (4 * (m + 1)) := Nat.mul_le_mul hq1_le hq2_le'
    have h123_le : (q₁ * q₂) * q₃ ≤ ((2 * (m + 1)) * (4 * (m + 1))) * (8 * (m + 1)) :=
      Nat.mul_le_mul h12_le hq3_le'
    have hsimp : ((2 * (m + 1)) * (4 * (m + 1))) * (8 * (m + 1)) = 64 * (m + 1) ^ 3 := by ring
    omega
  have hq3_sq_lt : q₃ ^ 2 < N := by
    have hq3_sq : q₃ ^ 2 ≤ (8 * (m + 1)) ^ 2 := Nat.pow_le_pow_left hq3_le' 2
    have h8sq : (8 * (m + 1)) ^ 2 = 64 * (m + 1) ^ 2 := by ring
    have hcube : (m + 1) ^ 2 < (m + 1) ^ 3 := by
      have hpos : 0 < (m + 1) ^ 2 := Nat.pow_pos (by omega)
      have hlt : (m + 1) ^ 2 < (m + 1) ^ 2 * (m + 1) := lt_mul_of_one_lt_right hpos (by omega)
      have h3 : (m + 1) ^ 2 * (m + 1) = (m + 1) ^ 3 := by ring
      omega
    omega
  have hq1q2_gt : (m + 1) ^ 2 < q₁ * q₂ := by
    have hq2_gt' : m + 1 < q₂ := lt_trans hq1_gt hq2_gt
    have hmul : (m + 1) * (m + 1) < q₁ * q₂ := Nat.mul_lt_mul_of_lt_of_lt hq1_gt hq2_gt'
    simpa [pow_two] using hmul
  have hcut : N < (q₁ * q₂) ^ 2 := by
    have hsq : ((m + 1) ^ 2) ^ 2 < (q₁ * q₂) ^ 2 := Nat.pow_lt_pow_left hq1q2_gt (by omega)
    have h4 : ((m + 1) ^ 2) ^ 2 = (m + 1) ^ 4 := by ring
    omega
  exact ⟨q₁, q₂, q₃, hp1, hp2, hp3, hq2_gt, hq3_gt, by omega, hq3_sq_lt, hcut⟩

/-- Full unconditional Theorem J2.1 for EVERY integer `N ≥ 232`:
no signed short-divisor weight `w : ℕ → ℚ` can achieve composite gap `g > 1 / 3`
while maintaining `Z_w(n) ≤ 1` for all composites `4 ≤ n < N`. -/
theorem signed_short_divisor_gap_le_one_third_all_N {N : ℕ} (hN : 232 ≤ N)
    (w : ℕ → ℚ) (g : ℚ)
    (hlo : ∀ n, 4 ≤ n → n < N → ¬ n.Prime → g ≤ shortDivisorSum N w n)
    (hhi : ∀ n, 4 ≤ n → n < N → ¬ n.Prime → shortDivisorSum N w n ≤ 1) :
    g ≤ 1 / 3 := by
  obtain ⟨q₁, q₂, q₃, hp1, hp2, hp3, h12, h23, hprod, hsq3, hcut⟩ :=
    exists_valid_prime_triple_all_N hN
  exact signed_gap_ceiling_from_prime_triple w g hp1 hp2 hp3 h12 h23 hsq3 hprod hcut hlo hhi

/-! ## 3. Exact sharpness of Theorem J2.1 at `N = 231` (`g = 3/7 > 1/3`) -/

/-- Integer numerators (over denominator `7`) of the exact `N = 231` witness `w231`. -/
def w231Num : ℕ → ℤ
  | 2 => 3
  | 3 => 3
  | 5 => 3
  | 6 => -2
  | 7 => 3
  | 8 => 1
  | 10 => -2
  | 11 => 3
  | 13 => 3
  | 14 => -2
  | 15 => -2
  | _ => 0

/-- Exact rational weight `w231 : ℕ → ℚ` achieving composite gap `3/7 > 1/3` at `N = 231`. -/
def w231 (d : ℕ) : ℚ := (w231Num d : ℚ) / 7

/-- Fast explicit 11-term numerator sum for `N = 231`. -/
private def w231Fast (n : ℕ) : ℤ :=
  (if 2 ∣ n ∧ 2 < n then 3 else 0) +
  (if 3 ∣ n ∧ 3 < n then 3 else 0) +
  (if 5 ∣ n ∧ 5 < n then 3 else 0) +
  (if 6 ∣ n ∧ 6 < n then -2 else 0) +
  (if 7 ∣ n ∧ 7 < n then 3 else 0) +
  (if 8 ∣ n ∧ 8 < n then 1 else 0) +
  (if 10 ∣ n ∧ 10 < n then -2 else 0) +
  (if 11 ∣ n ∧ 11 < n then 3 else 0) +
  (if 13 ∣ n ∧ 13 < n then 3 else 0) +
  (if 14 ∣ n ∧ 14 < n then -2 else 0) +
  (if 15 ∣ n ∧ 15 < n then -2 else 0)

/-- Exact trial-division primality test for `2 ≤ n < 231` (`√231 < 17`, so primes `≤ 13` suffice). -/
private def isPrimeSmall (n : ℕ) : Bool :=
  !(2 ∣ n && 2 < n) && !(3 ∣ n && 3 < n) && !(5 ∣ n && 5 < n) &&
  !(7 ∣ n && 7 < n) && !(11 ∣ n && 11 < n) && !(13 ∣ n && 13 < n)

private theorem isPrimeSmall_iff {n : ℕ} (hn2 : 2 ≤ n) (hn231 : n < 231) :
    isPrimeSmall n = true ↔ n.Prime := by
  unfold isPrimeSmall
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  constructor
  · intro h
    by_contra hnp
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hlt : n.minFac < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd)
      (fun heq => hnp (heq ▸ hp))
    have hsq : n.minFac ^ 2 ≤ n := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      simpa [pow_two] using this
    have hle15 : n.minFac ≤ 15 := by nlinarith
    have hge2 : 2 ≤ n.minFac := hp.two_le
    have hcontra : ∀ p : ℕ, (¬ p ∣ n ∨ ¬ p < n) → n.minFac = p → False := by
      intro p hdisj heq
      rcases hdisj with hnd | hnl
      · exact hnd (heq ▸ hdvd)
      · exact hnl (heq ▸ hlt)
    interval_cases n.minFac
    · exact hcontra 2 h.1.1.1.1.1 rfl
    · exact hcontra 3 h.1.1.1.1.2 rfl
    · norm_num at hp
    · exact hcontra 5 h.1.1.1.2 rfl
    · norm_num at hp
    · exact hcontra 7 h.1.1.2 rfl
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact hcontra 11 h.1.2 rfl
    · norm_num at hp
    · exact hcontra 13 h.2 rfl
    · norm_num at hp
    · norm_num at hp
  · intro hp
    have hno : ∀ p : ℕ, 2 ≤ p → ¬ p ∣ n ∨ ¬ p < n := by
      intro p hp2
      by_cases hdvd : p ∣ n
      · right
        rcases hp.eq_one_or_self_of_dvd p hdvd with h1 | hself <;> omega
      · exact Or.inl hdvd
    exact ⟨⟨⟨⟨⟨hno 2 (by omega), hno 3 (by omega)⟩, hno 5 (by omega)⟩,
      hno 7 (by omega)⟩, hno 11 (by omega)⟩, hno 13 (by omega)⟩

private def checkW231 (n : ℕ) : Bool :=
  if isPrimeSmall n then w231Fast n == 0
  else decide (3 ≤ w231Fast n ∧ w231Fast n ≤ 7)

private def checkChunk (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkW231 (start + k) && checkChunk start k

private theorem checkChunk_spec (start len : ℕ) (h : checkChunk start len = true) :
    ∀ n, start ≤ n → n < start + len → checkW231 n = true := by
  induction len with
  | zero => intro n h1 h2; omega
  | succ k ih =>
    simp only [checkChunk, Bool.and_eq_true] at h
    intro n h1 h2
    by_cases heq : n = start + k
    · subst heq; exact h.1
    · exact ih h.2 n h1 (by omega)

private theorem checkChunk_0 : checkChunk 2 50 = true := by decide
private theorem checkChunk_1 : checkChunk 52 50 = true := by decide
private theorem checkChunk_2 : checkChunk 102 50 = true := by decide
private theorem checkChunk_3 : checkChunk 152 50 = true := by decide
private theorem checkChunk_4 : checkChunk 202 29 = true := by decide

private theorem checkW231_all {n : ℕ} (hn2 : 2 ≤ n) (hn231 : n < 231) :
    checkW231 n = true := by
  by_cases h1 : n < 52
  · exact checkChunk_spec 2 50 checkChunk_0 n hn2 h1
  by_cases h2 : n < 102
  · exact checkChunk_spec 52 50 checkChunk_1 n (by omega) h2
  by_cases h3 : n < 152
  · exact checkChunk_spec 102 50 checkChunk_2 n (by omega) h3
  by_cases h4 : n < 202
  · exact checkChunk_spec 152 50 checkChunk_3 n (by omega) h4
  · exact checkChunk_spec 202 29 checkChunk_4 n (by omega) hn231

private theorem shortDivisorSum_231_eq (n : ℕ) (hn : 2 ≤ n) :
    shortDivisorSum 231 w231 n = (w231Fast n : ℚ) / 7 := by
  have hfilt :
      n.divisors.filter (fun d => 2 ≤ d ∧ d * d ≤ 231 ∧ d < n) =
        (Finset.Icc 2 15).filter (fun d => d ∣ n ∧ d < n) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    have hn0 : n ≠ 0 := by omega
    constructor
    · rintro ⟨⟨hdvd, _⟩, hd2, hdsq, hdlt⟩
      have hd15 : d ≤ 15 := by nlinarith
      exact ⟨⟨hd2, hd15⟩, hdvd, hdlt⟩
    · rintro ⟨⟨hd2, hd15⟩, hdvd, hdlt⟩
      have hdsq : d * d ≤ 231 := by nlinarith
      exact ⟨⟨hdvd, hn0⟩, hd2, hdsq, hdlt⟩
  have hIcc : Finset.Icc 2 15 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} := by decide
  unfold shortDivisorSum w231
  rw [hfilt, Finset.sum_filter]
  have hdiv : (∑ x ∈ Finset.Icc 2 15, if x ∣ n ∧ x < n then (w231Num x : ℚ) / 7 else 0) =
      (∑ x ∈ Finset.Icc 2 15, if x ∣ n ∧ x < n then (w231Num x : ℚ) else 0) / 7 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [hdiv, hIcc]
  congr 1
  simp [w231Num, w231Fast]
  ring

/-- Exact sharpness of Theorem J2.1 at `N = 231`:
- for ALL primes `2 ≤ p < 231`, `Z_{w231}(p) = 0`;
- for ALL composites `2 ≤ n < 231`, `3/7 ≤ Z_{w231}(n) ≤ 1`;
- and `Z_{w231}(4) = 3/7 > 1/3`. -/
theorem sharpness_at_231 :
    (∀ p, 2 ≤ p → p < 231 → p.Prime → shortDivisorSum 231 w231 p = 0) ∧
    (∀ n, 2 ≤ n → n < 231 → ¬ n.Prime →
      3 / 7 ≤ shortDivisorSum 231 w231 n ∧ shortDivisorSum 231 w231 n ≤ 1) ∧
    shortDivisorSum 231 w231 4 = 3 / 7 ∧
    (1 / 3 : ℚ) < 3 / 7 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · intro p hp2 hp231 hp
    have hchk := checkW231_all hp2 hp231
    have hsm : isPrimeSmall p = true := (isPrimeSmall_iff hp2 hp231).mpr hp
    unfold checkW231 at hchk
    rw [hsm, ite_eq_left rfl] at hchk
    have hzero : w231Fast p = 0 := beq_iff_eq.mp hchk
    rw [shortDivisorSum_231_eq p hp2, hzero]
    norm_num
  · intro n hn2 hn231 hnp
    have hchk := checkW231_all hn2 hn231
    have hsm : isPrimeSmall n = false := by
      cases hs : isPrimeSmall n
      · rfl
      · exact False.elim (hnp ((isPrimeSmall_iff hn2 hn231).mp hs))
    unfold checkW231 at hchk
    rw [hsm] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
    rw [shortDivisorSum_231_eq n hn2]
    have hlo : (3 : ℚ) ≤ (w231Fast n : ℚ) := by exact_mod_cast hchk.1
    have hhi : (w231Fast n : ℚ) ≤ 7 := by exact_mod_cast hchk.2
    exact ⟨by linarith, by linarith⟩
  · rw [shortDivisorSum_231_eq 4 (by norm_num)]
    have h4 : w231Fast 4 = 3 := by decide
    rw [h4]
    norm_num

/-! ## 4. Exact tower top-band, total gap (`> 1/17`), and `‖w_tower‖_div` exponent certificates -/

/-- Exact Theorem J2.2 top-band & total gap rational certificate:
`1/(1/3) + 1/(7/16) + 1/(1/2) + 1/(1/2) = 65/7`, `g_top = 7/65`, and combining with
`g_bot = 5/38` yields `1 / (65/7 + 38/5) = 35/591 > 1/17` (`35 * 17 = 595 > 591`). -/
theorem tower_top_band_and_total_gap :
    1 / (1 / 3 : ℚ) + 1 / (7 / 16) + 1 / (1 / 2) + 1 / (1 / 2) = 65 / 7 ∧
    1 / (65 / 7 : ℚ) = 7 / 65 ∧
    1 / (65 / 7 + 1 / (5 / 38) : ℚ) = 35 / 591 ∧
    (35 : ℕ) * 17 = 595 ∧
    (1 / 17 : ℚ) < 35 / 591 := by
  norm_num

/-- Exact real-number `‖w_tower‖_div` exponent certificate:
`√(6 + 2√6) < 331 / 100`. -/
theorem tower_div_norm_exponent_bound :
    Real.sqrt (6 + 2 * Real.sqrt 6) < 331 / 100 := by
  have hsqrt6 : Real.sqrt 6 < 49561 / 20000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hinner : 6 + 2 * Real.sqrt 6 < (331 / 100 : ℝ) ^ 2 := by
    linarith
  exact (Real.sqrt_lt' (by norm_num)).mpr hinner

/-! ## 5. Exact `SV-90` eq. (20) 2D Selberg remainder & `SV-101` Schur test bounds (Objective J1) -/

/-- Exact `SV-90` eq. (20) 2D Selberg ramp remainder equivalence:
`3/10 + (7/5) η < 1 ↔ η < 1/2` with exact margin `1 - (3/10 + (7/5) η) = (7/10)(1 - 2 η)`. -/
theorem sv90_eq20_selberg2d_remainder (η : ℚ) :
    (3 / 10 + (7 / 5) * η < 1 ↔ η < 1 / 2) ∧
    1 - (3 / 10 + (7 / 5) * η) = (7 / 10) * (1 - 2 * η) := by
  exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, by ring⟩

/-- Exact `SV-101` Schur off-diagonal bound at `A = 20` (with `log 2 > 6931/10000`, `π < 31416/10000`):
`16 / ((6931/10000)² * 20²) * ((31416/10000)² / 3) < 273936/1000000 < 1/2`. -/
theorem schur_off_diagonal_bound :
    let log2_lo : ℚ := 6931 / 10000
    let pi_hi : ℚ := 31416 / 10000
    let A : ℚ := 20
    (16 / (log2_lo ^ 2 * A ^ 2)) * (pi_hi ^ 2 / 3) < 273936 / 1000000 ∧
    (273936 / 1000000 : ℚ) < 1 / 2 ∧
    (726064 / 1000000 : ℚ) < 1 - (16 / (log2_lo ^ 2 * A ^ 2)) * (pi_hi ^ 2 / 3) := by
  norm_num

end SV99.SignedCeilingAndLookup
