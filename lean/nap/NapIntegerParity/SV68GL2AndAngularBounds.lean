import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# `SV-66` / `SV-68` / `IP-25`, Balanced-Bilinear AP LP Bounds, and `GL_2` Uncertainty Exponents

Author: `nap`

Contents:
1. `SV-66` general even-`Ω` squarefree divisor-pairing theorem for all `m : ℕ` (via the exact
   involution `d ↦ m / d` on `m.divisors`), prime contrast `= 1`, and concrete 4-prime witness
   `m = 210 = 2 * 3 * 5 * 7`.
2. `SV-68` exact finite-window parity identities for `w_-` and `w_+`, `d` non-negativity floor,
   exact algebraic deficit locks for `[J, J]_{w_-}` (independent of `d`) and `[F_1, F_2]_{w_-}`
   (independent of `α_1, α_2`), `IP-25` Cauchy–Schwarz floor & numeric bounds (`> 1/4` and
   `Real.log 9 > 2`), and the `Ω = 5` cliff-plateau truncation failure witness.
3. Balanced-bilinear AP LP `u`-cancellation peak `(5 - θ) / 8` and tightness, full
   Ramanujan–Selberg `16/5` ceiling vs. `K_1 = 2.90067831`, WZS `v(t)` two-branch reduction and
   unique maximum `153/256` at `t = 25/128`, `P_2 × P_k` parity signatures, and balanced fallback
   threshold `153/256 - 53/200 < 1/3`.
4. `GL_2` spectral uncertainty conservation law exponent theorems: Voronoi degree-2 penalty
   `α + 1/2`, Blomer–Harcos Kim–Sarnak walls `25/32` and `25/64`, and universal `≥ 1/2` floors.
-/

namespace NapIntegerParity

open scoped BigOperators
open ArithmeticFunction

/-! ## Section 1: `SV-66` General Even-`Ω` Squarefree Divisor-Pairing Theorem -/

private lemma moebius_mul_div_eq_of_squarefree {m d : ℕ} (hm : Squarefree m) (hd : d ∣ m) :
    (ArithmeticFunction.moebius (m / d) : ℤ) =
      (ArithmeticFunction.moebius m : ℤ) * (ArithmeticFunction.moebius d : ℤ) := by
  have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd
  have hcop : Nat.Coprime d (m / d) := by
    refine Nat.coprime_of_dvd fun p hp hpd hpm => ?_
    have hsq : p * p ∣ m := by
      rw [← hmul]
      exact mul_dvd_mul hpd hpm
    exact hp.not_isUnit (hm p hsq)
  have hsd : Squarefree d := hm.squarefree_of_dvd hd
  have hμm : (ArithmeticFunction.moebius m : ℤ) =
      (ArithmeticFunction.moebius d : ℤ) * (ArithmeticFunction.moebius (m / d) : ℤ) := by
    conv_lhs => rw [← hmul]
    exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  have hμd_sq : (ArithmeticFunction.moebius d : ℤ) ^ 2 = 1 := by
    simpa [hsd] using (ArithmeticFunction.moebius_sq (n := d))
  calc
    (ArithmeticFunction.moebius (m / d) : ℤ)
        = (ArithmeticFunction.moebius d : ℤ) ^ 2 * (ArithmeticFunction.moebius (m / d) : ℤ) := by
            rw [hμd_sq, one_mul]
    _ = ((ArithmeticFunction.moebius d : ℤ) * (ArithmeticFunction.moebius (m / d) : ℤ)) *
          (ArithmeticFunction.moebius d : ℤ) := by ring
    _ = (ArithmeticFunction.moebius m : ℤ) * (ArithmeticFunction.moebius d : ℤ) := by rw [← hμm]

private lemma sum_moebius_divisors_eq_zero {m : ℕ} (h1 : 1 < m) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) = 0 := by
  have hmz : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m = 0 := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
    have hne : m ≠ 1 := by omega
    simp [hne]
  rw [ArithmeticFunction.mul_apply] at hmz
  rw [Nat.sum_divisorsAntidiagonal (fun d e =>
      (ArithmeticFunction.moebius d : ℤ) * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)] at hmz
  calc
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ)
        = ∑ d ∈ m.divisors,
            (ArithmeticFunction.moebius d : ℤ) *
              (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (m / d) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
            have hdiv_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)) hd_pos
            simp [ArithmeticFunction.zeta_apply_ne (by omega : m / d ≠ 0)]
    _ = 0 := hmz

private lemma cardFactors_eq_primeFactors_card_of_squarefree :
    ∀ {m : ℕ}, Squarefree m → ArithmeticFunction.cardFactors m = m.primeFactors.card := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    have hm0 : m ≠ 0 := hm.ne_zero
    by_cases h1 : m = 1
    · subst h1
      simp
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨k, rfl⟩ := hpm
      have hk0 : k ≠ 0 := fun h => hm0 (by simp [h])
      have hpk_ndvd : ¬ p ∣ k := by
        intro hpk
        have hsq : p * p ∣ p * k := mul_dvd_mul_left p hpk
        exact hp.not_isUnit (hm p hsq)
      have hk_sqf : Squarefree k := hm.squarefree_of_dvd (dvd_mul_left k p)
      have hk_lt : k < p * k := by
        have hp2 : 2 ≤ p := hp.two_le
        have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        nlinarith
      have hcf : ArithmeticFunction.cardFactors (p * k) =
          ArithmeticFunction.cardFactors p + ArithmeticFunction.cardFactors k :=
        ArithmeticFunction.cardFactors_mul hp.ne_zero hk0
      have hpf : (p * k).primeFactors = p.primeFactors ∪ k.primeFactors :=
        Nat.primeFactors_mul hp.ne_zero hk0
      have hdisj : Disjoint p.primeFactors k.primeFactors := by
        rw [hp.primeFactors, Finset.disjoint_singleton_left]
        intro hmem
        exact hpk_ndvd (Nat.dvd_of_mem_primeFactors hmem)
      rw [hcf, ArithmeticFunction.cardFactors_apply_prime hp, ih k hk_lt hk_sqf,
        hpf, Finset.card_union_of_disjoint hdisj, hp.primeFactors, Finset.card_singleton]

/-- Exact `SV-66` pairing equation for every squarefree integer `m > 1`:
`(1 + μ(m)) * ∑_{d ∣ m, d^2 < m} μ(d) = 0`. -/
theorem moebius_half_sum_mul_one_add {m : ℕ} (hm : Squarefree m) (h1 : 1 < m) :
    (1 + (ArithmeticFunction.moebius m : ℤ)) *
      ∑ d ∈ m.divisors.filter (fun d => d ^ 2 < m), (ArithmeticFunction.moebius d : ℤ) = 0 := by
  have hm0 : m ≠ 0 := by omega
  set S_lo : Finset ℕ := m.divisors.filter (fun d => d ^ 2 < m)
  set S_hi : Finset ℕ := m.divisors.filter (fun d => m < d ^ 2)
  have hno_sq : ∀ d ∈ m.divisors, d ^ 2 ≠ m := by
    intro d _ hsq
    have hunit : IsUnit d := hm d (by rw [← sq, hsq])
    have hd1 : d = 1 := Nat.isUnit_iff.mp hunit
    subst hd1
    norm_num at hsq
    omega
  have hpart : m.divisors = S_lo ∪ S_hi := by
    ext d
    simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hd
      rcases lt_or_gt_of_ne (hno_sq d hd) with hlt | hgt
      · exact Or.inl ⟨hd, hlt⟩
      · exact Or.inr ⟨hd, hgt⟩
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
  have hdisj : Disjoint S_lo S_hi := by
    rw [Finset.disjoint_left]
    intro d hlo hhi
    simp only [S_lo, S_hi, Finset.mem_filter] at hlo hhi
    omega
  have hsum_hi :
      ∑ d ∈ S_hi, (ArithmeticFunction.moebius d : ℤ) =
        (ArithmeticFunction.moebius m : ℤ) *
          ∑ d ∈ S_lo, (ArithmeticFunction.moebius d : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun d => m / d) (fun d => m / d) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [S_hi, S_lo, Finset.mem_filter] at hd ⊢
      rcases hd with ⟨hd_mem, hd_gt⟩
      have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd_mem
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
      refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, hm0⟩, ?_⟩
      by_contra hle
      push Not at hle
      have hq_le : d ≤ m / d := by
        nlinarith
      have : d ^ 2 ≤ m := by
        nlinarith
      nlinarith
    · intro d hd
      simp only [S_lo, S_hi, Finset.mem_filter] at hd ⊢
      rcases hd with ⟨hd_mem, hd_lt⟩
      have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd_mem
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
      refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, hm0⟩, ?_⟩
      by_contra hle
      push Not at hle
      have hq_le : m / d ≤ d := by
        nlinarith
      have : m ≤ d ^ 2 := by
        nlinarith
      omega
    · intro d hd
      simp only [S_hi, Finset.mem_filter] at hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd.1) hm0
    · intro d hd
      simp only [S_lo, Finset.mem_filter] at hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd.1) hm0
    · intro d hd
      simp only [S_hi, Finset.mem_filter] at hd
      have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd.1
      have hq_dvd : m / d ∣ m := Nat.div_dvd_of_dvd hd_dvd
      have hrec := moebius_mul_div_eq_of_squarefree hm hq_dvd
      rw [Nat.div_div_self hd_dvd hm0] at hrec
      exact hrec
  have htot :
      ∑ d ∈ S_lo, (ArithmeticFunction.moebius d : ℤ) +
        ∑ d ∈ S_hi, (ArithmeticFunction.moebius d : ℤ) = 0 := by
    rw [← Finset.sum_union hdisj, ← hpart]
    exact sum_moebius_divisors_eq_zero h1
  rw [hsum_hi] at htot
  linarith

/-- `SV-66` general even-`Ω` vanishing theorem: for every squarefree `m > 1` with an even number
of prime factors, `∑_{d ∣ m, d^2 < m} μ(d) = 0`. -/
theorem moebius_half_sum_eq_zero_of_squarefree_even_omega {m : ℕ}
    (hm : Squarefree m) (h1 : 1 < m) (heven : Even m.primeFactors.card) :
    ∑ d ∈ m.divisors.filter (fun d => d ^ 2 < m), (ArithmeticFunction.moebius d : ℤ) = 0 := by
  have hpair := moebius_half_sum_mul_one_add hm h1
  have hμ_card : (ArithmeticFunction.moebius m : ℤ) = (-1 : ℤ) ^ m.primeFactors.card := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hm]
    congr 1
    exact cardFactors_eq_primeFactors_card_of_squarefree hm
  have hμ1 : (ArithmeticFunction.moebius m : ℤ) = 1 := by
    rw [hμ_card, heven.neg_one_pow]
  rw [hμ1] at hpair
  linarith

/-- Odd-`Ω` contrast: for every prime `p`, `∑_{d ∣ p, d^2 < p} μ(d) = 1`. -/
theorem moebius_half_sum_prime {p : ℕ} (hp : p.Prime) :
    ∑ d ∈ p.divisors.filter (fun d => d ^ 2 < p), (ArithmeticFunction.moebius d : ℤ) = 1 := by
  have hfilt : p.divisors.filter (fun d => d ^ 2 < p) = {1} := by
    ext d
    simp only [Finset.mem_filter, hp.divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hdp, hlt⟩
      · rfl
      · rw [hdp] at hlt
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
    · rintro rfl
      exact ⟨Or.inl rfl, by simpa using hp.one_lt⟩
  rw [hfilt, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one]

/-- Concrete 4-prime squarefree witness `210 = 2 * 3 * 5 * 7`. -/
theorem moebius_half_sum_210 :
    Squarefree (210 : ℕ) ∧ 1 < (210 : ℕ) ∧ Even (210 : ℕ).primeFactors.card ∧
      ∑ d ∈ (210 : ℕ).divisors.filter (fun d => d ^ 2 < 210),
        (ArithmeticFunction.moebius d : ℤ) = 0 := by
  have hsqf : Squarefree (210 : ℕ) := by
    have h2 : Squarefree (2 : ℕ) := Nat.prime_two.squarefree
    have h3 : Squarefree (3 : ℕ) := Nat.prime_three.squarefree
    have h5 : Squarefree (5 : ℕ) := (by norm_num : Nat.Prime 5).squarefree
    have h7 : Squarefree (7 : ℕ) := (by norm_num : Nat.Prime 7).squarefree
    have h23 : Squarefree (2 * 3 : ℕ) := (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr ⟨h2, h3⟩
    have h57 : Squarefree (5 * 7 : ℕ) := (Nat.squarefree_mul (by decide : Nat.Coprime 5 7)).mpr ⟨h5, h7⟩
    have h210 : (210 : ℕ) = (2 * 3) * (5 * 7) := by norm_num
    rw [h210]
    exact (Nat.squarefree_mul (by decide : Nat.Coprime (2 * 3) (5 * 7))).mpr ⟨h23, h57⟩
  have hpf : (210 : ℕ).primeFactors = {2, 3, 5, 7} := by
    have h210 : (210 : ℕ) = 2 * (3 * (5 * 7)) := by norm_num
    rw [h210]
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num)]
    rw [Nat.prime_two.primeFactors, Nat.prime_three.primeFactors,
      (by norm_num : Nat.Prime 5).primeFactors, (by norm_num : Nat.Prime 7).primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have heven : Even (210 : ℕ).primeFactors.card := by
    rw [hpf]
    have hcard : ({2, 3, 5, 7} : Finset ℕ).card = 4 := by norm_num
    rw [hcard]
    exact ⟨2, rfl⟩
  exact ⟨hsqf, by norm_num, heven,
    moebius_half_sum_eq_zero_of_squarefree_even_omega hsqf (by norm_num) heven⟩

/-! ## Section 2: `SV-68` Parity Identities, `IP-25` Floor, and Cliff-Plateau Witness -/

/-- Exact finite-window bilinear pairing `[f, g]_w = ∑_{n ∈ I} w(n, X - n) f(n) g(X - n)`. -/
def pairW (X : ℕ) (I : Finset ℕ) (w : ℕ → ℕ → ℝ) (f g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ I, w n (X - n) * f n * g (X - n)

/-- True weight `w_true(m, n) = 1`. -/
def wTrue (_ _ : ℕ) : ℝ := 1

/-- Parity adversary weight `w_-(m, n) = 1 - λ(m) λ(n)`. -/
def wMinus (lam : ℕ → ℝ) (m n : ℕ) : ℝ := 1 - lam m * lam n

/-- Opposite parity weight `w_+(m, n) = 1 + λ(m) λ(n)`. -/
def wPlus (lam : ℕ → ℝ) (m n : ℕ) : ℝ := 1 + lam m * lam n

/-- Union of the window `I` and its reflected image `{X - m : m ∈ I}`. -/
def inWin (X : ℕ) (I : Finset ℕ) : Finset ℕ :=
  I ∪ I.image (fun m => X - m)

private lemma mem_inWin_left {X : ℕ} {I : Finset ℕ} {n : ℕ} (hn : n ∈ I) :
    n ∈ inWin X I :=
  Finset.mem_union_left _ hn

private lemma mem_inWin_right {X : ℕ} {I : Finset ℕ} {n : ℕ} (hn : n ∈ I) :
    X - n ∈ inWin X I :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n, hn, rfl⟩)

private lemma lam_mul_eq_neg {lam P : ℕ → ℝ} {n : ℕ} (h : P n ≠ 0 → lam n = -1) :
    lam n * P n = -P n := by
  by_cases hp : P n = 0
  · simp [hp]
  · rw [h hp]; ring

private lemma lam_mul_eq_self {lam A : ℕ → ℝ} {n : ℕ} (h : A n ≠ 0 → lam n = 1) :
    lam n * A n = A n := by
  by_cases ha : A n = 0
  · simp [ha]
  · rw [h ha]; ring

/-- Unsymmetrized `SV-68` identity `[C, C]_{w_-} = 2 [P, A]_true + 2 [A, P]_true`. -/
theorem sv68_cc_wminus_raw (X : ℕ) (I : Finset ℕ) (lam P A C : ℕ → ℝ)
    (hP : ∀ n ∈ inWin X I, P n ≠ 0 → lam n = -1)
    (hA : ∀ n ∈ inWin X I, A n ≠ 0 → lam n = 1)
    (hC : ∀ n ∈ inWin X I, C n = P n + A n) :
    pairW X I (wMinus lam) C C =
      2 * pairW X I wTrue P A + 2 * pairW X I wTrue A P := by
  unfold pairW wMinus wTrue
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h1 := mem_inWin_left (X := X) hn
  have h2 := mem_inWin_right (X := X) hn
  have hp1 : lam n * P n = -P n := lam_mul_eq_neg (hP n h1)
  have hp2 : lam (X - n) * P (X - n) = -P (X - n) := lam_mul_eq_neg (hP (X - n) h2)
  have ha1 : lam n * A n = A n := lam_mul_eq_self (hA n h1)
  have ha2 : lam (X - n) * A (X - n) = A (X - n) := lam_mul_eq_self (hA (X - n) h2)
  rw [hC n h1, hC (X - n) h2]
  calc
    (1 - lam n * lam (X - n)) * (P n + A n) * (P (X - n) + A (X - n))
        = (P n + A n) * (P (X - n) + A (X - n)) -
            (lam n * P n + lam n * A n) * (lam (X - n) * P (X - n) + lam (X - n) * A (X - n)) := by
              ring
    _ = (P n + A n) * (P (X - n) + A (X - n)) -
          (-P n + A n) * (-P (X - n) + A (X - n)) := by rw [hp1, hp2, ha1, ha2]
    _ = 2 * (1 * P n * A (X - n)) + 2 * (1 * A n * P (X - n)) := by ring

/-- Reflection-invariant `SV-68` identity `[C, C]_{w_-} = 4 [P, A]_true`. -/
theorem sv68_cc_wminus (X : ℕ) (I : Finset ℕ) (lam P A C : ℕ → ℝ)
    (hI_le : ∀ n ∈ I, n ≤ X)
    (hI_sym : ∀ n ∈ I, X - n ∈ I)
    (hP : ∀ n ∈ I, P n ≠ 0 → lam n = -1)
    (hA : ∀ n ∈ I, A n ≠ 0 → lam n = 1)
    (hC : ∀ n ∈ I, C n = P n + A n) :
    pairW X I (wMinus lam) C C = 4 * pairW X I wTrue P A := by
  have hmem : ∀ n ∈ inWin X I, n ∈ I := by
    intro n hn
    simp only [inWin, Finset.mem_union, Finset.mem_image] at hn
    rcases hn with h | ⟨m, hm, rfl⟩
    · exact h
    · exact hI_sym m hm
  have hraw := sv68_cc_wminus_raw X I lam P A C
    (fun n hn => hP n (hmem n hn))
    (fun n hn => hA n (hmem n hn))
    (fun n hn => hC n (hmem n hn))
  have hsym : pairW X I wTrue A P = pairW X I wTrue P A := by
    unfold pairW wTrue
    refine Finset.sum_nbij' (fun n => X - n) (fun n => X - n)
      (fun n hn => hI_sym n hn)
      (fun n hn => hI_sym n hn)
      (fun n hn => Nat.sub_sub_self (hI_le n hn))
      (fun n hn => Nat.sub_sub_self (hI_le n hn))
      (fun n hn => ?_)
    rw [Nat.sub_sub_self (hI_le n hn)]
    ring
  rw [hraw, hsym]
  ring

/-- Exact `SV-68` opposite-parity identity `[C, C]_{w_+} = 2 [P, P]_true + 2 [A, A]_true`. -/
theorem sv68_cc_wplus (X : ℕ) (I : Finset ℕ) (lam P A C : ℕ → ℝ)
    (hP : ∀ n ∈ inWin X I, P n ≠ 0 → lam n = -1)
    (hA : ∀ n ∈ inWin X I, A n ≠ 0 → lam n = 1)
    (hC : ∀ n ∈ inWin X I, C n = P n + A n) :
    pairW X I (wPlus lam) C C =
      2 * pairW X I wTrue P P + 2 * pairW X I wTrue A A := by
  unfold pairW wPlus wTrue
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h1 := mem_inWin_left (X := X) hn
  have h2 := mem_inWin_right (X := X) hn
  have hp1 : lam n * P n = -P n := lam_mul_eq_neg (hP n h1)
  have hp2 : lam (X - n) * P (X - n) = -P (X - n) := lam_mul_eq_neg (hP (X - n) h2)
  have ha1 : lam n * A n = A n := lam_mul_eq_self (hA n h1)
  have ha2 : lam (X - n) * A (X - n) = A (X - n) := lam_mul_eq_self (hA (X - n) h2)
  rw [hC n h1, hC (X - n) h2]
  calc
    (1 + lam n * lam (X - n)) * (P n + A n) * (P (X - n) + A (X - n))
        = (P n + A n) * (P (X - n) + A (X - n)) +
            (lam n * P n + lam n * A n) * (lam (X - n) * P (X - n) + lam (X - n) * A (X - n)) := by
              ring
    _ = (P n + A n) * (P (X - n) + A (X - n)) +
          (-P n + A n) * (-P (X - n) + A (X - n)) := by rw [hp1, hp2, ha1, ha2]
    _ = 2 * (1 * P n * P (X - n)) + 2 * (1 * A n * A (X - n)) := by ring

/-- Exact `SV-68` identities `[P, C]_{w_-} = 2 [P, A]_true` and `[P, C]_{w_+} = 2 [P, P]_true`. -/
theorem sv68_pc_wminus_and_wplus (X : ℕ) (I : Finset ℕ) (lam P A C : ℕ → ℝ)
    (hP : ∀ n ∈ inWin X I, P n ≠ 0 → lam n = -1)
    (hA : ∀ n ∈ inWin X I, A n ≠ 0 → lam n = 1)
    (hC : ∀ n ∈ inWin X I, C n = P n + A n) :
    pairW X I (wMinus lam) P C = 2 * pairW X I wTrue P A ∧
      pairW X I (wPlus lam) P C = 2 * pairW X I wTrue P P := by
  constructor
  · unfold pairW wMinus wTrue
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have h1 := mem_inWin_left (X := X) hn
    have h2 := mem_inWin_right (X := X) hn
    have hp1 : lam n * P n = -P n := lam_mul_eq_neg (hP n h1)
    have hp2 : lam (X - n) * P (X - n) = -P (X - n) := lam_mul_eq_neg (hP (X - n) h2)
    have ha2 : lam (X - n) * A (X - n) = A (X - n) := lam_mul_eq_self (hA (X - n) h2)
    rw [hC (X - n) h2]
    calc
      (1 - lam n * lam (X - n)) * P n * (P (X - n) + A (X - n))
          = P n * (P (X - n) + A (X - n)) -
              (lam n * P n) * (lam (X - n) * P (X - n) + lam (X - n) * A (X - n)) := by ring
      _ = P n * (P (X - n) + A (X - n)) - (-P n) * (-P (X - n) + A (X - n)) := by
            rw [hp1, hp2, ha2]
      _ = 2 * (1 * P n * A (X - n)) := by ring
  · unfold pairW wPlus wTrue
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have h1 := mem_inWin_left (X := X) hn
    have h2 := mem_inWin_right (X := X) hn
    have hp1 : lam n * P n = -P n := lam_mul_eq_neg (hP n h1)
    have hp2 : lam (X - n) * P (X - n) = -P (X - n) := lam_mul_eq_neg (hP (X - n) h2)
    have ha2 : lam (X - n) * A (X - n) = A (X - n) := lam_mul_eq_self (hA (X - n) h2)
    rw [hC (X - n) h2]
    calc
      (1 + lam n * lam (X - n)) * P n * (P (X - n) + A (X - n))
          = P n * (P (X - n) + A (X - n)) +
              (lam n * P n) * (lam (X - n) * P (X - n) + lam (X - n) * A (X - n)) := by ring
      _ = P n * (P (X - n) + A (X - n)) + (-P n) * (-P (X - n) + A (X - n)) := by
            rw [hp1, hp2, ha2]
      _ = 2 * (1 * P n * P (X - n)) := by ring

/-- Exact parity split `[J, J]_{w_-} = [J, J]_true - [λ * J, λ * J]_true`. -/
theorem sv68_jj_wminus_split (X : ℕ) (I : Finset ℕ) (lam J : ℕ → ℝ) :
    pairW X I (wMinus lam) J J =
      pairW X I wTrue J J - pairW X I wTrue (fun n => lam n * J n) (fun n => lam n * J n) := by
  unfold pairW wMinus wTrue
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => by ring

/-- Non-negativity floor for `d` from `[P, J]_{w_-} = 2 [P, A] - (c - d) B + err ≥ 0`. -/
theorem sv68_d_nonneg_floor {PJ_wm PA c d B err : ℝ}
    (hB : 0 < B) (hnonneg : 0 ≤ PJ_wm)
    (hid : PJ_wm = 2 * PA - (c - d) * B + err) :
    c - (2 * PA + err) / B ≤ d := by
  have hmul : (c - d) * B ≤ 2 * PA + err := by linarith
  have hdiv : c - d ≤ (2 * PA + err) / B := (le_div_iff₀ hB).mpr hmul
  linarith

/-- Non-negativity floor for `d` under a two-sided error bound `|PJ_wm - (2 PA - (c - d) B)| ≤ err`. -/
theorem sv68_d_nonneg_floor_of_abs {PJ_wm PA c d B err : ℝ}
    (hB : 0 < B) (hnonneg : 0 ≤ PJ_wm)
    (habs : |PJ_wm - (2 * PA - (c - d) * B)| ≤ err) :
    c - (2 * PA + err) / B ≤ d := by
  have hupper : PJ_wm - (2 * PA - (c - d) * B) ≤ err := (abs_le.mp habs).2
  have hmul : (c - d) * B ≤ 2 * PA + err := by linarith
  have hdiv : c - d ≤ (2 * PA + err) / B := (le_div_iff₀ hB).mpr hmul
  linarith

/-- Exact `SV-68` #1 algebraic deficit lock for `[J, J]_{w_-}` (`J = C - T`), valid for every `d`. -/
theorem sv68_jj_wminus_lock (X : ℕ) (I : Finset ℕ) (lam P A C T J : ℕ → ℝ)
    (c d B δ : ℝ)
    (hI_le : ∀ n ∈ I, n ≤ X)
    (hI_sym : ∀ n ∈ I, X - n ∈ I)
    (hP : ∀ n ∈ I, P n ≠ 0 → lam n = -1)
    (hA : ∀ n ∈ I, A n ≠ 0 → lam n = 1)
    (hC : ∀ n ∈ I, C n = P n + A n)
    (hJ : ∀ n ∈ I, J n = C n - T n) :
    let E_A : ℝ := 4 * pairW X I wTrue P A
    let err : ℝ :=
      (pairW X I (wMinus lam) T T - pairW X I (wMinus lam) C T -
          pairW X I (wMinus lam) T C) - (d ^ 2 - c ^ 2) * B
    E_A = pairW X I (wMinus lam) P A + pairW X I (wMinus lam) A P +
        pairW X I (wMinus lam) A A ∧
      pairW X I (wMinus lam) J J - ((d ^ 2 - c ^ 2) * B + E_A + δ * B) = -δ * B + err ∧
      (err < δ * B → pairW X I (wMinus lam) J J < (d ^ 2 - c ^ 2) * B + E_A + δ * B) := by
  intro E_A err
  have hcc : pairW X I (wMinus lam) C C = E_A :=
    sv68_cc_wminus X I lam P A C hI_le hI_sym hP hA hC
  have hjj :
      pairW X I (wMinus lam) J J =
        pairW X I (wMinus lam) C C - pairW X I (wMinus lam) C T -
          pairW X I (wMinus lam) T C + pairW X I (wMinus lam) T T := by
    unfold pairW
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hJ n hn, hJ (X - n) (hI_sym n hn)]
    ring
  have hEA_eq :
      E_A = pairW X I (wMinus lam) P A + pairW X I (wMinus lam) A P +
        pairW X I (wMinus lam) A A := by
    have hAA : pairW X I (wMinus lam) A A = 0 := by
      unfold pairW wMinus
      refine Finset.sum_eq_zero fun n hn => ?_
      have ha1 : lam n * A n = A n := lam_mul_eq_self (hA n hn)
      have ha2 : lam (X - n) * A (X - n) = A (X - n) := lam_mul_eq_self (hA (X - n) (hI_sym n hn))
      calc
        (1 - lam n * lam (X - n)) * A n * A (X - n)
            = A n * A (X - n) - (lam n * A n) * (lam (X - n) * A (X - n)) := by ring
        _ = A n * A (X - n) - A n * A (X - n) := by rw [ha1, ha2]
        _ = 0 := by ring
    have hPA : pairW X I (wMinus lam) P A = 2 * pairW X I wTrue P A := by
      unfold pairW wMinus wTrue
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hp1 : lam n * P n = -P n := lam_mul_eq_neg (hP n hn)
      have ha2 : lam (X - n) * A (X - n) = A (X - n) := lam_mul_eq_self (hA (X - n) (hI_sym n hn))
      calc
        (1 - lam n * lam (X - n)) * P n * A (X - n)
            = P n * A (X - n) - (lam n * P n) * (lam (X - n) * A (X - n)) := by ring
        _ = P n * A (X - n) - (-P n) * A (X - n) := by rw [hp1, ha2]
        _ = 2 * (1 * P n * A (X - n)) := by ring
    have hAP : pairW X I (wMinus lam) A P = 2 * pairW X I wTrue A P := by
      unfold pairW wMinus wTrue
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have ha1 : lam n * A n = A n := lam_mul_eq_self (hA n hn)
      have hp2 : lam (X - n) * P (X - n) = -P (X - n) := lam_mul_eq_neg (hP (X - n) (hI_sym n hn))
      calc
        (1 - lam n * lam (X - n)) * A n * P (X - n)
            = A n * P (X - n) - (lam n * A n) * (lam (X - n) * P (X - n)) := by ring
        _ = A n * P (X - n) - A n * (-P (X - n)) := by rw [ha1, hp2]
        _ = 2 * (1 * A n * P (X - n)) := by ring
    have hsym : pairW X I wTrue A P = pairW X I wTrue P A := by
      unfold pairW wTrue
      refine Finset.sum_nbij' (fun n => X - n) (fun n => X - n)
        (fun n hn => hI_sym n hn)
        (fun n hn => hI_sym n hn)
        (fun n hn => Nat.sub_sub_self (hI_le n hn))
        (fun n hn => Nat.sub_sub_self (hI_le n hn))
        (fun n hn => ?_)
      rw [Nat.sub_sub_self (hI_le n hn)]
      ring
    rw [hPA, hAP, hAA, hsym]
    dsimp only [E_A]
    ring
  have hdef :
      pairW X I (wMinus lam) J J - ((d ^ 2 - c ^ 2) * B + E_A + δ * B) = -δ * B + err := by
    rw [hjj, hcc]
    dsimp only [err]
    ring
  exact ⟨hEA_eq, hdef, fun hlt => by linarith⟩

/-- Exact `SV-68` #2 algebraic deficit lock for `[F_1, F_2]_{w_-}` (`F_i = (1 - K_i) G_i`,
`G_i = C - W_i`, `K_i C = 0`), valid for every `α_1, α_2`. -/
theorem sv68_ff_wminus_lock (X : ℕ) (I : Finset ℕ) (lam P A C W1 W2 K1 K2 G1 G2 F1 F2 : ℕ → ℝ)
    (c α1 α2 B δ : ℝ)
    (hI_le : ∀ n ∈ I, n ≤ X)
    (hI_sym : ∀ n ∈ I, X - n ∈ I)
    (hP : ∀ n ∈ I, P n ≠ 0 → lam n = -1)
    (hA : ∀ n ∈ I, A n ≠ 0 → lam n = 1)
    (hC : ∀ n ∈ I, C n = P n + A n)
    (hG1 : ∀ n ∈ I, G1 n = C n - W1 n)
    (hG2 : ∀ n ∈ I, G2 n = C n - W2 n)
    (hK1C : ∀ n ∈ I, K1 n * C n = 0)
    (hK2C : ∀ n ∈ I, K2 n * C n = 0)
    (hF1 : ∀ n ∈ I, F1 n = (1 - K1 n) * G1 n)
    (hF2 : ∀ n ∈ I, F2 n = (1 - K2 n) * G2 n) :
    let E_A : ℝ := 4 * pairW X I wTrue P A
    let K1W1 : ℕ → ℝ := fun n => K1 n * W1 n
    let K2W2 : ℕ → ℝ := fun n => K2 n * W2 n
    let err : ℝ :=
      (pairW X I (wMinus lam) W1 W2 - pairW X I (wMinus lam) C W2 -
          pairW X I (wMinus lam) W1 C + c ^ 2 * B) +
        pairW X I (wMinus lam) K1W1 G2 +
        pairW X I (wMinus lam) G1 K2W2 +
        (pairW X I (wMinus lam) K1W1 K2W2 - α1 * α2 * B)
    pairW X I (wMinus lam) F1 F2 =
        pairW X I (wMinus lam) G1 G2 +
          pairW X I (wMinus lam) K1W1 G2 +
          pairW X I (wMinus lam) G1 K2W2 +
          pairW X I (wMinus lam) K1W1 K2W2 ∧
      pairW X I (wMinus lam) F1 F2 - ((α1 * α2 - c ^ 2) * B + E_A + δ * B) = -δ * B + err ∧
      (err < δ * B → pairW X I (wMinus lam) F1 F2 < (α1 * α2 - c ^ 2) * B + E_A + δ * B) := by
  intro E_A K1W1 K2W2 err
  have hcc : pairW X I (wMinus lam) C C = E_A :=
    sv68_cc_wminus X I lam P A C hI_le hI_sym hP hA hC
  have hF1_eq : ∀ n ∈ I, F1 n = G1 n + K1W1 n := by
    intro n hn
    rw [hF1 n hn, hG1 n hn]
    have hk := hK1C n hn
    dsimp only [K1W1]
    linarith [show (1 - K1 n) * (C n - W1 n) = (C n - W1 n) - K1 n * C n + K1 n * W1 n by ring]
  have hF2_eq : ∀ n ∈ I, F2 n = G2 n + K2W2 n := by
    intro n hn
    rw [hF2 n hn, hG2 n hn]
    have hk := hK2C n hn
    dsimp only [K2W2]
    linarith [show (1 - K2 n) * (C n - W2 n) = (C n - W2 n) - K2 n * C n + K2 n * W2 n by ring]
  have hexp :
      pairW X I (wMinus lam) F1 F2 =
        pairW X I (wMinus lam) G1 G2 +
          pairW X I (wMinus lam) K1W1 G2 +
          pairW X I (wMinus lam) G1 K2W2 +
          pairW X I (wMinus lam) K1W1 K2W2 := by
    unfold pairW
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hF1_eq n hn, hF2_eq (X - n) (hI_sym n hn)]
    ring
  have hgg :
      pairW X I (wMinus lam) G1 G2 =
        pairW X I (wMinus lam) C C - pairW X I (wMinus lam) C W2 -
          pairW X I (wMinus lam) W1 C + pairW X I (wMinus lam) W1 W2 := by
    unfold pairW
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hG1 n hn, hG2 (X - n) (hI_sym n hn)]
    ring
  have hdef :
      pairW X I (wMinus lam) F1 F2 - ((α1 * α2 - c ^ 2) * B + E_A + δ * B) = -δ * B + err := by
    rw [hexp, hgg, hcc]
    dsimp only [err]
    ring
  exact ⟨hexp, hdef, fun hlt => by linarith⟩

/-- `IP-25` coefficient floor: `2 * ∑ α_i β_i ≥ 1` implies `∑ (α_i + β_i)^2 ≥ 2`. -/
theorem ip25_coeff_sum_ge_two {ι : Type*} (s : Finset ι) (α β : ι → ℝ)
    (h : 1 ≤ 2 * ∑ i ∈ s, α i * β i) :
    2 ≤ ∑ i ∈ s, (α i + β i) ^ 2 := by
  have hpt : 4 * ∑ i ∈ s, α i * β i ≤ ∑ i ∈ s, (α i + β i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [sq_nonneg (α i - β i)]
  linarith

/-- Exact finite-sum Cauchy–Schwarz inequality underlying the `IP-25` covariance floor. -/
theorem ip25_cov_sq_le_var_mul_var {ι : Type*} (U : Finset ι) (f Y : ι → ℝ) (μ_f μ_Y : ℝ) :
    (∑ n ∈ U, (f n - μ_f) * (Y n - μ_Y)) ^ 2 ≤
      (∑ n ∈ U, (f n - μ_f) ^ 2) * (∑ n ∈ U, (Y n - μ_Y) ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq U (fun n => f n - μ_f) (fun n => Y n - μ_Y)

/-- Exact numerical `IP-25` floors on `SV-65` (`D/M > 1/4`) and `SV-66` (`D/B ≥ log 9 > 2`). -/
theorem ip25_numeric_floor_sv65_and_sv66 :
    (1 : ℚ) / 4 < 2 * ((7496 : ℚ) / 10000) ^ 2 / ((446 : ℚ) / 100) ∧
      (2 : ℝ) < Real.log 9 := by
  constructor
  · norm_num
  · rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 9)]
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp 2 = (Real.exp 1) ^ 2 := by
      have h := Real.exp_add (1 : ℝ) 1
      norm_num at h
      linarith [sq (Real.exp 1)]
    rw [hpow]
    nlinarith [Real.exp_pos 1]

/-- `SV-68` Suite 6 cliff-plateau truncation fails `J ≥ 0` on `Ω = 5` (and for every `a : ℚ`). -/
theorem cliff_plateau_omega5_fails :
    let a_cp : ℚ := 1 - 1 / 10000
    let t_cp : ℚ := 1 - 5 * a_cp + 10 * a_cp ^ 2
    0 < t_cp ∧ (599 : ℚ) / 100 < t_cp ∧
      ∀ a : ℚ, (3 : ℚ) / 8 ≤ 1 - 5 * a + 10 * a ^ 2 := by
  refine ⟨by norm_num, by norm_num, fun a => ?_⟩
  nlinarith [sq_nonneg (a - (1 : ℚ) / 4)]

/-! ## Section 3: Balanced-Bilinear AP & LP `u`-Cancellation Theorems -/

/-- Exact LP-duality `u`-cancellation: dual multipliers `(7/8, 3/8, 1/8)` eliminate `u` identically
and bound `a + b + c ≤ (5 - θ) / 8`. -/
theorem lp_u_cancellation_peak {u θ a b c : ℚ}
    (h1 : a ≤ u)
    (h2 : b + 2 * c ≤ 1 - 2 * u)
    (h3 : a + 5 * b + 2 * c ≤ 2 - θ - u) :
    a + b + c ≤ (5 - θ) / 8 := by
  linarith

/-- Exact tight point `(u, (1 - θ)/4, (1 - 2u - (1 - θ)/4)/2)` attains `(5 - θ)/8` identically. -/
theorem lp_u_cancellation_tight (u θ : ℚ) :
    let a : ℚ := u
    let b : ℚ := (1 - θ) / 4
    let c : ℚ := (1 - 2 * u - (1 - θ) / 4) / 2
    a ≤ u ∧ b + 2 * c ≤ 1 - 2 * u ∧ a + 5 * b + 2 * c ≤ 2 - θ - u ∧
      a + b + c = (5 - θ) / 8 ∧
      ((0 ≤ u ∧ θ ≤ 1 ∧ 8 * u ≤ 3 + θ) → 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) := by
  intro a b c
  refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
  · dsimp only [b, c]; linarith
  · dsimp only [a, b, c]; linarith
  · dsimp only [a, b, c]; ring
  · rintro ⟨hu0, hθ1, hu1⟩
    refine ⟨hu0, ?_, ?_⟩
    · dsimp only [b]; linarith
    · dsimp only [c]; linarith

/-- Concrete feasible tight instances at `(53/200, 7/32)`, `(1/3, 7/32)`, and `(53/200, 0)`. -/
theorem lp_u_cancellation_instances :
    (let a : ℚ := 53 / 200
     let b : ℚ := (1 - 7 / 32) / 4
     let c : ℚ := (1 - 2 * (53 / 200) - (1 - 7 / 32) / 4) / 2
     0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 153 / 256) ∧
    (let a : ℚ := 1 / 3
     let b : ℚ := (1 - 7 / 32) / 4
     let c : ℚ := (1 - 2 * (1 / 3) - (1 - 7 / 32) / 4) / 2
     0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 153 / 256) ∧
    (let a : ℚ := 53 / 200
     let b : ℚ := (1 - (0 : ℚ)) / 4
     let c : ℚ := (1 - 2 * (53 / 200) - (1 - (0 : ℚ)) / 4) / 2
     0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 5 / 8) := by
  norm_num

/-- Full Ramanujan–Selberg flat-level ceiling `5/8 ↦ 16/5` strictly exceeds `K_1 = 2.90067831`. -/
theorem rs_ceiling_blocks_target_k1 :
    2 / ((5 : ℚ) / 8) = 16 / 5 ∧
      (290067831 : ℚ) / 100000000 < 16 / 5 ∧
      (5 : ℚ) / 8 < 2 / ((290067831 : ℚ) / 100000000) ∧
      (68949389 : ℚ) / 100000000 < 2 / ((290067831 : ℚ) / 100000000) ∧
      2 / ((290067831 : ℚ) / 100000000) < (68949390 : ℚ) / 100000000 := by
  norm_num

/-- WZS `(3.6)` three-branch level function at Kim–Sarnak `θ = 7/32`. -/
def wzsV (t : ℚ) : ℚ :=
  min ((1 + t) / 2) (min ((32 - 34 * t) / 39) (57 / 64 - 3 * t / 2))

/-- On `[0, 1/3]`, the middle branch `(32 - 34 t)/39` is strictly non-binding. -/
theorem wzs_v_eq_two_branch {t : ℚ} (_ht0 : 0 ≤ t) (_ht1 : t ≤ 1 / 3) :
    wzsV t = min ((1 + t) / 2) (57 / 64 - 3 * t / 2) := by
  unfold wzsV
  by_cases h : t ≤ 25 / 128
  · have hmid : (1 + t) / 2 ≤ (32 - 34 * t) / 39 := by linarith
    have hlow : (1 + t) / 2 ≤ 57 / 64 - 3 * t / 2 := by linarith
    rw [min_eq_left hlow, min_eq_left (le_min hmid hlow)]
  · have hmid : 57 / 64 - 3 * t / 2 ≤ (32 - 34 * t) / 39 := by linarith
    have hlow : 57 / 64 - 3 * t / 2 ≤ (1 + t) / 2 := by linarith
    rw [min_eq_right hmid, min_eq_right hlow]

/-- Unique maximum of `wzsV` on `[0, 1/3]` is `153/256`, attained iff `t = 25/128`. -/
theorem wzs_v_max_eq {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    wzsV t ≤ 153 / 256 ∧ (wzsV t = 153 / 256 ↔ t = 25 / 128) := by
  rw [wzs_v_eq_two_branch ht0 ht1]
  constructor
  · by_cases h : t ≤ 25 / 128
    · exact le_trans (min_le_left _ _) (by linarith)
    · exact le_trans (min_le_right _ _) (by linarith)
  · constructor
    · intro heq
      have h1 : 153 / 256 ≤ (1 + t) / 2 := by
        rw [← heq]; exact min_le_left _ _
      have h2 : 153 / 256 ≤ 57 / 64 - 3 * t / 2 := by
        rw [← heq]; exact min_le_right _ _
      linarith
    · intro ht
      rw [ht]
      norm_num

/-- Adversary weight `w_-(P_2, P_k) = 1 - (-1)^2 (-1)^k`. -/
def wMinusP2Pk (k : ℕ) : ℤ := 1 - (-1 : ℤ) ^ 2 * (-1 : ℤ) ^ k

/-- Opposite weight `w_+(P_2, P_k) = 1 + (-1)^2 (-1)^k`. -/
def wPlusP2Pk (k : ℕ) : ℤ := 1 + (-1 : ℤ) ^ 2 * (-1 : ℤ) ^ k

/-- Exact `P_2 × P_k` parity signatures: `(2, 0)` for odd `k` and `(0, 2)` for even `k`. -/
theorem p2_pk_parity_signatures (k : ℕ) :
    (Odd k → wMinusP2Pk k = 2 ∧ wPlusP2Pk k = 0) ∧
      (Even k → wMinusP2Pk k = 0 ∧ wPlusP2Pk k = 2) := by
  constructor
  · intro hk
    unfold wMinusP2Pk wPlusP2Pk
    rw [hk.neg_one_pow]
    norm_num
  · intro hk
    unfold wMinusP2Pk wPlusP2Pk
    rw [hk.neg_one_pow]
    norm_num

/-- Exact balanced-semiprime fallback threshold `153/256 - 53/200 = 0.33265625 < 1/3`. -/
theorem bal_fallback_threshold :
    (153 : ℚ) / 256 - 53 / 200 = 1330625 / 4000000 ∧
      (153 : ℚ) / 256 - 53 / 200 < 1 / 3 ∧
      (1 : ℚ) / 3 - ((153 : ℚ) / 256 - 53 / 200) = 13 / 19200 := by
  norm_num

/-! ## Section 4: `GL_2` Spectral Uncertainty Conservation Law Exponents -/

/-- Exact degree-2 Voronoi dual-length penalty over `GL_1` Poisson summation at `c = √X`. -/
theorem gl2_vs_gl1_voronoi_penalty (θ α : ℚ) (hα : 0 ≤ α) :
    (θ + 2 * α) - (θ + α - 1 / 2) = α + 1 / 2 ∧
      (1 : ℚ) / 2 ≤ α + 1 / 2 := by
  exact ⟨by ring, by linarith⟩

/-- Blomer–Harcos level walls at the unconditional Kim–Sarnak exponent `θ_KS = 7/64`. -/
theorem gl2_blomer_harcos_wall :
    let θ_KS : ℚ := 7 / 64
    1 - 2 * θ_KS = 25 / 32 ∧
      (25 : ℚ) / 32 < 1 ∧
      1 / 2 - θ_KS = 25 / 64 ∧
      (25 : ℚ) / 64 < 1 / 2 := by
  norm_num

/-- Universal `≥ 1/2` exponent floors for `GL2-A2`, `GL2-A3`, and `GL2-A1_SC`. -/
theorem gl2_uncertainty_min_half {α θ_KS : ℚ} (hα : 0 ≤ α) (hθ : 0 ≤ θ_KS) :
    (1 : ℚ) / 2 ≤ max (1 - α / 2) (1 / 2) ∧
      (1 : ℚ) / 2 ≤ 1 / 2 + θ_KS + α ∧
      (1 : ℚ) / 2 ≤ 1 / 2 + θ_KS + α / 2 := by
  exact ⟨le_max_right _ _, by linarith, by linarith⟩

end NapIntegerParity
